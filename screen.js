'use strict';
// Clips on a canvas, decoded frame by frame (WebCodecs). A <video> needs a new
// decoder for every clip and stalls on every seek. Here there is one decoder and
// one picture for the whole page, however many clips take turns: a cheap phone
// has no strength for more. Between two clips the last picture melts into the next.
const films = new Map();   // address -> parsed clip

// ---- the mp4 table of samples ----
function film(buffer) {
  const view = new DataView(buffer), bytes = new Uint8Array(buffer), found = {};
  const within = new Set(['moov', 'trak', 'mdia', 'minf', 'stbl']);
  (function walk(at, end) {
    while (at + 8 <= end) {
      let size = view.getUint32(at), head = 8;
      const name = String.fromCharCode(...bytes.subarray(at + 4, at + 8));
      if (size === 1) { size = Number(view.getBigUint64(at + 8)); head = 16; }
      if (size < 8) break;
      if (within.has(name)) walk(at + head, at + size); else found[name] = at + head;
      at += size;
    }
  })(0, buffer.byteLength);
  const u32 = at => view.getUint32(at), scale = u32(found.mdhd + (bytes[found.mdhd] ? 20 : 12));
  const count = u32(found.stsz + 8), same = u32(found.stsz + 4), sizes = [], pts = [], offsets = [];
  for (let i = 0; i < count; i++) sizes.push(same || u32(found.stsz + 12 + i * 4));
  // when each is decoded, and how much later it is shown
  let time = 0;
  for (let n = u32(found.stts + 4), i = 0; i < n; i++)
    for (let k = u32(found.stts + 8 + i * 8), d = u32(found.stts + 12 + i * 8); k > 0; k--) { pts.push(time); time += d; }
  if (found.ctts) for (let n = u32(found.ctts + 4), i = 0, s = 0; i < n; i++)
    for (let k = u32(found.ctts + 8 + i * 8), d = view.getInt32(found.ctts + 12 + i * 8); k > 0; k--) pts[s++] += d;
  const chunks = u32((found.stco || found.co64) + 4), start = c => found.stco ? u32(found.stco + 8 + c * 4) : Number(view.getBigUint64(found.co64 + 8 + c * 8));
  const runs = u32(found.stsc + 4);
  for (let r = 0, s = 0; r < runs; r++) {
    const first = u32(found.stsc + 8 + r * 12) - 1, per = u32(found.stsc + 12 + r * 12), next = r + 1 < runs ? u32(found.stsc + 20 + r * 12) - 1 : chunks;
    for (let c = first; c < next; c++) { let at = start(c); for (let k = 0; k < per && s < count; k++) { offsets.push(at); at += sizes[s++]; } }
  }
  const keys = [];
  if (found.stss) for (let n = u32(found.stss + 4), i = 0; i < n; i++) keys.push(u32(found.stss + 8 + i * 4) - 1);
  else for (let i = 0; i < count; i++) keys.push(i);
  // The picture's own settings travel with every key frame, so clips can follow each other in one decoder.
  const entry = found.stsd + 16, width = view.getUint16(entry + 24), height = view.getUint16(entry + 26);
  let box = entry + 78, end = found.stsd + 8 + u32(found.stsd + 8);
  while (box < end && String.fromCharCode(...bytes.subarray(box + 4, box + 8)) !== 'avcC') box += u32(box);
  const hex = n => n.toString(16).padStart(2, '0'), codec = 'avc1.' + hex(bytes[box + 9]) + hex(bytes[box + 10]) + hex(bytes[box + 11] < 50 ? Math.min(42, bytes[box + 11]) : bytes[box + 11]);
  const sets = [];
  for (let at = box + 13, kind = 0; kind < 2; kind++) {
    let n = bytes[at++] & 31;
    while (n--) { const long = view.getUint16(at); sets.push(0, 0, 0, 1, ...bytes.subarray(at + 2, at + 2 + long)); at += 2 + long; }
  }
  const early = Math.min(...pts), frame = Math.round((time / count) * 1e6 / scale), isKey = new Set(keys);
  const samples = offsets.map((at, i) => {
    let spare = false;   // no other picture is built on this one: it may be left out
    for (let p = at; p < at + sizes[i];) { const long = u32(p), head = bytes[p + 4]; if ((head & 31) === 1) spare = !(head >> 5 & 3); view.setUint32(p, 1); p += 4 + long; }   // lengths become start codes
    let data = bytes.subarray(at, at + sizes[i]);
    if (isKey.has(i)) { const whole = new Uint8Array(sets.length + data.length); whole.set(sets); whole.set(data, sets.length); data = whole; }
    return { data, key: isKey.has(i), pts: Math.round((pts[i] - early) * 1e6 / scale), spare };
  });
  const order = (a, b) => a - b, times = samples.map(s => s.pts).sort(order);   // the real moments, not multiples of a rounded step
  // Every second picture spare: the film goes at 60 a second or, without them, at 30.
  const calm = samples.filter(s => !s.spare).map(s => s.pts).sort(order), half = calm.length < count * .6;
  const plain = keys.length > count / 12 && samples.every((s, i) => !i || s.pts > samples[i - 1].pts);   // every picture leans only on those before it, and key frames stand close
  return { samples, times, calm, half, keys, width, height, frame, codec, plain, long: count * frame, part: [0, 0, 1, 1] };
}

async function canDecode(codec = 'avc1.4d401f', codedWidth = 720, codedHeight = 1280) {
  try { return typeof VideoDecoder === 'function' && (await VideoDecoder.isConfigSupported({ codec, codedWidth, codedHeight })).supported; } catch { return false; }
}
// Puts the picture on the screen. The canvas covers just what is seen of him, dot for dot, however near he is:
// nothing is painted beside the screen and nothing is enlarged twice. The graphics chip lifts the edges a little
// where there is room for it (after AMD's contrast adaptive sharpening). Without WebGL the picture is simply drawn.
function brush(el, phone) {
  let W = 0, H = 0, view = [0, 0, 1, 1], pic = null, plain = false, whole = null, drawnAt = 0;
  const gl = !/[?&]plain/.test(location.search) && el.getContext('webgl', { alpha: !phone, antialias: false, depth: false, stencil: false, preserveDrawingBuffer: false, powerPreference: 'high-performance', failIfMajorPerformanceCaveat: true });
  const size = () => { if (el.width !== W || el.height !== H) { el.width = W; el.height = H; } };
  if (!gl) {
    const flat = el.getContext('2d', { alpha: !phone }), kept = document.createElement('canvas'), keep = kept.getContext('2d', { alpha: false });
    const paint = () => {
      if (!pic || !W) return;
      size(); const [x, y, w, h] = pic.part, X = kept.width / w, Y = kept.height / h;
      flat.imageSmoothingQuality = 'high'; flat.drawImage(kept, (view[0] - x) * X, (view[1] - y) * Y, view[2] * X, view[3] * Y, 0, 0, W, H);
    };
    return {
      picture(f, c) { if (kept.width !== c.width || kept.height !== c.height) { kept.width = c.width; kept.height = c.height; } keep.drawImage(f, 0, 0, c.width, c.height); pic = c; paint(); },
      place(w, h, v) { W = w; H = h; view = v; paint(); }, melt() { }, ease() { },
      whole(yes) { if (yes) { whole = [W, H, view]; W = kept.width; H = kept.height; view = pic.part; } else [W, H, view] = whole; paint(); }
    };
  }
  let made = {}, film, before, lost = false, was = null, fadeFrom = 0, fadeFor = 0, asked = 0, kept = [], drawn = null;   // kept: pictures beside the one of the film; drawn: the one that is seen
  // One small program for every kind of work: the chip never carries what it does not need.
  function program(kind) {
    if (made[kind]) return made[kind];
    const id = gl.createProgram(), add = (type, text) => { const s = gl.createShader(type); gl.shaderSource(s, text); gl.compileShader(s); gl.attachShader(id, s); };
    add(gl.VERTEX_SHADER, 'attribute vec2 a;uniform vec4 at,film;varying vec2 u,v;void main(){u=at.xy+vec2(a.x*.5+.5,.5-a.y*.5)*at.zw;v=(u-film.xy)/film.zw;gl_Position=vec4(a,0.,1.);}');
    add(gl.FRAGMENT_SHADER, kind.split(' ').filter(Boolean).map(k => `#define ${k}\n`).join('') + `
#ifdef GL_FRAGMENT_PRECISION_HIGH
#define FINE highp
#else
#define FINE mediump
#endif
precision mediump float;
uniform sampler2D p;uniform FINE vec2 d,o;uniform float k;varying FINE vec2 u,v;
#ifdef MELT
uniform sampler2D q;uniform FINE vec4 r;uniform float m;
#endif
#ifdef LARGE
// Enlarged, the picture is read with a curve (Catmull-Rom), not a straight line between the dots.
vec3 read(FINE vec2 at){
  FINE vec2 q=at/d,m=floor(q-.5)+.5;vec2 f=q-m,f2=f*f,f3=f2*f,w0=f2-.5*(f3+f),w1=1.5*f3-2.5*f2+1.,w3=.5*(f3-f2),w2=1.-w0-w1-w3,s=w1+w2;FINE vec2 o=(m+w2/s)*d,a=(m-1.)*d,b=(m+2.)*d;
  vec4 r=vec4(texture2D(p,o).rgb,1.)*s.x*s.y+vec4(texture2D(p,vec2(o.x,a.y)).rgb,1.)*s.x*w0.y+vec4(texture2D(p,vec2(o.x,b.y)).rgb,1.)*s.x*w3.y+vec4(texture2D(p,vec2(a.x,o.y)).rgb,1.)*w0.x*s.y+vec4(texture2D(p,vec2(b.x,o.y)).rgb,1.)*w3.x*s.y;
  return clamp(r.rgb/r.a,0.,1.);
}
#endif
#ifdef SMALL
// Made smaller, every dot of the screen is a mean of all the dots of the picture under it.
vec3 read(FINE vec2 at){FINE vec2 q=o*.25,u=vec2(q.x,-q.y);return .25*(texture2D(p,at-q).rgb+texture2D(p,at+q).rgb+texture2D(p,at-u).rgb+texture2D(p,at+u).rgb);}
#endif
void main(){
#ifdef SMALL
  vec3 c=read(v),n=read(v-vec2(0.,o.y)),s=read(v+vec2(0.,o.y)),w=read(v-vec2(o.x,0.)),e=read(v+vec2(o.x,0.));
#else
#ifdef LARGE
  vec3 c=read(v);
#else
  vec3 c=texture2D(p,v).rgb;
#endif
  vec3 n=texture2D(p,v-vec2(0.,d.y)).rgb,s=texture2D(p,v+vec2(0.,d.y)).rgb,w=texture2D(p,v-vec2(d.x,0.)).rgb,e=texture2D(p,v+vec2(d.x,0.)).rgb;
#endif
  vec3 lo=min(c,min(min(n,s),min(w,e))),hi=max(c,max(max(n,s),max(w,e)));
  vec3 g=-k*sqrt(clamp(min(lo,1.-hi)/max(hi,.004),0.,1.));
#ifndef SMALL
  // Flat places hold only the grain of the packing: leave them be.
  g*=smoothstep(.02,.09,max(hi.r-lo.r,max(hi.g-lo.g,hi.b-lo.b)));
#endif
  vec4 z=vec4(clamp((c+(n+s+w+e)*g)/(1.+4.*g),0.,1.),1.);
#ifdef SIDES
  z*=clamp(min(u.x,1.-u.x)/.14,0.,1.);   // on a wide screen his sides melt into the backdrop
#endif
#ifdef MELT
  FINE vec2 b=(u-r.xy)/r.zw;z=mix(z,texture2D(q,vec2(b.x,1.-b.y)),m);
#endif
  gl_FragColor=z;
}`);
    gl.bindAttribLocation(id, 0, 'a'); gl.linkProgram(id);
    const place = {}; for (const n of ['at', 'film', 'd', 'o', 'k', 'r', 'm', 'p', 'q']) place[n] = gl.getUniformLocation(id, n);
    return made[kind] = { id, place };
  }
  function ready() {
    made = {}; pic = null; was = null; fadeFor = 0;
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
    gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    [before, film] = [1, 0].map(sheet); kept = []; drawn = film;
  }
  function sheet(n) {
    const id = gl.createTexture(); gl.activeTexture(gl.TEXTURE0 + n); gl.bindTexture(gl.TEXTURE_2D, id);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    return id;
  }
  const lay = (id, f) => { gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, id); if (f) gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, f); };
  el.addEventListener('webglcontextlost', e => { e.preventDefault(); lost = true; });
  el.addEventListener('webglcontextrestored', () => { ready(); lost = false; });
  ready();
  function paint() {
    if (lost || !pic || !W) return;
    size(); gl.viewport(0, 0, W, H);
    const now = performance.now(), left = fadeFor ? 1 - (now - fadeFrom) / fadeFor : 0; if (left <= 0) fadeFor = 0;
    const [x, y, w, h] = pic.part, more = W * w / (view[2] * pic.width);   // dots of the screen for one of the picture
    const { id, place } = program((more < .85 ? 'SMALL' : more > 1.04 && !plain ? 'LARGE' : '') + (phone || whole ? '' : ' SIDES') + (left > 0 ? ' MELT' : ''));
    gl.useProgram(id);
    gl.uniform4f(place.at, ...view); gl.uniform4f(place.film, x, y, w, h);
    gl.uniform2f(place.d, 1 / pic.width, 1 / pic.height); gl.uniform2f(place.o, view[2] / w / W, view[3] / h / H);
    gl.uniform1f(place.k, more < .85 ? .12 : more > 1.1 ? .22 : .18); gl.uniform1i(place.p, 0);
    if (left > 0) { gl.uniform1i(place.q, 1); gl.uniform4f(place.r, ...was); gl.uniform1f(place.m, left); }
    gl.drawArrays(gl.TRIANGLES, 0, 3); drawnAt = now;
    if (fadeFor) later();
  }
  // Once more at the next turn of the screen, unless a new picture has come by then.
  const later = () => { asked = asked || requestAnimationFrame(() => { asked = 0; if (performance.now() - drawnAt > 4) paint(); else if (fadeFor) later(); }); };
  return {
    picture(f, c) { if (lost) return; lay(drawn = film, f); pic = c; paint(); },
    // For winding: a picture is put aside, taken out again, and all of them are let go.
    keep(n, f) { if (lost) return false; if (!kept[n]) kept[n] = sheet(0); lay(kept[n], f); lay(drawn); return true; },
    from(n, c) { if (lost || !kept[n]) return false; lay(drawn = kept[n]); pic = c; paint(); return true; },
    spare() { const n = kept.indexOf(drawn); if (n >= 0) { kept[n] = film; film = drawn; } },   // the one that is seen is not to be written over
    free() { if (lost) return; this.spare(); for (const id of kept) if (id) gl.deleteTexture(id); kept = []; },
    place(w, h, v) { W = w; H = h; view = v; paint(); },
    // What is on the screen now is kept as it is seen, and the next picture grows through it.
    melt(ms) {
      if (lost || !pic || !W) return;
      paint(); gl.activeTexture(gl.TEXTURE1); gl.copyTexImage2D(gl.TEXTURE_2D, 0, phone ? gl.RGB : gl.RGBA, 0, 0, W, H, 0); gl.activeTexture(gl.TEXTURE0);
      was = view; fadeFrom = performance.now(); fadeFor = ms;
    },
    ease(yes) { plain = yes; },
    whole(yes) { if (!pic) return; if (yes) { whole = [W, H, view]; W = pic.width; H = pic.height; view = pic.part; fadeFor = 0; } else { [W, H, view] = whole; whole = null; } paint(); }   // for a photo: all the dots there are
  };
}

// One screen; its parts take turns on it and answer like the little of <video> the page uses.
function theatre(stage, broken, phone) {
  const el = document.createElement('canvas'), paint = brush(el, phone);
  el.className = 'layer screen'; stage.after(el);
  // The canvas has exactly the dots of the glass: a ratio of 2.75 never gives a whole number by itself.
  let box = '', dots = 1, glass = [0, 0], view = [0, 0, 1, 1];
  const fit = () => paint.place(Math.round(glass[0] * dots), Math.round(glass[1] * dots), view);
  const measure = e => {   // the size is asked for only when it has changed: asking makes the browser lay the page out anew
    const w = e.contentRect.width * devicePixelRatio, h = e.contentRect.height * devicePixelRatio, s = e.devicePixelContentBoxSize && e.devicePixelContentBoxSize[0];
    glass = s && Math.abs(s.inlineSize - w) < 2 && Math.abs(s.blockSize - h) < 2 ? [s.inlineSize, s.blockSize] : [w, h]; fit();
  };
  const watch = new ResizeObserver(([e]) => measure(e)); try { watch.observe(el, { box: 'device-pixel-content-box' }); } catch { watch.observe(el); }
  let on = null, decoder = null, soft = false, set = '', epoch = 0, next = 0, origin = 0, last = 0, inflight = 0, room = 8, fedAt = 0, run = 0;
  let queue = [], notes = new Map(), dry = false, playing = false, base = null, cued = null, seeking = false, total = 0, lost = 0, ended = false, from = 0, melt = 0, seen = false, stingy = 0, winding = null, soon = 0, begun = 0, thin = false, wall = 0, good = 0, ticked = 0, gaveAt = 0, fails = [];

  function make() {
    decoder = new VideoDecoder({
      output(f) {
        const n = notes.get(f.timestamp); notes.delete(f.timestamp);
        if (!n || n.epoch !== epoch) return f.close();
        inflight--; gaveAt = performance.now();
        if (race) return caught(n.i, f);
        if (n.skip) { f.close(); return feed(); }
        let i = queue.length; while (i && queue[i - 1].ts > f.timestamp) i--;   // some decoders hand them out in the order they were packed
        queue.splice(i, 0, { f, ts: f.timestamp, pts: n.pts, melt: n.melt });
        if (cued) { const done = cued; cued = null; show(queue[0]); seeking = false; done(); }
        feed();
      },
      error() { decoder = null; again(); }
    });
    set = '';
  }
  // A telephone takes the decoder away from a page nobody looks at: then a new one is made and nothing else changes.
  // One that fails or keeps silent again and again: once more in software, then the page goes over to plain video.
  function again() {
    const now = performance.now(); fails = fails.filter(t => now - t < 8000); fails.push(now);
    if (decoder) try { decoder.close(); } catch { } decoder = null; stop_();
    if (document.hidden) { playing = false; return; }
    if (fails.length > 1) { fails = []; if (soft) return broken(); soft = true; }
    if (on && on.clip) { const was = cued, played = playing; cued = null; begin(on.at).then(() => { if (was) was(); if (played) go(); }); }
  }
  function stop_() { epoch++; drop(); notes.clear(); inflight = 0; quit(); }
  function drop() { for (const q of queue) if (q.f) q.f.close(); queue = []; }
  function show(q) {
    if (!q.f) return;
    const c = on.clip;
    if (q.melt) melt = q.melt;
    if (melt && seen) paint.melt(melt);
    melt = 0;
    paint.picture(q.f, c);
    q.f.close(); q.f = null; on.at = q.pts; seen = true;
  }
  const keyFor = t => { const c = on.clip; let k = c.keys[0]; for (const i of c.keys) if (c.samples[i].pts <= t + 500) k = i; else break; return k; };
  const lean = c => thin && c.half, beat = c => lean(c) ? c.frame * 2 : c.frame;
  const snap = t => { const list = lean(on.clip) ? on.clip.calm : on.clip.times; let i = Math.min(list.length - 1, Math.max(0, Math.round(t / beat(on.clip)))); while (i && list[i] - t > t - list[i - 1]) i--; while (i < list.length - 1 && t - list[i] > list[i + 1] - t) i++; return list[i]; };
  function put(skip) {
    const s = on.clip.samples[next++], ts = origin + s.pts;
    last = Math.max(last, ts); notes.set(ts, { epoch, i: next - 1, pts: s.pts, skip, melt: soon }); soon = 0; inflight++; fedAt = performance.now();
    decoder.decode(new EncodedVideoChunk({ type: s.key ? 'key' : 'delta', timestamp: ts, data: s.data }));
  }
  function aim(t) {
    const waiting = inflight;   // pictures nobody needs any more: a slow decoder is better emptied than waited for
    epoch++; drop(); notes.clear(); inflight = 0; dry = ended = false; base = null; winding = null; soon = 0; quit();
    const want = on.clip.codec + on.clip.width;
    if (!decoder || decoder.state === 'closed') make();
    if (decoder.state === 'configured' && (set !== want || waiting > 4 || decoder.decodeQueueSize > 4)) { decoder.reset(); set = ''; }
    if (set !== want) { decoder.configure({ codec: on.clip.codec, optimizeForLatency: !soft, ...(soft ? { hardwareAcceleration: 'prefer-software' } : {}) }); set = want; }
    from = snap(t); next = keyFor(from); origin = last + 1e6 - on.clip.samples[next].pts;
  }
  // Ready to run from here: the first picture is drawn, the next ones are on their way.
  function begin(t) { return new Promise(done => { const old = cued; aim(t); seeking = true; cued = () => { if (old) old(); done(); }; feed(); urge(performance.now()); }); }
  // While the first picture is awaited nothing plays yet, so a slow decoder is urged from here.
  function urge(since) {
    const mine = epoch;
    setTimeout(() => {
      if (mine !== epoch || !cued || !seeking) return;
      const now = performance.now();
      if (document.hidden) since = now; else if (now - since > 4000) return again();
      nudge(now); urge(since);
    }, 30);
  }
  // ---- winding: the finger asks for a moment, and the pictures run after it ----
  // Forwards they are unpacked one after another; backwards in small groups, each from its key frame, and shown from
  // the end of the group; at a stroke only the key frames. Some of them stay on the graphics chip on both sides of the
  // one that is seen, so he answers at once, and a decoder that likes to hold pictures back is not emptied for every step.
  let race = null, freeing = 0;
  const AHEAD = 4, BEHIND = 3, SHEETS = (navigator.deviceMemory || 8) > 4 ? 10 : 8;   // so many pictures lie on the chip
  function quit() { if (!race) return; race = null; clearTimeout(freeing); freeing = setTimeout(() => { if (!race) paint.free(); }, 2500); }
  // The way from a to b in pictures; a film of a full turn has no ends.
  const way = (a, b) => { let d = b - a; if (race.round) { const n = race.count; d = ((d % n) + n) % n; if (d > n / 2) d -= n; } return d; };
  const at_ = k => race.round ? ((k % race.count) + race.count) % race.count : k < 0 || k >= race.count ? -1 : k;
  const price = k => { const d = way(race.pos, k) * race.dir; return d >= 0 ? d : d * -1.34; };   // what lies behind goes first
  function chase(t) {
    const c = on.clip, goal = Math.min(c.samples.length - 1, Math.max(0, Math.round(t / c.frame))), now = performance.now();
    if (!race) {
      const waited = cued, here = waited ? goal : Math.round(on.at / c.frame), had = queue; cued = null; queue = []; clearTimeout(freeing); paint.spare();
      race = { part: on, clip: c, round: !!on.round, count: c.samples.length, pos: here, goal, dir: 1, shown: waited ? -1 : here, have: new Map(), sent: new Set(), plan: [], tip: -1, room: 5, pace: 17, ease: 45, speed: 0, asked: now, since: now, gave: now, told: false, at: 0, on: false };
      race.dir = Math.sign(way(here, goal)) || 1;
      const way_ = [...notes.values()].filter(n => n.epoch === epoch).map(n => n.i), idle = way_.filter(k => price(k) > SHEETS).length;
      if (decoder && decoder.state === 'configured' && set === c.codec + c.width && !dry && idle < 4) {
        race.tip = next - 1; for (const k of way_) race.sent.add(k);
        for (const q of had) if (q.f) caught(Math.round(q.pts / c.frame), q.f);
      } else {   // from a clean decoder: what is in there is of no use
        for (const q of had) if (q.f) q.f.close();
        epoch++; notes.clear(); inflight = 0; dry = ended = false;
        if (!decoder || decoder.state === 'closed') make();
        if (decoder.state === 'configured') { decoder.reset(); set = ''; }
        decoder.configure({ codec: c.codec, optimizeForLatency: !soft, ...(soft ? { hardwareAcceleration: 'prefer-software' } : {}) }); set = c.codec + c.width;
      }
      seeking = false; if (waited) waited();
    }
    const r = race, dt = now - r.asked; r.asked = now;
    if (dt > 0) r.speed += (way(r.goal, goal) / dt - r.speed) * (1 - Math.exp(-dt / 50));   // pictures in a millisecond
    r.goal = goal; r.told = false;
    if (!r.on) { r.on = true; r.at = r.woke = now; requestAnimationFrame(stride); }
  }
  // A picture has come out: it is kept if it lies nearer than one of those that are kept.
  function caught(k, f) {
    const r = race, now = performance.now(); r.sent.delete(k);
    r.pace += (Math.min(80, now - r.since) - r.pace) * .15; r.since = r.gave = now;
    let place = -1;
    if (!r.have.has(k)) {
      if (r.have.size < SHEETS) { const used = new Set(r.have.values()); for (place = 0; used.has(place);) place++; }
      else { let worst = price(k), out = -1; for (const h of r.have.keys()) if (h !== r.shown && price(h) > worst) { worst = price(h); out = h; } if (out >= 0) { place = r.have.get(out); r.have.delete(out); } }
    }
    if (place >= 0 && paint.keep(place, f)) r.have.set(k, place);
    f.close();
    supply(now);
  }
  function stride(now) {
    const r = race; if (!r || !r.on) return;
    if (playing || on !== r.part) { r.on = false; return; }
    const dt = Math.min(60, Math.max(1, now - r.at)); r.at = now;
    if (now - r.asked > 30) r.speed *= Math.exp(-dt / 40);   // the finger rests
    // A slow decoder gets a little more time: what it unpacks is then still wanted when it comes out.
    r.ease += (Math.min(120, Math.max(40, r.pace * 3.3)) - r.ease) * .1;
    const d = way(r.pos, r.goal); if (Math.abs(d) > .4) r.dir = Math.sign(d);
    r.pos = Math.abs(d) < .35 ? r.goal : r.pos + d * (1 - Math.exp(-dt / r.ease)); if (r.round) r.pos = ((r.pos % r.count) + r.count) % r.count;
    // Of all that are there, the one nearest to where he should be.
    let best = r.shown, off = best < 0 ? Infinity : Math.abs(way(r.pos, best)) - .01;
    for (const k of r.have.keys()) { const o = Math.abs(way(r.pos, k)); if (o < off) { off = o; best = k; } }
    if (best !== r.shown) {
      if (melt && seen) paint.melt(melt); melt = 0;
      if (paint.from(r.have.get(best), r.clip)) { r.shown = best; on.at = r.clip.samples[best].pts; seen = true; } else r.have.clear();
    }
    supply(now);
    if (r.shown === r.goal && r.pos === r.goal) {
      if (!r.told) { r.told = true; const p = on; if (p.onseeked) p.onseeked(); for (const f of p.heard) f(); if (race !== r) return; }
      if (!r.plan.length && !next_()) { r.on = false; return; }   // he is there, and both sides are ready
    } else if (now - Math.max(r.gave, r.woke) > 4000) return again();   // the decoder keeps silent
    requestAnimationFrame(stride);
  }
  const key_ = k => { const list = race.clip.keys; let a = 0, b = list.length - 1; while (a < b) { const m = (a + b + 1) >> 1; if (list[m] <= k) a = m; else b = m - 1; } return a; };
  // What should be unpacked now? From where he will be when it comes out, on towards the finger and a little beyond it.
  // When more pictures pass than can be unpacked, only the first of every group are taken, or every second, third group.
  function next_() {
    const r = race, keys = r.clip.keys, here = Math.round(r.pos), far = Math.abs(way(r.pos, r.goal)), miss = k => !r.have.has(k) && !r.sent.has(k);
    const chain = k => { const key = keys[key_(k)]; r.plan = []; for (let i = r.tip >= key && r.tip < k ? r.tip + 1 : key; i <= k; i++) r.plan.push(i); return true; };
    const rush = far / r.ease * r.pace, group = r.count / keys.length, speed = Math.max(0, r.speed * r.dir), rests = speed * r.pace * 4 < 1;
    const deep = rush < 1.1 ? Infinity : Math.max(1, Math.floor(group / rush)), step = Math.max(1, Math.round(rush / group));
    // So far will he have gone by the time this one has come out: backwards its whole group has to come out first.
    const gone = k => { const key = keys[key_(k)], late = r.pace * (r.sent.size + (r.tip >= key && r.tip < k ? k - r.tip : k - key + 1)); return (far - speed * r.ease) * (1 - Math.exp(-late / r.ease)) + speed * late; };
    const end = far + AHEAD + Math.min(3 * group * step, speed * r.pace * (r.sent.size + group));
    for (let i = 0, n = 0; i <= end && n < SHEETS - 1; i++) {
      const k = at_(here + i * r.dir); if (k < 0) break;
      const g = key_(k), last_ = rests && k === r.goal; if ((k - keys[g] >= deep || g % step) && !last_) continue;
      if (!miss(k)) n++; else if (last_ || i >= gone(k) - .5) return chain(k);
    }
    if (far < 1) for (let i = 1; i <= BEHIND; i++) { const k = at_(here - i * r.dir); if (k < 0) break; if (miss(k)) return chain(k); }
    return false;
  }
  function supply(now) {
    const r = race; if (!r || !decoder || decoder.state !== 'configured') return;
    while (r.sent.size < r.room && (r.plan.length || next_())) {
      const i = r.plan.shift(), s = r.clip.samples[i], ts = last + r.clip.frame;
      if (!r.sent.size || now - Math.max(fedAt, gaveAt) > 40) r.since = now;   // it has had nothing to do
      last = ts; notes.set(ts, { epoch, i, pts: s.pts }); inflight++; fedAt = now; r.sent.add(i); r.tip = i;
      decoder.decode(new EncodedVideoChunk({ type: s.key ? 'key' : 'delta', timestamp: ts, data: s.data }));
    }
    const quiet = now - Math.max(fedAt, gaveAt);
    if (!r.sent.size || quiet < Math.max(28, r.pace * 1.5) || decoder.decodeQueueSize) return;
    if (r.plan.length || r.sent.size >= r.room) { if (r.room < 24 && quiet > Math.max(45, r.pace * 2)) { r.room += 2; supply(now); } return; }   // it wants more before it gives any
    if (r.have.has(r.goal) || r.shown === r.goal || r.flushing) return;
    // The one he waits for is inside, and there is nothing more to put in after it.
    const inside = [...r.sent], mine = epoch; r.flushing = true; r.tip = -1;
    decoder.flush().catch(() => { }).then(() => { if (race !== r) return; r.flushing = false; if (mine === epoch) for (const k of inside) r.sent.delete(k); });
  }

  // Just this picture. A little further on, the decoder simply goes on; back, it starts from the key frame before.
  function wind(t) {
    if (paint.keep && on.clip.plain) return chase(t);
    const old = cued; cued = null; if (old) old();
    const target = snap(t), here = next < on.clip.samples.length ? on.clip.samples[next].pts : Infinity;
    if (winding === on.clip && decoder && decoder.state === 'configured' && target >= here && target - here < on.clip.frame * 7) { epoch++; notes.clear(); inflight = 0; drop(); from = target; }
    else aim(t);
    seeking = true; winding = on.clip;
    const mine = epoch, part = on;
    while (next < on.clip.samples.length) { const s = on.clip.samples[next]; if (s.spare && s.pts !== target) { next++; continue; } put(s.pts !== target); if (s.pts === target) break; }
    dry = true;
    let told = false;
    const once = () => { if (told || mine !== epoch) return; told = true; seeking = false; cued = null; if (part.onseeked) part.onseeked(); for (const f of part.heard) f(); };
    cued = () => setTimeout(once);   // the next picture is asked for as soon as this one is up
    // Most decoders give the picture at once. One that has taken everything in and is silent keeps it until it is flushed.
    const push = () => { winding = null; decoder.flush().catch(() => { }).then(once); };
    const wait_ = () => setTimeout(() => { if (mine !== epoch || !cued) return; if (decoder.state === 'configured' && decoder.decodeQueueSize) return wait_(); stingy++; push(); }, 45);
    if (stingy > 4) push(); else wait_();
  }
  function feed() {
    if (!on || !on.clip || !decoder || decoder.state !== 'configured') return;
    const c = on.clip, slim = lean(c), ahead = beat(c) < 20000 ? 6 : 3;
    while (!dry && queue.length < ahead && inflight < room) {
      const s = c.samples[next];
      if (on.hold && s && s.key && s.pts >= on.hold[1] * 1e6 - 9000) { const to = keyFor(on.hold[0] * 1e6 + 9000); origin += s.pts - c.samples[to].pts; next = to; from = 0; soon = on.hold[2] || 0; continue; }
      if (!s) {
        if (on.loop) { origin += c.long; next = 0; from = 0; continue; }
        dry = true; decoder.flush().catch(() => { }); return;
      }
      if (slim && s.spare) { next++; continue; }
      put(s.pts < from);
    }
  }
  function go() {
    playing = true; base = null; ticked = 0; const mine = ++run;
    // At 30 pictures a second the turns of the screen in between are slept through: a wallpaper should cost next to nothing.
    const wake = () => requestAnimationFrame(step), rest = () => { const q = thin && !seeking && !melt && base !== null && queue.find(q => q.f); return q ? Math.min(30, (q.ts - 4000) / 1000 + base - performance.now()) - 9 : 0; };
    const step = now => { if (mine !== run || !playing) return; tick(now); const ms = rest(); if (ms > 4) setTimeout(wake, ms); else wake(); };
    requestAnimationFrame(step);
  }
  function tick(now) {
    if (seeking) { ticked = 0; return nudge(now); }
    if (ticked && now > ticked) wall += Math.min(250, now - ticked); ticked = now;   // the time in which he should have moved
    if (queue[0] && !queue[0].f) { if (base === null) { base = now - queue[0].ts / 1000; begun = now; } queue.shift(); }
    if (base === null) { if (!queue.length) { nudge(now); return feed(); } base = now - queue[0].ts / 1000; begun = now; }
    let at = (now - base) * 1000 + 4000;
    if (queue.length && queue[0].ts < at - 120000) { base = now - queue[0].ts / 1000; at = queue[0].ts + 4000; }   // it was late: go on from here, do not jump
    // The decoder is still getting up to speed: a clip that has just begun waits for it and skips nothing.
    if (now - begun < 450 && queue.length > 1 && queue[1].ts <= at) { base = now - queue[0].ts / 1000; at = queue[0].ts + 4000; }
    while (queue.length > 1 && queue[1].ts <= at) { queue.shift().f.close(); total++; lost++; }
    if (queue.length && queue[0].ts <= at) { show(queue.shift()); total++; good += beat(on.clip) / 1000; }
    if (dry && !queue.length && !inflight && at > last + beat(on.clip)) { playing = false; ended = true; if (on.onended) on.onended(); return; }
    if (!queue.length) nudge(now);
    feed();
  }
  // Some decoders give nothing back until they hold many pictures. One that is only slow is not given more:
  // everything on its way there stands between a finger and the answer.
  function nudge(now) {
    const quiet = now - Math.max(fedAt, gaveAt);
    if (!dry && inflight >= room && room < 32 && quiet > (decoder && decoder.decodeQueueSize ? 400 : 60)) { room += 3; feed(); }
  }
  // Another part steps onto the screen: what was there melts away.
  function take(p, ms) { on = p; playing = false; melt = ms; quit(); }

  function part() {
    const p = { at: 0, src: '', clip: null, loop: false, round: false, hold: null, heard: [], onended: null, onseeked: null, canvas: el };
    const mine = () => on === p;
    Object.defineProperties(p, {
      currentTime: { get: () => p.at / 1e6, set(t) { if (!p.clip || !mine()) return; if (playing) { melt = 100; begin(t * 1e6); } else wind(t * 1e6); } },
      duration: { get: () => p.clip ? p.clip.long / 1e6 : 0 }, videoWidth: { get: () => p.clip ? p.clip.width : 0 }, videoHeight: { get: () => p.clip ? p.clip.height : 0 },
      paused: { get: () => !mine() || !playing }, seeking: { get: () => mine() && seeking }
    });
    p.load = src => { if (src !== p.src || !p.clip) { p.src = src; p.clip = films.get(src) || null; p.hold = null; } return !!p.clip; };
    p.cue = (src, t, ms = 130) => { if (!p.load(src)) return Promise.reject(Error('no clip')); take(p, ms); return begin(t * 1e6); };
    // Another film of the same thing: taken up at the key frame nearest to this moment, so nobody waits for it.
    p.slide = (src, t, ms) => {
      if (!p.load(src)) return Promise.reject(Error('no clip'));
      const c = p.clip, far = k => { const d = Math.abs(c.samples[k].pts - t * 1e6); return p.loop ? Math.min(d, c.long - d) : d; };
      take(p, ms); return begin(c.samples[c.keys.reduce((a, b) => far(b) < far(a) ? b : a)].pts);
    };
    p.play = () => {
      if (!p.clip || mine() && playing) return;
      if (!mine()) { take(p, 200); begin(0); } else if (race) begin(race.clip.samples[race.goal].pts); else if (dry || ended || !decoder || decoder.state !== 'configured') begin(ended ? 0 : seeking ? from : p.at);
      go();
    };
    // Can this clip go round between two moments? Only if a key frame stands at both.
    p.rounds = (a, b) => !!p.clip && [a, b].every(t => p.clip.keys.some(k => Math.abs(p.clip.samples[k].pts - t * 1e6) < 40000));
    p.pause = () => { if (mine()) { playing = false; base = null; } };
    p.addEventListener = (kind, f) => { if (kind === 'seeked') p.heard.push(f); };
    return p;
  }
  return {
    part, quality: () => [total, lost],
    // [milliseconds in which he should have moved, milliseconds of film that were seen]: a decoder that is too slow
    // throws nothing away, he only moves as if through water, and nobody but this notices.
    pulse: () => [wall, good],
    place(left, top, width, height, seen_) {
      view = seen_; const now = [left, top, width, height].join(); if (now === box) return fit();
      box = now; Object.assign(el.style, { left, top, width, height });
      if (width.endsWith('px')) { glass = [parseFloat(width) * devicePixelRatio, parseFloat(height) * devicePixelRatio]; fit(); }   // else the observer tells
    },
    // thin: 30 pictures a second instead of 60; plain: a lighter brush; less: fewer dots than the glass has
    ease(e) { thin = !!e.thin; paint.ease(!!e.plain); const d = e.dots || 1; if (d !== dots) { dots = d; fit(); } },
    sleep() { playing = false; stop_(); if (decoder) try { decoder.close(); } catch { } decoder = null; dry = true; seeking = false; const c = cued; cued = null; if (c) c(); },
    whole(yes) { paint.whole(yes); }, get size() { return [el.width, el.height]; },
    show() { el.classList.add('on'); }, hide() { el.classList.remove('on'); seen = false; }
  };
}
