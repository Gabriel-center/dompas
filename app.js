// Rolê no Dom Pedro — mapa, sala (relays Nostr, criptografada) e jogo do amigo secreto.
import { SimplePool, generateSecretKey, getPublicKey, finalizeEvent, verifyEvent } from 'https://cdn.jsdelivr.net/npm/nostr-tools@2.7.0/+esm';

/* ================= utilidades ================= */
const $ = s => document.querySelector(s);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const norm = s => String(s || '').toLowerCase().normalize('NFD').replace(/\p{M}/gu, '');
const hex = b => [...b].map(x => x.toString(16).padStart(2, '0')).join('');
const unhex = h => new Uint8Array(h.match(/../g).map(x => parseInt(x, 16)));
const b64 = b => btoa(String.fromCharCode(...new Uint8Array(b))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const unb64 = s => Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
const ls = { get(k, d) { try { const v = localStorage.getItem(k); return v == null ? d : JSON.parse(v) } catch { return d } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)) } catch { } } };
const COLORS = ['#e0157a', '#1f6feb', '#0f8a5f', '#e8710a', '#8a3ffc', '#00a3bf', '#c9a400', '#d12f2f', '#6b8e23', '#ff5fa2'];
const okColor = c => /^#[0-9a-f]{6}$/i.test(c) ? c : '#888';
const okPhoto = f => typeof f === 'string' && f.startsWith('data:image/jpeg;base64,') && f.length < 30000 ? f : '';
const ago = t => { if (!t) return ''; const m = Math.round((Date.now() - t) / 60000); return m < 1 ? 'agora' : m < 60 ? `há ${m} min` : `há ${Math.floor(m / 60)}h${String(m % 60).padStart(2, '0')}` };
const mmss = ms => { ms = Math.max(0, ms); const s = Math.floor(ms / 1000); return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}` };
function toast(html, ms = 6000) { const t = document.createElement('div'); t.className = 'toast'; t.innerHTML = html; document.body.appendChild(t); setTimeout(() => t.remove(), ms); return t }
const ADM = new URLSearchParams(location.search).has('adm');

/* ================= mapa ================= */
let D = null, floor = 0, S = 1, TX = 0, TY = 0, R = 0;
const UPP = [8, 2];
const map = $('#map'), stage = $('#stage'), img = $('#img'), ov = $('#ov');
let A = null, B = null, route = null, sel = null, catSel = '', pickCb = null;
const fname = f => (f === 1 ? 'Piso inferior' : D?.floors[f]?.n) || ('Piso ' + f);

// grafo de corredores
let nodes = [], adj = [], key = new Map();
function node(f, x, y) { const k = f + ':' + x + ':' + y; let i = key.get(k); if (i === undefined) { i = nodes.length; key.set(k, i); nodes.push({ f, x, y }); adj.push([]) } return i }
function link(a, b, w) { adj[a].push([b, w]); adj[b].push([a, w]) }
function buildGraph() {
  for (const [f, x1, y1, x2, y2] of D.edges) link(node(f, x1, y1), node(f, x2, y2), Math.hypot(x2 - x1, y2 - y1));
  for (const t of D.trans) { const a = near(t.f, t.x, t.y), b = near(t.f2, t.x2, t.y2); if (a >= 0 && b >= 0) link(a, b, 400) }
}
function near(f, x, y) { let bi = -1, bd = 1e18; for (let i = 0; i < nodes.length; i++) { const n = nodes[i]; if (n.f !== f) continue; const d = (n.x - x) ** 2 + (n.y - y) ** 2; if (d < bd) { bd = d; bi = i } } return bi }
const pathCache = new Map();
function path(p, q) {
  if (!p || !q) return null;
  const ck = [p.f, p.x, p.y, q.f, q.x, q.y].join(',');
  if (pathCache.has(ck)) return pathCache.get(ck);
  const s = near(p.f, p.x, p.y), t = near(q.f, q.x, q.y); if (s < 0 || t < 0) return null;
  const dist = new Float64Array(nodes.length).fill(Infinity), prev = new Int32Array(nodes.length).fill(-1), h = [[0, s]]; dist[s] = 0;
  while (h.length) {
    let mi = 0; for (let i = 1; i < h.length; i++) if (h[i][0] < h[mi][0]) mi = i;
    const [d, u] = h[mi]; h[mi] = h[h.length - 1]; h.pop();
    if (d > dist[u]) continue; if (u === t) break;
    for (const [v, w] of adj[u]) { const nd = d + w; if (nd < dist[v]) { dist[v] = nd; prev[v] = u; h.push([nd, v]) } }
  }
  let r = null;
  if (dist[t] < Infinity) { const seq = []; for (let u = t; u >= 0; u = prev[u]) seq.push(u); seq.reverse(); r = { pts: [{ f: p.f, x: p.x, y: p.y }, ...seq.map(i => nodes[i]), { f: q.f, x: q.x, y: q.y }], len: dist[t] } }
  if (pathCache.size > 300) pathCache.clear();
  pathCache.set(ck, r); return r;
}
function segs(r) { const out = []; let cur = []; for (const p of r.pts) { if (cur.length && cur[cur.length - 1].f !== p.f) { out.push(cur); cur = [] } cur.push(p) } if (cur.length) out.push(cur); return out }

// transformação: tela = T + girar(R)·(S · palco)
function toStage(cx, cy) { const dx = cx - TX, dy = cy - TY, c = Math.cos(-R), s = Math.sin(-R); return [(dx * c - dy * s) / S, (dx * s + dy * c) / S] }
function anchor(q, cx, cy) { const c = Math.cos(R), s = Math.sin(R), x = q[0] * S, y = q[1] * S; TX = cx - (x * c - y * s); TY = cy - (x * s + y * c) }
function viewRect() { const m = map.getBoundingClientRect(), mob = innerWidth <= 760, top = mob ? 64 : 0; return { width: m.width, height: m.height - (mob ? sheetH() : 0) - top, top } }
const mid = () => { const r = viewRect(); return [r.width / 2, r.top + r.height / 2] };
let lastS = 0, lastR = 0, hdRaf = 0, lbRaf = 0;
function apply() {
  stage.style.transform = `translate(${TX}px,${TY}px) rotate(${R}rad) scale(${S})`;
  const nb = $('#north'); nb.style.visibility = Math.abs(R) > .02 ? 'visible' : 'hidden'; nb.firstChild.style.transform = `rotate(${R}rad)`;
  if (S !== lastS || R !== lastR) { lastS = S; lastR = R; draw(); if (!lbRaf) lbRaf = requestAnimationFrame(labels) }
  if (!hdRaf) hdRaf = requestAnimationFrame(hdUpdate);
}
function fit() { const fl = D.floors[floor], w = fl.w / UPP[floor], h = fl.h / UPP[floor], r = viewRect(); R = 0; S = Math.min(r.width / w, r.height / h); TX = (r.width - w * S) / 2; TY = r.top + (r.height - h * S) / 2; apply() }
function zoomAt(f, cx, cy) { const q = toStage(cx, cy); S = Math.max(.08, Math.min(8, S * f)); anchor(q, cx, cy); apply() }
function focus(p) { if (!p) return; if (p.f !== floor) setFloor(p.f, 1); const u = UPP[floor]; S = Math.max(S, .6); anchor([p.x / u, p.y / u], ...mid()); stage.classList.add('anim'); apply(); setTimeout(() => stage.classList.remove('anim'), 400) }

// blocos de alta resolução, só os visíveis
const HD = [{ n: 'p0', upp: 2, cx: 6, cy: 4, pw: 10667, ph: 7800 }, { n: 'p1', upp: .5, cx: 3, cy: 4, pw: 5452, ph: 7272 }], CH = 2048, hdEl = $('#hd');
function hdUpdate() {
  hdRaf = 0; const h = HD[floor], fl = D.floors[floor], r = map.getBoundingClientRect(), u = UPP[floor], want = new Set();
  if (S > 1.05) {
    const cs = [[0, 0], [r.width, 0], [0, r.height], [r.width, r.height]].map(([a, b]) => toStage(a, b)), xs = cs.map(c => c[0] * u), ys = cs.map(c => c[1] * u);
    const x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys), cu = CH * h.upp;
    for (let i = 0; i < h.cx; i++) for (let j = 0; j < h.cy; j++) if ((i + 1) * cu > x0 && i * cu < x1 && (j + 1) * cu > y0 && j * cu < y1) want.add(i + '_' + j);
  }
  for (const im of [...hdEl.children]) if (!want.has(im.dataset.k) || im.dataset.f != floor) im.remove();
  for (const k of want) {
    if (hdEl.querySelector(`[data-k="${k}"]`)) continue;
    const [i, j] = k.split('_').map(Number), im = new Image(); im.dataset.k = k; im.dataset.f = floor; im.alt = ''; im.decoding = 'async';
    const w = Math.min(CH, h.pw - i * CH), hh = Math.min(CH, h.ph - j * CH);
    Object.assign(im.style, { left: i * CH * h.upp / fl.w * 100 + '%', top: j * CH * h.upp / fl.h * 100 + '%', width: w * h.upp / fl.w * 100 + '%', height: hh * h.upp / fl.h * 100 + '%' });
    im.src = `hd/${h.n}_${k}.jpg`; hdEl.appendChild(im);
  }
}
function setFloor(f, keep) {
  floor = f; const fl = D.floors[f]; stage.style.width = fl.w / UPP[f] + 'px'; stage.style.height = fl.h / UPP[f] + 'px'; img.src = fl.img; ov.setAttribute('viewBox', `0 0 ${fl.w} ${fl.h}`);
  $('#shapes').innerHTML = D.pois.filter(p => p.f === f && p.p).map(p => `<polygon data-i="${p.i}" points="${p.p.join(' ')}" vector-effect="non-scaling-stroke"/>`).join('');
  $('#floors').innerHTML = D.floors.map((x, i) => `<button class="chip${i === f ? ' on' : ''}" data-f="${i}">${esc(fname(i))}</button>`).join('');
  hiCat(); lastS = 0; if (!keep) fit(); else apply();
}
$('#floors').onclick = e => { const b = e.target.closest('[data-f]'); if (b) setFloor(+b.dataset.f) };
{ const fsb = $('#fs'), de = document.documentElement, req = de.requestFullscreen || de.webkitRequestFullscreen;
  if (!req) fsb.hidden = true;
  else fsb.onclick = () => (document.fullscreenElement || document.webkitFullscreenElement) ? (document.exitFullscreen || document.webkitExitFullscreen).call(document) : req.call(de).catch?.(() => {}); }
$('#zi').onclick =() => zoomAt(1.4, ...mid());
$('#zo').onclick = () => zoomAt(1 / 1.4, ...mid());
$('#north').onclick = () => { const [cx, cy] = mid(), q = toStage(cx, cy); R = 0; anchor(q, cx, cy); stage.classList.add('anim'); apply(); setTimeout(() => stage.classList.remove('anim'), 400) };
map.addEventListener('wheel', e => {
  e.preventDefault(); const r = map.getBoundingClientRect(), cx = e.clientX - r.left, cy = e.clientY - r.top;
  if (e.shiftKey) { const q = toStage(cx, cy); R += e.deltaY > 0 ? .08 : -.08; anchor(q, cx, cy); apply(); return }
  zoomAt(e.deltaY < 0 ? 1.15 : 1 / 1.15, cx, cy);
}, { passive: false });
// gestos: 1 dedo arrasta; 2 dedos arrastam, dão zoom e giram
const ptrs = new Map(); let moved = 0, pinch = 0, g0 = null;
function gesture() { const r = map.getBoundingClientRect(), [a, b] = [...ptrs.values()]; return { cx: (a.x + b.x) / 2 - r.left, cy: (a.y + b.y) / 2 - r.top, d: Math.hypot(a.x - b.x, a.y - b.y), ang: Math.atan2(b.y - a.y, b.x - a.x) } }
map.addEventListener('pointerdown', e => {
  if (e.target.closest('button,#card,#top')) return; try { map.setPointerCapture(e.pointerId) } catch { } ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (ptrs.size === 1) { moved = 0; pinch = 0; const x = e.clientX, y = e.clientY; clearTimeout(lpT); lpT = setTimeout(() => { if (ptrs.size === 1 && moved < 10 && !pinch) radialOpen(x, y) }, 450) }
  if (ptrs.size === 2) { clearTimeout(lpT); const g = gesture(); g0 = { ...g, S, R, q: toStage(g.cx, g.cy) }; pinch = 1 }
});
// segurar o dedo no mapa: roda de opções (pra cima = estou aqui, pra baixo = rota até aqui)
let lpT = 0, radial = null;
function mapPoint(cx, cy) { const r = map.getBoundingClientRect(), u = UPP[floor], [sx, sy] = toStage(cx - r.left, cy - r.top); return { f: floor, x: Math.round(sx * u), y: Math.round(sy * u) } }
function radialOpen(x, y) {
  const pt = mapPoint(x, y), s = storeAt(pt), p = s ? place(s) : { ...pt, n: 'Ponto no mapa' };
  const el = document.createElement('div'); el.id = 'radial'; el.style.left = x + 'px'; el.style.top = y + 'px';
  el.innerHTML = `<b class="ro up">📍 Estou aqui</b><b class="ro dn">🧭 Rota até aqui</b><i class="rc"></i><small>${esc(p.n)}</small>`;
  document.body.appendChild(el); radial = { x, y, p, el, pick: null }; navigator.vibrate?.(15);
}
function radialMove(cx, cy) {
  const dy = cy - radial.y, pick = Math.abs(cx - radial.x) < 90 ? dy < -36 ? 'up' : dy > 36 ? 'dn' : null : null;
  radial.el.querySelector('.rc').style.transform = `translate(${Math.max(-50, Math.min(50, cx - radial.x))}px,${Math.max(-34, Math.min(34, dy))}px)`;
  if (pick !== radial.pick) { radial.pick = pick; radial.el.querySelectorAll('.ro').forEach(b => b.classList.toggle('on', b.classList.contains(pick))); if (pick) navigator.vibrate?.(8) }
}
function radialEnd(go) {
  const { p, pick, el } = radial; radial = null; el.remove(); if (!go || !pick) return;
  if (pick === 'up') { if (!room) { toast('Entre numa sala primeiro.'); return } send('pos', { f: p.f, x: p.x, y: p.y, loja: p.n }); toast('Marcado: você está em ' + p.n) }
  else routeTo(p);
}
map.addEventListener('pointermove', e => {
  if (!ptrs.has(e.pointerId)) return;
  if (radial) { radialMove(e.clientX, e.clientY); return }
  const p = ptrs.get(e.pointerId), dx = e.clientX - p.x, dy = e.clientY - p.y; p.x = e.clientX; p.y = e.clientY;
  if (ptrs.size === 2 && g0) { const g = gesture(); S = Math.max(.08, Math.min(8, g0.S * g.d / g0.d)); let dr = g.ang - g0.ang; if (!g0.rot) { if (Math.abs(dr) > .2) { g0.rot = 1; g0.ang = g.ang } dr = 0 } R = g0.R + dr; anchor(g0.q, g.cx, g.cy); moved = 99; apply(); return }
  if (pinch) return; moved += Math.abs(dx) + Math.abs(dy); TX += dx; TY += dy; apply();
});
function lift(e) { clearTimeout(lpT); const had = ptrs.has(e.pointerId); ptrs.delete(e.pointerId); if (ptrs.size < 2) g0 = null; if (radial && e.type === 'pointercancel') radialEnd(false); return had }
map.addEventListener('pointerup', e => {
  if (radial) { lift(e); radialEnd(true); return }
  if (!lift(e) || moved > 6 || pinch || e.target.closest('button')) return;
  const r = map.getBoundingClientRect(), u = UPP[floor], [sx, sy] = toStage(e.clientX - r.left, e.clientY - r.top); onTap({ f: floor, x: Math.round(sx * u), y: Math.round(sy * u) });
});
map.addEventListener('pointercancel', lift);
map.addEventListener('contextmenu', e => e.preventDefault());
map.addEventListener('selectstart', e => e.preventDefault());
map.addEventListener('touchstart', e => { if (e.touches.length === 1) getSelection()?.removeAllRanges() }, { passive: true });
addEventListener('resize', () => D && apply());

// desenho
const up = (x, y) => Math.abs(R) > .02 ? ` transform="rotate(${(-R * 180 / Math.PI).toFixed(1)} ${x} ${y})"` : '';
function poly(pts, col, w, dash) { if (pts.length < 2) return ''; return `<polyline points="${pts.map(p => p.x + ',' + p.y).join(' ')}" fill="none" stroke="${col}" stroke-width="${w}" stroke-linecap="round" stroke-linejoin="round" vector-effect="non-scaling-stroke"${dash ? ' stroke-dasharray="6 7"' : ''}/>` }
function pin(p, col, label, big, ring) {
  const k = UPP[floor] / S, rad = (big ? 11 : 8) * k;
  return `<g${up(p.x, p.y)}>${ring ? `<circle cx="${p.x}" cy="${p.y}" r="${rad * 1.9}" fill="${col}" fill-opacity=".22"/>` : ''}<circle cx="${p.x}" cy="${p.y}" r="${rad}" fill="${col}" stroke="#fff" stroke-width="${2.5 * k}"/>` +
    (label ? `<text x="${p.x}" y="${p.y - rad - 5 * k}" text-anchor="middle" font-size="${13 * k}" font-weight="700" font-family="-apple-system,BlinkMacSystemFont,Segoe UI,Roboto,sans-serif" fill="#1b1d21" stroke="#fff" stroke-width="${3.5 * k}" paint-order="stroke">${esc(label)}</text>` : '') + '</g>';
}
function draw() {
  if (!D) return; let s = '';
  const me = st.players[actor];
  // linha tracejada = para onde cada um disse que está indo ("Vou pra cá"); some quando a pessoa chega
  for (const id of liveIds()) { const p = st.players[id]; if (id === actor || !p.pos || !p.indo || Date.now() - (p.indoT || 0) > 45 * 60000) continue; const r = path(p.pos, p.indo); if (!r) continue;
    for (const g of segs(r)) if (g[0].f === floor) s += poly(g, colorOf(p), 3, 1);
    if (p.indo.f === floor) { const k = UPP[floor] / S; s += `<text x="${p.indo.x}" y="${p.indo.y - 14 * k}" text-anchor="middle" font-size="${11 * k}" font-weight="700" font-family="-apple-system,Segoe UI,Roboto,sans-serif" fill="${colorOf(p)}" stroke="#fff" stroke-width="${3 * k}" paint-order="stroke">${esc(p.nick)} → ${esc(p.indo.n)}</text>` } }
  if (route) for (const g of segs(route)) if (g[0].f === floor) s += poly(g, '#e0157a', 6);
  if (route && route.pts.some(p => p.f !== floor)) for (const t of D.trans) if (t.f === floor) s += pin(t, '#555', 'Escada');
  if (st.ponto && st.ponto.f === floor) s += pin(st.ponto, '#0f8a5f', '★ ' + st.ponto.n, 1, 1);
  for (const id in st.meets) { const m = st.meets[id]; if (m.f === floor) s += pin(m, '#0f8a5f', '⌖ ' + m.nome + (m.hora ? ' ' + m.hora : ''), 1) }
  if (A && A.f === floor) s += pin(A, '#1b1d21', A.n || 'Saída'); if (B && B.f === floor) s += pin(B, '#e0157a', B.n || 'Destino', 1);
  for (const id of liveIds()) {
    const p = st.players[id]; if (!p.pos || p.pos.f !== floor) continue;
    const old = Date.now() - p.pos.t > 15 * 60000;
    s += pin(p.pos, old ? '#9aa0a6' : colorOf(p), (p.nick || '?') + (id === actor ? ' (você)' : '') + ' · ' + ago(p.pos.t), 1, id === actor);
  }
  if (pendingPick && pendingPick.f === floor) s += pin(pendingPick, '#0f8a5f', 'Aqui');
  $('#dyn').innerHTML = s;
  for (const el of $('#shapes').querySelectorAll('.sel')) el.classList.remove('sel');
  for (const q of [sel, A, B]) if (q && q.i != null) { const el = $('#shapes').querySelector(`[data-i="${q.i}"]`); if (el) el.classList.add('sel') }
  void me;
}
function labels() {
  lbRaf = 0; const k = S / UPP[floor], fs = 11 / k; let s = ''; const boxes = [];
  const list = D.pois.filter(p => p.f === floor && p.p).sort((a, b) => ((catSel && b.g === catSel) - (catSel && a.g === catSel)) || b.bw * b.bh - a.bw * a.bh);
  for (const p of list) {
    const hot = catSel && p.g === catSel;
    if (catSel && !hot) continue; // com categoria: só os nomes dela
    if (!hot && (p.bw * k < p.n.length * 6.2 + 6 || p.bh * k < 14)) continue;
    const w = (p.n.length * 6.6 + 6) / k / 2, h = 9 / k; // não deixa nomes se sobreporem
    if (boxes.some(b => Math.abs(b[0] - p.x) < w + b[2] && Math.abs(b[1] - p.y) < h + b[3])) continue;
    boxes.push([p.x, p.y, w, h]);
    s += `<text x="${p.x}" y="${p.y}"${up(p.x, p.y)}${hot ? ' class="hot"' : ''} style="font-size:${fs}px;stroke-width:${3 / k}px">${esc(p.n)}</text>`;
  }
  $('#labels').innerHTML = s;
}
function hiCat() { for (const el of $('#shapes').children) el.classList.toggle('cat', !!catSel && D.pois[+el.dataset.i].g === catSel) }
function inPoly(pt, poly) { let c = false; for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) { const [xi, yi] = poly[i], [xj, yj] = poly[j]; if ((yi > pt.y) !== (yj > pt.y) && pt.x < (xj - xi) * (pt.y - yi) / (yj - yi) + xi) c = !c } return c }
function storeAt(p) { return D.pois.find(q => q.f === p.f && q.p && inPoly(p, q.p)) || nearestPoi(p, 40 * UPP[floor] / S) }
function nearestPoi(p, maxd) { let b = null, bd = maxd ** 2; for (const q of D.pois) { if (q.f !== p.f) continue; const d = (q.x - p.x) ** 2 + (q.y - p.y) ** 2; if (d < bd) { bd = d; b = q } } return b }
function nearestList(p, n = 8) { return D.pois.filter(q => q.f === p.f).map(q => [q, (q.x - p.x) ** 2 + (q.y - p.y) ** 2]).sort((a, b) => a[1] - b[1]).slice(0, n).map(a => a[0]) }

let pendingPick = null;
function hint(t) { const h = $('#hint'); h.textContent = t; h.style.display = t ? 'block' : 'none' }
function onTap(p) {
  if (pickCb) { const s = storeAt(p); const cb = pickCb; pickCb = null; hint(''); cb(s ? place(s) : { f: p.f, x: p.x, y: p.y, n: 'Ponto no mapa' }); return }
  const hit = storeAt(p); if (hit) { card(hit); return }
  const pl = liveIds().map(id => [id, st.players[id]]).find(([, q]) => q.pos && q.pos.f === p.f && Math.hypot(q.pos.x - p.x, q.pos.y - p.y) < 30 * UPP[floor] / S);
  if (pl) playerCard(pl[0]); else card(null);
}
const place = s => ({ f: s.f, x: s.x, y: s.y, n: s.n, i: s.i });

// cartão de loja
function card(p) {
  sel = p; const c = $('#card'); if (!p) { c.hidden = true; draw(); return }
  c.innerHTML = `<div class="row"><h2 class="grow">${esc(p.n)}</h2><button class="x" data-c="x" aria-label="Fechar">×</button></div>
  <p>${esc([p.c, fname(p.f), p.s].filter(Boolean).join(' · '))}</p>
  <div class="row"><button class="btn" data-c="go">Rota até aqui</button><button class="btn sec" data-c="here">Estou aqui</button>
  <button class="btn sec" data-c="indo">Vou pra cá</button><button class="btn sec" data-c="meet">Encontro aqui</button></div>`;
  c.hidden = false; draw();
}
$('#card').onclick = e => {
  const b = e.target.closest('[data-c]'); if (!b) return; const a = b.dataset.c;
  if (sel && !sel.player) {
    const p = place(sel);
    if (a === 'go') routeTo(p);
    else if (a === 'here') send('pos', { f: p.f, x: p.x, y: p.y, loja: p.n });
    else if (a === 'indo') { send('indo', { f: p.f, x: p.x, y: p.y, n: p.n }); routeTo(p) }
    else if (a === 'meet') newMeet(p);
  } else if (sel?.player) {
    const id = sel.player, q = st.players[id];
    if (a === 'go' && q?.pos) routeTo({ ...q.pos, n: q.nick });
    else if (a === 'ask') askLoc(id);
  }
  card(null);
};
function playerCard(id) {
  const q = st.players[id]; sel = { player: id }; const c = $('#card');
  c.innerHTML = `<div class="row">${avatar(q)}<h2 class="grow">${esc(q.nick || '?')}</h2><button class="x" data-c="x" aria-label="Fechar">×</button></div>
  <p>${esc(q.pos ? (q.pos.loja || fname(q.pos.f)) + ' · ' + ago(q.pos.t) : 'sem localização')}${q.indo ? ' · indo para ' + esc(q.indo.n) : ''}</p>
  <div class="row"><button class="btn" data-c="go"${q.pos ? '' : ' disabled'}>Rota até ${esc(q.nick)}</button><button class="btn sec" data-c="ask">Pedir localização</button></div>`;
  c.hidden = false;
}
let routeMe = false;
function routeTo(p) {
  const mine = st.players[actor]?.pos; routeMe = true; A = mine ? { ...mine, n: 'Você' } : null; B = p; $('#qa').value = A?.n || ''; $('#qb').value = p.n || '';
  if (!mine) toast('Marque onde você está (segure o dedo no mapa e arraste pra cima) pra traçar a rota.');
  calc();
}
// barrinha da rota no topo do mapa
function routeBar() {
  const el = $('#routebar'); if (!B) { el.hidden = true; return }
  const fl = route ? [...new Set(route.pts.map(p => p.f))] : [];
  el.hidden = false;
  el.innerHTML = `<span style="font-size:20px">🧭</span><span class="grow">${route ? '' : A ? 'Sem caminho até ' : 'Marque onde está pra ir até '}<b>${esc(B.n || 'destino')}</b>${route && fl.length > 1 ? `<small style="display:block;font-weight:500;opacity:.7">${fl.map(f => `<a href="#" data-rf="${f}" style="color:inherit">${esc(fname(f))}</a>`).join(' → ')} · escada rolante</small>` : route ? `<small style="display:block;font-weight:500;opacity:.7">${esc(fname(fl[0]))}${routeMe ? ' · segue sua localização' : ''}</small>` : ''}</span><button class="x" id="rbX" aria-label="Encerrar rota">×</button>`;
}
$('#routebar').onclick = e => {
  if (e.target.closest('#rbX')) { A = B = route = null; routeMe = false; $('#qa').value = $('#qb').value = ''; calc(); return }
  const a = e.target.closest('[data-rf]'); if (a && route) { e.preventDefault(); focus(route.pts.find(p => p.f === +a.dataset.rf)) }
};
function calc() {
  route = A && B ? path(A, B) : null; routeBar(); const fl = route ? [...new Set(route.pts.map(p => p.f))] : [];
  $('#res').innerHTML = A && B ? `<div class="box">${route ? 'Rota traçada' + (fl.length > 1 ? ' com troca de piso pela escada rolante.' : ' no ' + esc(fname(fl[0])) + '.') : 'Não achei caminho.'}${fl.length > 1 ? '<div class="row" style="margin-top:8px">' + fl.map((f, i) => `<button class="btn sec sm" data-rf="${f}">${i + 1}. ${esc(fname(f))}</button>`).join('') + '</div>' : ''}</div>` : '';
  draw(); if (route) focus(A || B);
}
$('#res').onclick = e => { const b = e.target.closest('[data-rf]'); if (b && route) focus(route.pts.find(p => p.f === +b.dataset.rf)) };
$('#swap').onclick = () => { [A, B] = [B, A]; $('#qa').value = A?.n || ''; $('#qb').value = B?.n || ''; calc() };
$('#clr').onclick = () => { A = B = route = null; $('#qa').value = $('#qb').value = ''; calc() };

// busca com sugestões
function suggest(inp, ul, cb) {
  let selI = 0, items = [];
  const show = () => {
    const q = norm(inp.value.trim()); items = !q ? [] : D.pois.filter(p => norm(p.n + ' ' + p.c + ' ' + p.s).includes(q)).slice(0, 30);
    ul.hidden = !items.length; selI = 0; ul.innerHTML = items.map((p, i) => `<li data-i="${i}"${i ? '' : ' class="on"'}>${esc(p.n)} <small>· ${esc(fname(p.f))}${p.c ? ' · ' + esc(p.c) : ''}</small></li>`).join('');
  };
  inp.addEventListener('input', show); inp.addEventListener('focus', show); inp.addEventListener('blur', () => setTimeout(() => ul.hidden = true, 150));
  inp.addEventListener('keydown', e => { if (e.key === 'Enter' && items[selI]) { pick(items[selI]); e.preventDefault() } });
  ul.addEventListener('mousedown', e => { const li = e.target.closest('li'); if (li) pick(items[+li.dataset.i]) });
  function pick(p) { inp.value = p.n; ul.hidden = true; cb(place(p)) }
}

// aba Lojas
function renderCats() { const gs = [...new Set(D.pois.map(p => p.g).filter(Boolean))].sort(); $('#cats').innerHTML = ['', ...gs].map(g => `<button class="chip${g === catSel ? ' on' : ''}" data-g="${esc(g)}">${esc(g || 'Todas')}</button>`).join('') }
$('#cats').onclick = e => {
  const b = e.target.closest('[data-g]'); if (!b) return; catSel = b.dataset.g; renderCats(); renderList();
  if (catSel && !D.pois.some(p => p.f === floor && p.g === catSel)) { const o = D.pois.find(p => p.g === catSel); if (o) setFloor(o.f) }
  hiCat(); lastS = 0; apply();
};
function renderList() {
  const q = norm($('#ql2').value.trim()); let last = '', h = '';
  const items = D.pois.filter(p => (!catSel || p.g === catSel) && (!q || norm(p.n + ' ' + p.c + ' ' + p.g + ' ' + p.s).includes(q)));
  for (const p of items) {
    const L = norm(p.n)[0]?.toUpperCase() || '#', l = /[A-Z]/.test(L) ? L : '#';
    if (l !== last) { h += (last ? '</ul>' : '') + `<div class="letter">${l}</div><ul class="list">`; last = l }
    h += `<li data-i="${p.i}"><span class="grow">${esc(p.n)}<small>${esc([p.c, fname(p.f)].filter(Boolean).join(' · '))}</small></span></li>`;
  }
  $('#llist').innerHTML = items.length ? h + '</ul>' : '<p class="note">Nada encontrado.</p>';
}
$('#ql2').addEventListener('input', renderList);
$('#llist').onclick = e => { const li = e.target.closest('[data-i]'); if (!li) return; const p = D.pois[+li.dataset.i]; focus(p); card(p) };

/* ================= painel deslizante e abas ================= */
const sheet = $('#sheet'), SNAP = () => [128, Math.round(innerHeight * .45), Math.round(innerHeight * .88)]; let shIdx = 1, shPx = null;
function sheetH() { return shPx ?? SNAP()[shIdx] }
function setSheet(i) { shIdx = i; shPx = null; document.documentElement.style.setProperty('--sh', sheetH() + 'px'); setTimeout(() => D && apply(), 260) }
setSheet(1); addEventListener('resize', () => setSheet(shIdx));
{
  let y0 = null, h0 = 0, dragged = 0;
  const down = e => { if (innerWidth > 760) return; y0 = e.clientY; h0 = sheetH(); dragged = 0; sheet.classList.add('drag') };
  const move = e => { if (y0 == null) return; const dy = y0 - e.clientY; if (Math.abs(dy) > 4) dragged = 1; if (!dragged) return; shPx = Math.max(96, Math.min(innerHeight * .92, h0 + dy)); document.documentElement.style.setProperty('--sh', shPx + 'px') };
  const end = () => { if (y0 == null) return; y0 = null; sheet.classList.remove('drag'); if (!dragged) { setSheet((shIdx + 1) % 3); return } const s = SNAP(); let bi = 0; s.forEach((v, i) => { if (Math.abs(v - shPx) < Math.abs(s[bi] - shPx)) bi = i }); setSheet(bi) };
  for (const el of [$('#grab'), sheet.querySelector('header')]) { el.addEventListener('pointerdown', e => { el.setPointerCapture(e.pointerId); down(e) }); el.addEventListener('pointermove', move); el.addEventListener('pointerup', end); el.addEventListener('pointercancel', end) }
}
function tab(t) { for (const x of document.querySelectorAll('nav button')) x.classList.toggle('on', x.dataset.t === t); for (const x of document.querySelectorAll('.tab')) x.classList.toggle('on', x.id === 't-' + t); if (innerWidth <= 760 && shIdx === 0) setSheet(1);  }
$('#nav').onclick = e => { const b = e.target.closest('button'); if (b) tab(b.dataset.t) };

/* ================= sala (relays Nostr, conteúdo criptografado) ================= */
const RELAYS = ['wss://relay.damus.io', 'wss://nos.lol', 'wss://relay.primal.net', 'wss://nostr.mom'];
const KIND = 4078, EPH = 24078;
let room = null, pool = null, aesKey = null, mySk = null, myPub = null, actor = null;
function parseHash() {
  const h = new URLSearchParams(location.hash.slice(1)); const s = h.get('s'); if (!s) return null;
  const [k, admin] = s.split('.'); if (!k || !/^[0-9a-f]{64}$/.test(admin || '')) return null;
  return { k, admin, adminSk: h.get('k') };
}
async function openRoom(r) {
  room = r; const raw = unb64(r.k);
  aesKey = await crypto.subtle.importKey('raw', raw, 'AES-GCM', false, ['encrypt', 'decrypt']);
  room.tag = hex(new Uint8Array(await crypto.subtle.digest('SHA-256', raw))).slice(0, 32);
  const kk = 'dp:' + room.tag;
  if (r.adminSk && /^[0-9a-f]{64}$/.test(r.adminSk)) { ls.set(kk + ':sk', r.adminSk); history.replaceState(null, '', location.pathname + location.search + '#s=' + r.k + '.' + r.admin) }
  let sk = ls.get(kk + ':sk', null); if (!sk) { sk = hex(generateSecretKey()); ls.set(kk + ':sk', sk) }
  mySk = unhex(sk); myPub = getPublicKey(mySk); actor = ls.get(kk + ':actor', myPub);
  if (actor !== myPub && !isAdmin()) actor = myPub;
  pool = new SimplePool();
  pool.subscribeMany(RELAYS, [{ kinds: [KIND], '#t': [room.tag], limit: 3000 }, { kinds: [EPH], '#t': [room.tag], since: Math.floor(Date.now() / 1000) - 60 }], {
    onevent: ev => onEvent(ev), oneose: () => { loaded = true; render() }
  });
  setTimeout(() => { loaded = true; render() }, 4000);
  setInterval(beat, 20000); beat();
}
const isAdmin = () => room && myPub === room.admin;
const LK = k => 'dp:' + room.tag + ':' + k;
async function enc(obj) { const iv = crypto.getRandomValues(new Uint8Array(12)); const ct = await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, aesKey, new TextEncoder().encode(JSON.stringify(obj))); return b64(iv) + '.' + b64(ct) }
async function dec(s) { const [iv, ct] = s.split('.'); const pt = await crypto.subtle.decrypt({ name: 'AES-GCM', iv: unb64(iv) }, aesKey, unb64(ct)); return JSON.parse(new TextDecoder().decode(pt)) }
async function publish(kind, payload) {
  const ev = finalizeEvent({ kind, created_at: Math.floor(Date.now() / 1000), tags: [['t', room.tag]], content: await enc(payload) }, mySk);
  onEvent(ev); // aplica localmente na hora
  const rs = await Promise.allSettled(pool.publish(RELAYS, ev)); netOk(rs.some(x => x.status === 'fulfilled'));
}
function netOk(v) { $('#net').classList.toggle('on', v) }
// envia como o ator atual (você ou um bot, se for admin)
// as: omitido = ator atual; null = eu mesmo (ações de admin/sistema)
const asOf = as => as === undefined ? (actor !== myPub ? actor : undefined) : (as || undefined);
function send(t, d, as) { return publish(KIND, { t, d, as: asOf(as), ts: Date.now(), v: VER }) }
function sendEph(t, d, as) { return publish(EPH, { t, d, as: asOf(as), ts: Date.now(), v: VER }) }
function beat() { if (room) sendEph('on', {}, null) }

/* ================= estado (reconstruído a partir do histórico) ================= */
const events = new Map(); let loaded = false;
const online = {}, holds = {};
let st = fresh();
function fresh() { return { players: {}, meets: {}, fase: 'chegada', ponto: null, timer: null, draw: null, pulls: {}, revealed: false, reveal: null, trocas: {}, swaps: [], chat: [], pedidos: [], expelled: {} } }
// versões: suba VER (e version.txt) a cada atualização; suba MIN_VER quando o formato do jogo mudar
const VER = 16, MIN_VER = 6;
const GAME_EV = new Set(['fase', 'ponto', 'timer', 'sorteio', 'puxar', 'soltar', 'trocar', 'revelado', 'chegou', 'status', 'indo', 'reset']);
function newVersion() { if (sessionStorage.getItem('dp:reloaded') == VER) return; sessionStorage.setItem('dp:reloaded', VER); toast('Nova versão do app, atualizando…'); setTimeout(() => location.reload(), 1200) }
setInterval(() => fetch('version.txt?' + Date.now(), { cache: 'no-store' }).then(r => r.ok ? r.text() : '').then(t => { if (+t > VER) newVersion() }).catch(() => {}), 60000);
const ADMIN_ONLY = new Set(['limpar', 'fase', 'ponto', 'timer', 'sorteio', 'expulsar', 'bot', 'reset', 'revelado']);
async function onEvent(ev) {
  if (events.has(ev.id) || !verifyEvent(ev)) return;
  let m; try { m = await dec(ev.content) } catch { return }
  if (!m || typeof m.t !== 'string') return;
  const fromAdmin = ev.pubkey === room.admin;
  if ((m.as || ADMIN_ONLY.has(m.t)) && !fromAdmin) return;
  const v = +m.v || 0;
  if (v > VER) { newVersion(); return } // alguém já está numa versão mais nova: atualiza
  if (v < MIN_VER && GAME_EV.has(m.t)) return; // estado de jogo de versões antigas é ignorado
  const who = m.as || ev.pubkey, ts = Math.min(Number(m.ts) || ev.created_at * 1000, Date.now() + 60000);
  if (ev.kind === EPH) {
    if (m.t === 'on') { online[who] = Date.now(); if (fromAdmin) online.__admin = Date.now() }
    if (m.t === 'hold') holds[who] = { on: !!m.d?.on, seq: m.d?.seq, at: Date.now() };
    events.set(ev.id, null); scheduleRender(); return;
  }
  events.set(ev.id, { who, t: m.t, d: m.d || {}, ts, id: ev.id });
  reduce(); scheduleRender();
}
let lastWipe = null;
// depois de um 'limpar': esquece o que é local desta sala e pede o perfil de novo
function wiped() { for (const k of Object.keys(localStorage)) if (k.startsWith('dp:' + room.tag + ':') && !/:(sk|ecdh:.*)$/.test(k)) localStorage.removeItem(k); actor = myPub; A = B = route = null; routeMe = false; setTimeout(routeBar); pickCb = null; hint(''); profAsked = 0; chatSeen = Date.now(); if (drawOpen) $('#drawClose').click(); toast('O admin apagou tudo. Começando do zero!') }
function reduce() {
  // relógios de celulares diferem: ações de um sorteio sempre vêm depois do próprio sorteio
  const key = e => e.d?.seq && ['puxar', 'soltar', 'trocar', 'revelado'].includes(e.t) ? Math.max(e.ts, e.d.seq + 1) : e.ts;
  // 'limpar' (admin) apaga TUDO que veio antes: recomeça do zero
  let all = [...events.values()].filter(Boolean); const wipe = Math.max(0, ...all.filter(e => e.t === 'limpar').map(e => e.ts));
  if (wipe) all = all.filter(e => e.ts > wipe);
  if (wipe !== lastWipe) { if (lastWipe != null && wipe > lastWipe) wiped(); lastWipe = wipe }
  const s = fresh(), list = all.sort((a, b) => key(a) - key(b) || (a.id < b.id ? -1 : 1));
  const P = id => s.players[id] ??= { id, trilha: [] };
  for (const { who, t, d, ts } of list) {
    switch (t) {
      case 'perfil': Object.assign(P(who), { nick: String(d.nick || '').slice(0, 20), cor: okColor(d.cor), foto: okPhoto(d.foto), ecdh: d.ecdh }); break;
      case 'bot': Object.assign(P(d.id), { nick: String(d.nick || 'Bot').slice(0, 20), cor: okColor(d.cor), bot: true, ecdh: d.ecdh, foto: '' }); break;
      case 'pos': { const p = P(who); if (typeof d.x !== 'number') break; p.pos = { f: d.f | 0, x: d.x, y: d.y, loja: String(d.loja || '').slice(0, 60), t: ts }; p.trilha.push(p.pos); if (p.trilha.length > 120) p.trilha.shift();
        // chegou onde estava indo (mesma loja ou bem perto): a linha "indo para" some
        if (p.indo && (p.indo.n === p.pos.loja || (p.indo.f === p.pos.f && Math.hypot(p.indo.x - p.pos.x, p.indo.y - p.pos.y) < 300))) p.indo = null;
        break }
      case 'indo': P(who).indo = d && typeof d.x === 'number' ? { f: d.f | 0, x: d.x, y: d.y, n: String(d.n || '').slice(0, 60) } : null; P(who).indoT = ts; break;
      case 'status': P(who).status = d.s === 'pronto' ? 'pronto' : 'comprando'; break;
      case 'chegou': P(who).chegou = ts; break;
      case 'pedir': s.pedidos.push({ de: who, alvo: d.alvo, ts }); break;
      case 'encontro': if (d.id && typeof d.x === 'number') s.meets[d.id] = { nome: String(d.nome || 'Encontro').slice(0, 40), hora: String(d.hora || '').slice(0, 5), f: d.f | 0, x: d.x, y: d.y, local: String(d.local || '').slice(0, 60), por: who }; break;
      case 'encontro_del': delete s.meets[d.id]; break;
      case 'fase': if (['chegada', 'sorteio', 'compras', 'reencontro'].includes(d.fase)) s.fase = d.fase; break;
      case 'ponto': s.ponto = typeof d.x === 'number' ? { f: d.f | 0, x: d.x, y: d.y, n: String(d.n || 'Ponto').slice(0, 60) } : null; break;
      case 'timer': s.timer = { start: +d.start, dur: +d.dur, paused: d.paused ? +d.paused : 0 }; break;
      case 'sorteio': s.draw = d; s.pulls = {}; s.revealed = false; s.reveal = null; s.trocas = {}; break;
      case 'puxar': // pegar um card livre (se já tinha um, devolve o antigo)
        if (s.draw && !s.revealed && d.seq === s.draw.seq && s.draw.ids.includes(who) && d.card >= 0 && d.card < s.draw.ids.length && !Object.values(s.pulls).includes(d.card)) { s.pulls[who] = d.card; delete s.trocas[who] } break;
      case 'soltar': if (s.draw && !s.revealed && d.seq === s.draw.seq) { delete s.pulls[who]; delete s.trocas[who] } break;
      case 'trocar': { // troca acontece quando os dois pedem um pro outro
        if (!s.draw || s.revealed || d.seq !== s.draw.seq || s.pulls[who] == null) break;
        const o = d.com; if (!o || s.pulls[o] == null || o === who) { delete s.trocas[who]; break }
        if (s.trocas[o] === who) { [s.pulls[who], s.pulls[o]] = [s.pulls[o], s.pulls[who]]; delete s.trocas[o]; delete s.trocas[who]; s.swaps.push({ a: who, b: o, ts }) } else s.trocas[who] = o;
        break }
      case 'revelado': if (s.draw && d.seq === s.draw.seq && d.pairs) { s.revealed = true; s.reveal = d } break;
      case 'sair': delete s.players[who]; break;
      case 'chat': { const m = String(d.m || '').trim().slice(0, 500); if (m) (s.chat ??= []).push({ who, m, ts }); break }
      case 'expulsar': s.expelled[d.id] = true; break;
      case 'reset': s.fase = 'chegada'; s.draw = null; s.pulls = {}; s.revealed = false; s.reveal = null; s.trocas = {}; s.timer = null; s.meets = {}; for (const p of Object.values(s.players)) { p.chegou = 0; p.status = ''; p.indo = null } break;
    }
  }
  st = s;
}
const liveIds = () => Object.keys(st.players).filter(id => !st.expelled[id] && st.players[id].nick);
const isOnline = id => st.players[id]?.bot ? Date.now() - (online.__admin || 0) < 60000 : Date.now() - (online[id] || 0) < 60000;
let rq = 0; function scheduleRender() { if (!rq) rq = setTimeout(() => { rq = 0; render() }, 30) }

/* ================= amigo secreto: chaves e sorteio criptografado ================= */
const EC = { name: 'ECDH', namedCurve: 'P-256' };
async function ecdhKeys(id) {
  const k = LK('ecdh:' + id); let j = ls.get(k, null);
  if (!j) { const kp = await crypto.subtle.generateKey(EC, true, ['deriveKey']); j = { pub: await crypto.subtle.exportKey('jwk', kp.publicKey), priv: await crypto.subtle.exportKey('jwk', kp.privateKey) }; ls.set(k, j) }
  return j;
}
async function aesFrom(privJwk, pubJwk, use) {
  const priv = await crypto.subtle.importKey('jwk', privJwk, EC, false, ['deriveKey']), pub = await crypto.subtle.importKey('jwk', pubJwk, EC, false, []);
  return crypto.subtle.deriveKey({ name: 'ECDH', public: pub }, priv, { name: 'AES-GCM', length: 256 }, false, [use]);
}
async function doDraw() {
  const ids = liveIds().filter(id => st.players[id].ecdh);
  if (ids.length < 3) { toast('Precisa de pelo menos 3 pessoas com perfil pra sortear.'); return }
  // cada card esconde uma pessoa; o conteúdo fica só no aparelho do admin até a revelação
  const seq = Date.now(), cards = [...ids].sort(() => Math.random() - .5);
  ls.set(LK('cards:' + seq), cards);
  await send('sorteio', { seq, ids }, null);
  await send('fase', { fase: 'sorteio' }, null);
}
// admin: na revelação, cada um recebe (criptografado) quem está no card que segura; ninguém tira a si mesmo
let revealing = 0;
async function doReveal() {
  const d = st.draw; if (!isAdmin() || !d || st.revealed || revealing === d.seq) return; revealing = d.seq;
  const cards = ls.get(LK('cards:' + d.seq), null); if (!cards) { toast('Este aparelho não tem as cartas deste sorteio. Sorteie de novo.'); return }
  const hs = d.ids, alvo = Object.fromEntries(hs.map(h => [h, cards[st.pulls[h]]]));
  for (let k = 0; k < 50 && hs.some(h => alvo[h] === h); k++) // conserta quem tirou a si mesmo trocando com alguém
    for (const h of hs) if (alvo[h] === h) { const o = hs.find(x => x !== h && alvo[x] !== h && alvo[h] !== x); if (o) [alvo[h], alvo[o]] = [alvo[o], alvo[h]] }
  const kp = await crypto.subtle.generateKey(EC, true, ['deriveKey']), priv = await crypto.subtle.exportKey('jwk', kp.privateKey), eph = await crypto.subtle.exportKey('jwk', kp.publicKey);
  const pairs = {};
  for (const h of hs) {
    const key = await aesFrom(priv, st.players[h].ecdh, 'encrypt'), iv = crypto.getRandomValues(new Uint8Array(12));
    pairs[h] = b64(iv) + '.' + b64(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, key, new TextEncoder().encode(JSON.stringify({ alvo: alvo[h] }))));
  }
  await send('revelado', { seq: d.seq, eph, pairs }, null);
}
const targetCache = {};
async function myTarget(id = actor) {
  const d = st.reveal; if (!d || !d.pairs[id]) return null; const ck = d.seq + ':' + id; if (ck in targetCache) return targetCache[ck];
  const j = ls.get(LK('ecdh:' + id), null); if (!j) return targetCache[ck] = null;
  try { const key = await aesFrom(j.priv, d.eph, 'decrypt'), [iv, ct] = d.pairs[id].split('.'); const r = JSON.parse(new TextDecoder().decode(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: unb64(iv) }, key, unb64(ct)))); return targetCache[ck] = r.alvo }
  catch { return targetCache[ck] = null }
}

/* ================= perfil e entrada ================= */
// cor de cada um: só a própria pessoa escolhe
function colorOf(p) { return okColor(p?.cor) }
const hsl2hex = (h, s, l) => { s /= 100; l /= 100; const f = n => { const k = (n + h / 30) % 12, c = l - s * Math.min(l, 1 - l) * Math.max(-1, Math.min(k - 3, 9 - k, 1)); return Math.round(c * 255).toString(16).padStart(2, '0') }; return '#' + f(0) + f(8) + f(4) };
function theme(c) { c = okColor(c); const r = document.documentElement.style; r.setProperty('--acc', c); r.setProperty('--acc2', `light-dark(color-mix(in srgb,${c} 14%,#fff),color-mix(in srgb,${c} 30%,#000))`); document.querySelector('meta[name=theme-color]').content = c }
function avatar(p, cls = 'av') { const f = okPhoto(p?.foto); return f ? `<img class="${cls}" style="--c:${colorOf(p)}" src="${f}" alt="">` : `<span class="${cls}" style="--c:${colorOf(p)}">${esc((p?.nick || '?')[0].toUpperCase())}</span>` }
// aparência: 'dark' (padrão), 'light' ou 'auto' (segue o celular); fica só neste aparelho
function setScheme(v) { v = ['auto', 'light', 'dark'].includes(v) ? v : 'dark'; localStorage.setItem('dp:scheme', v); document.documentElement.style.colorScheme = v === 'auto' ? 'light dark' : v; document.documentElement.dataset.scheme = v }
setScheme(localStorage.getItem('dp:scheme') || 'dark');
function modal(html) { $('#mbody').innerHTML = html; $('#modal').hidden = false } function closeModal() { $('#modal').hidden = true }
async function photoFrom(file) {
  const bm = await createImageBitmap(file), c = document.createElement('canvas'); c.width = c.height = 112; const s = Math.min(bm.width, bm.height);
  c.getContext('2d').drawImage(bm, (bm.width - s) / 2, (bm.height - s) / 2, s, s, 0, 0, 112, 112); return c.toDataURL('image/jpeg', .72);
}
function profileModal() {
  const me = st.players[myPub] || {}; let foto = me.foto || ls.get(LK('foto'), '');
  let pcor = me.cor && me.cor !== '#888' ? me.cor : COLORS[Math.random() * COLORS.length | 0];
  modal(`<h2>Quem é você?</h2><p class="note" style="margin-top:4px">Seu nome e foto aparecem pra galera e no sorteio.</p>
  <label for="pn">Apelido</label><input id="pn" maxlength="20" value="${esc(me.nick || ls.get(LK('nick'), ''))}" placeholder="Ex.: Bia">
  <label>Foto</label><div class="row" id="photoRow"><span id="photoPrev">${avatar({ foto, nick: me.nick, cor: me.cor })}</span><label class="btn sec" style="margin:0;display:grid;place-items:center">Escolher foto<input id="pf" type="file" accept="image/*" hidden></label></div>
  <div id="cropBox" hidden><div id="crop"><img id="cropImg" alt=""></div><input type="range" id="cropZ" min="1" max="4" step="0.01" value="1" aria-label="Zoom da foto"><p class="note" style="margin:4px 0 0;text-align:center">Arraste pra posicionar · pince ou use a barra pra dar zoom</p><div class="row" style="margin-top:8px"><button class="btn grow" id="cropOk" type="button">Usar foto</button><button class="btn sec" id="cropNo" type="button">Cancelar</button></div></div>
  <label>Aparência</label><div class="seg" id="pTheme">${[['auto', 'Automático'], ['light', 'Claro'], ['dark', 'Escuro']].map(([v, t]) => `<button type="button" data-th="${v}" class="${(localStorage.getItem('dp:scheme') || 'dark') === v ? 'on' : ''}">${t}</button>`).join('')}</div>
  <label>Sua cor (tema do app e seu pino no mapa)</label><div id="cwheel" role="slider" aria-label="Roda de cores: toque ou arraste" tabindex="0"><i id="cdot"></i><span id="cmid" style="background:${pcor}"></span></div>
  <div class="row" style="margin-top:18px"><button class="btn grow" id="psave">${me.nick ? 'Salvar' : 'Entrar'}</button>${me.nick ? '<button class="btn sec" id="pclose">Fechar</button>' : ''}</div>
  ${me.nick ? '<div class="row" style="margin-top:22px"><button class="btn sec danger grow" id="pout">Sair da sala</button></div>' : ''}`);
  $('#pclose')?.addEventListener('click', () => { closeModal(); render() });
  $('#pout')?.addEventListener('click', async () => {
    if (!confirm('Sair da sala? Seu perfil some pra galera e este aparelho esquece a sala.')) return;
    await send('sair', {}, null);
    for (const k of Object.keys(localStorage)) if (k.startsWith('dp:' + room.tag + ':')) localStorage.removeItem(k);
    location.replace(location.pathname);
  });
  // roda de cores: ângulo = matiz, distância do centro = saturação
  const wh = $('#cwheel'), setDot = (a, r) => { $('#cdot').style.transform = `rotate(${a}deg) translateY(${-r}px)` };
  const pick = c => { pcor = okColor(c); theme(pcor); $('#cmid').style.background = pcor };
  const at = e => { const b = wh.getBoundingClientRect(), dx = e.clientX - b.left - b.width / 2, dy = e.clientY - b.top - b.height / 2;
    const a = (Math.atan2(dx, -dy) * 180 / Math.PI + 360) % 360, r = Math.min(1, Math.hypot(dx, dy) / (b.width / 2));
    setDot(a, Math.max(.3, r) * 86); pick(hsl2hex(a, 35 + Math.max(.3, r) * 60, 48)) };
  wh.onpointerdown = e => { wh.setPointerCapture(e.pointerId); at(e); wh.onpointermove = at }; wh.onpointerup = wh.onpointercancel = () => wh.onpointermove = null;
  wh.onkeydown = e => { if (e.key !== 'ArrowLeft' && e.key !== 'ArrowRight') return; e.preventDefault(); const b = wh.getBoundingClientRect(); const a = (parseFloat(wh.dataset.a || 0) + (e.key === 'ArrowRight' ? 15 : -15) + 360) % 360; wh.dataset.a = a; setDot(a, 78); pick(hsl2hex(a, 85, 48)) };
  setDot(0, 0);
  $('#pTheme').onclick = e => { const b = e.target.closest('[data-th]'); if (!b) return; setScheme(b.dataset.th); $('#pTheme').querySelectorAll('button').forEach(x => x.classList.toggle('on', x === b)) };
  // recorte: arrastar posiciona, pinça/barra dá zoom; sai um quadrado 160x160
  $('#pf').onchange = async e => {
    const f = e.target.files[0]; e.target.value = ''; if (!f) return;
    let bm; try { bm = await createImageBitmap(f) } catch { toast('Não consegui abrir essa imagem.'); return }
    const box = $('#crop'), img = $('#cropImg'), zr = $('#cropZ'), V = () => box.clientWidth;
    const c0 = document.createElement('canvas'), sc = Math.min(1, 1600 / Math.max(bm.width, bm.height)); c0.width = bm.width * sc; c0.height = bm.height * sc; c0.getContext('2d').drawImage(bm, 0, 0, c0.width, c0.height);
    img.src = c0.toDataURL('image/jpeg', .9); $('#cropBox').hidden = false; $('#photoRow').hidden = true;
    const W = c0.width, H = c0.height; let z = 1, ox = 0, oy = 0; zr.value = 1;
    const base = () => V() / Math.min(W, H); // escala que cobre o quadrado
    const clamp = () => { const s = base() * z, v = V(); ox = Math.min(0, Math.max(v - W * s, ox)); oy = Math.min(0, Math.max(v - H * s, oy)) };
    const paint = () => { clamp(); const s = base() * z; img.style.width = W * s + 'px'; img.style.height = H * s + 'px'; img.style.transform = `translate(${ox}px,${oy}px)` };
    const zoomTo = (nz, cx = V() / 2, cy = V() / 2) => { nz = Math.max(1, Math.min(4, nz)); const k = nz / z; ox = cx - (cx - ox) * k; oy = cy - (cy - oy) * k; z = nz; zr.value = z; paint() };
    requestAnimationFrame(() => { const s = base(); ox = (V() - W * s) / 2; oy = (V() - H * s) / 2; paint() });
    zr.oninput = () => zoomTo(+zr.value);
    const pts = new Map(); let d0 = 0, z0 = 1;
    box.onpointerdown = ev => { box.setPointerCapture?.(ev.pointerId); pts.set(ev.pointerId, [ev.clientX, ev.clientY]); if (pts.size === 2) { const [a, b] = [...pts.values()]; d0 = Math.hypot(a[0] - b[0], a[1] - b[1]); z0 = z } };
    box.onpointermove = ev => { const p = pts.get(ev.pointerId); if (!p) return;
      if (pts.size === 1) { ox += ev.clientX - p[0]; oy += ev.clientY - p[1]; pts.set(ev.pointerId, [ev.clientX, ev.clientY]); paint(); return }
      pts.set(ev.pointerId, [ev.clientX, ev.clientY]); const [a, b] = [...pts.values()], r = box.getBoundingClientRect(); zoomTo(z0 * Math.hypot(a[0] - b[0], a[1] - b[1]) / d0, (a[0] + b[0]) / 2 - r.left, (a[1] + b[1]) / 2 - r.top) };
    box.onpointerup = box.onpointercancel = ev => pts.delete(ev.pointerId);
    box.onwheel = ev => { ev.preventDefault(); const r = box.getBoundingClientRect(); zoomTo(z * (ev.deltaY < 0 ? 1.1 : 1 / 1.1), ev.clientX - r.left, ev.clientY - r.top) };
    const done = () => { $('#cropBox').hidden = true; $('#photoRow').hidden = false; box.onpointerdown = box.onpointermove = box.onwheel = null };
    $('#cropNo').onclick = done;
    $('#cropOk').onclick = () => {
      const s = base() * z, out = document.createElement('canvas'); out.width = out.height = 160;
      out.getContext('2d').drawImage(c0, -ox / s, -oy / s, V() / s, V() / s, 0, 0, 160, 160);
      let q = .8, url = out.toDataURL('image/jpeg', q); while (url.length >= 30000 && q > .3) url = out.toDataURL('image/jpeg', q -= .1);
      foto = url; $('#photoPrev').innerHTML = avatar({ foto, nick: $('#pn').value, cor: pcor }); done();
    };
  };
  $('#psave').onclick = async () => {
    const nick = $('#pn').value.trim(); if (!nick) { $('#pn').focus(); return }
    ls.set(LK('nick'), nick); ls.set(LK('foto'), foto); const j = await ecdhKeys(myPub);
    await send('perfil', { nick, cor: pcor, foto, ecdh: j.pub }, null); closeModal(); render();
    if (!st.players[myPub]?.pos) askWhere('Que loja você está vendo agora?');
  };
}
// escolher loja: busca + mais próximas + tocar no mapa
function pickStore(title, cb, extra = '') {
  const last = st.players[actor]?.pos;
  const nearL = last ? nearestList(last) : [];
  modal(`<h2>${esc(title)}</h2>${extra}<div class="sug" style="margin-top:12px"><input id="pq" placeholder="Digite o nome da loja" autocomplete="off"><ul id="pqs" hidden></ul></div>
  ${nearL.length ? `<label>Perto da sua última posição</label><ul class="list" id="pnear">${nearL.map(p => `<li data-i="${p.i}"><span class="grow">${esc(p.n)}<small>${esc(p.c || fname(p.f))}</small></span></li>`).join('')}</ul>` : ''}
  <div class="row" style="margin-top:14px"><button class="btn sec" id="pmap">Tocar no mapa</button><button class="btn sec" id="pno">Agora não</button></div>`);
  suggest($('#pq'), $('#pqs'), p => { closeModal(); cb(p) });
  $('#pnear')?.addEventListener('click', e => { const li = e.target.closest('[data-i]'); if (li) { closeModal(); cb(place(D.pois[+li.dataset.i])) } });
  $('#pmap').onclick = () => { closeModal(); if (innerWidth <= 760) setSheet(0); hint('Toque no mapa onde você está'); pickCb = cb };
  $('#pno').onclick = closeModal;
  setTimeout(() => $('#pq')?.focus(), 50);
}
function askWhere(title) {
  pickStore(title, p => {
    send('pos', { f: p.f, x: p.x, y: p.y, loja: p.n }); ls.set(LK('lastAsk'), Date.now());
    if (st.fase === 'chegada' && st.ponto) { routeMe = true; A = { ...p, n: 'Você' }; B = st.ponto; calc() } else focus(p);
  });
}
function askLoc(id) { send('pedir', { alvo: id }); toast(`Pedido enviado pra ${esc(st.players[id]?.nick)}.`, 3000) }
function newMeet(p) {
  modal(`<h2>Ponto de encontro</h2><label for="mn">Nome</label><input id="mn" maxlength="40" placeholder="Ex.: Galera pronta" value="${st.fase === 'compras' ? 'Galera pronta' : ''}">
  <label for="mh">Horário</label><input id="mh" type="time"><p class="note">Local: ${esc(p ? p.n : 'escolha a seguir')}</p>
  <div class="row" style="margin-top:12px"><button class="btn" id="mok">${p ? 'Criar' : 'Escolher local'}</button><button class="btn sec" id="mno">Cancelar</button></div>`);
  $('#mno').onclick = closeModal;
  $('#mok').onclick = () => {
    const nome = $('#mn').value.trim() || 'Encontro', hora = $('#mh').value; closeModal();
    const go = q => send('encontro', { id: 'm' + Date.now().toString(36), nome, hora, f: q.f, x: q.x, y: q.y, local: q.n });
    p ? go(p) : pickStore('Onde vai ser?', go);
  };
}
$('#newMeet').onclick = () => newMeet(null);

/* ================= telas ================= */
function banner() {
  let h = '';
  if (actor !== myPub && st.players[actor]) h += `<div class="ban bot">Jogando como ${esc(st.players[actor].nick)} <button class="btn sm sec" id="backMe" style="margin-left:auto">Voltar pra mim</button></div>`;
  if (st.fase === 'compras' && st.timer) { const left = st.timer.start + st.timer.dur - (st.timer.paused || Date.now()); h += `<div class="ban acc">Compras <span class="t">${mmss(left)}</span>${st.timer.paused ? ' · pausado' : left <= 0 ? ' · acabou o tempo!' : ''}</div>` }
  if (warnMsg) h += `<div class="ban warn">${warnMsg}</div>`;
  $('#banner').innerHTML = h; $('#backMe')?.addEventListener('click', () => setActor(myPub));
}
let warnMsg = '', curTarget = null;
async function proximity() {
  warnMsg = ''; curTarget = st.draw && st.revealed ? await myTarget() : null;
  if (st.fase !== 'compras' || !curTarget) return;
  const me = st.players[actor], t = st.players[curTarget]; if (!me?.pos || !t?.pos || Date.now() - t.pos.t > 20 * 60000) return;
  const close = q => q && q.f === t.pos.f && Math.hypot(q.x - t.pos.x, q.y - t.pos.y) < 2200;
  if (close(me.pos)) warnMsg = `Cuidado: ${esc(t.nick)} (seu amigo secreto) está perto de você · ${esc(t.pos.loja || '')}`;
  else if (close(me.indo)) warnMsg = `${esc(t.nick)} (seu amigo secreto) está perto de onde você vai.`;
}
async function render() {
  if (!D || !room) return;
  if (drawOpen) { drawUpdate(); return } // tela cheia do sorteio por cima: o resto atualiza quando fechar
  await proximity(); banner(); renderJogo(); renderGrupo(); renderChat(); if (isAdmin() && ADM) renderAdmin(); draw(); drawUpdate(); pedidosCheck();
  // abre o sorteio pra todo mundo quando o admin sortear (uma vez por sorteio)
  if (loaded && st.fase === 'sorteio' && st.draw && !st.revealed && !drawOpen && autoDraw !== st.draw.seq && st.draw.ids.includes(actor)) { autoDraw = st.draw.seq; openDraw() }
  // revelou e eu ainda não vi a cerimônia: abre o sorteio sozinho
  if (loaded && st.draw && st.revealed && st.pulls[actor] != null && !drawOpen && autoRv !== st.draw.seq + actor && !ls.get(rvKey(), 0)) { autoRv = st.draw.seq + actor; openDraw() }
  const me = st.players[myPub];
  $('#meBtn').innerHTML = avatar(st.players[actor] || me || { nick: '?' });
  // rota que sai de "Você" acompanha a localização marcada
  const mp = st.players[actor]?.pos;
  if (routeMe && B && mp && (!A || A.t !== mp.t)) { A = { ...mp, n: 'Você' }; route = path(A, B); routeBar(); draw() }
  if (isAdmin() && loaded && !st.ponto && !pontoSet) { pontoSet = 1; const k = D.pois.find(p => p.n === 'Cabine de Fotos'); if (k) setTimeout(() => { pontoSet = 0; !st.ponto && send('ponto', { f: k.f, x: k.x, y: k.y, n: 'Cabine de Fotos' }, null) }, 3000) }
  if ($('#modal').hidden) theme(st.players[actor]?.cor || me?.cor || '#e0157a');
  $('#status').textContent = !loaded ? 'Conectando à sala…' : !me?.nick ? 'Entre com seu nome pra participar.' : `${liveIds().length} na sala · fase: ${st.fase}`;
  if (loaded && !me?.nick && $('#modal').hidden && !profAsked) { profAsked = 1; profileModal() }
}
let profAsked = 0, pontoSet = 0, autoDraw = null, autoRv = null, chatSeen = +localStorage.getItem('dp:chatSeen') || 0, chatN = -1;
function renderChat() {
  const box = $('#clist'), msgs = (st.chat || []).slice(-200), onTab = !$('#chatWin').hidden;
  if (msgs.length !== chatN) {
    const atEnd = box.scrollHeight - box.scrollTop - box.clientHeight < 60; chatN = msgs.length;
    // estilo WhatsApp: separador de dia, balões com rabinho, nome colorido só no 1º de uma sequência, hora dentro do balão
    let prev = null, day = '';
    box.innerHTML = msgs.length ? msgs.map(c => {
      const p = st.players[c.who] || {}, mine = c.who === actor, dt = new Date(c.ts), dk = dt.toDateString(), first = !prev || prev.who !== c.who || c.ts - prev.ts > 5 * 60000 || dk !== day;
      let h = ''; if (dk !== day) { day = dk; h += `<li class="day"><span>${dk === new Date().toDateString() ? 'Hoje' : dt.toLocaleDateString('pt-BR', { day: '2-digit', month: 'short' })}</span></li>` }
      prev = c;
      return h + `<li class="${mine ? 'me' : 'them'}${first ? ' first' : ''}${!mine && mentionsMe(c.m) ? ' men' : ''}">${!mine ? (first ? avatar(p) : '<span class="avs"></span>') : ''}<div class="bub">${!mine && first ? `<b class="who" style="color:${colorOf(p)}">${esc(p.nick || '?')}</b>` : ''}<span class="tx">${esc(c.m).replace(/(^|\s)(@[\wÀ-ú]+)/g, '$1<b class="at">$2</b>')}</span><span class="tm">${dt.toLocaleTimeString('pt-BR', { hour: '2-digit', minute: '2-digit' })}${mine ? ' <i class="ck">✓✓</i>' : ''}</span></div></li>` }).join('') : '<li class="day"><span>Nenhuma mensagem ainda · use @nome ou @all pra chamar alguém</span></li>';
    if (atEnd || onTab) box.scrollTop = box.scrollHeight;
  }
  const last = msgs.length ? msgs[msgs.length - 1].ts : 0;
  if (onTab && last > chatSeen) { chatSeen = last; localStorage.setItem('dp:chatSeen', last) }
  const news = msgs.filter(c => c.ts > chatSeen && c.who !== actor), pinged = news.some(c => mentionsMe(c.m));
  const b = $('#chatBtn'); b.innerHTML = '💬' + (news.length ? `<b class="badge">${news.length > 99 ? '99+' : news.length}</b>` : ''); b.classList.toggle('ping', pinged);
  if (pinged && !onTab && news.at(-1).ts > lastPing) { lastPing = news.at(-1).ts; navigator.vibrate?.([60, 40, 60]); toast(`${st.players[news.at(-1).who]?.nick || 'Alguém'} te chamou no chat`) }
}
let lastPing = Date.now();
const normNick = s => String(s || '').normalize('NFD').replace(/[̀-ͯ]/g, '').toLowerCase().replace(/\s+/g, '');
function mentionsMe(m) { const me = normNick(st.players[actor]?.nick); return /(^|\s)@(all|todos|galera)\b/i.test(m) || (!!me && (m.match(/@[\wÀ-ú]+/g) || []).some(t => normNick(t.slice(1)) === me)) }
$('#meBtn').onclick = () => { if (room) profileModal() };
// chat em janela própria, tela cheia
function chatOpen(on) { $('#chatWin').hidden = !on; if (on) { chatN = -1; renderChat(); const b = $('#clist'); b.scrollTop = b.scrollHeight } else renderChat() }
$('#chatBtn').onclick = () => chatOpen(true);
$('#chatClose').onclick = () => chatOpen(false);
$('#cform').onsubmit = e => { e.preventDefault(); const i = $('#cin'), m = i.value.trim(); if (!m || !room) return; i.value = ''; send('chat', { m }) };
function renderJogo() {
  const me = st.players[actor] || {}, ids = liveIds(), el = $('#t-jogo'); let h = '';
  const ponto = st.ponto;
  if (st.fase === 'chegada') {
    const ch = ids.filter(id => st.players[id].chegou).length;
    h += `<h2>Chegada</h2><p class="note" style="margin-top:4px">Ponto de encontro: <b>${esc(ponto?.n || 'a definir pelo admin')}</b></p>
    <div class="prog"><i style="width:${ids.length ? ch / ids.length * 100 : 0}%"></i></div><p style="margin:0">${ch} de ${ids.length} chegaram</p>
    <div class="row" style="margin-top:12px"><button class="btn sec" id="jWhere">Que loja estou vendo?</button>${ponto ? '<button class="btn sec" id="jRoute">Rota até o ponto</button>' : ''}
    <button class="btn ok" id="jArr"${me.chegou ? ' disabled' : ''}>${me.chegou ? 'Você chegou ✓' : 'Cheguei!'}</button></div>
    <ul class="list">${ids.map(id => { const p = st.players[id]; return `<li data-p="${esc(id)}">${avatar(p)}<span class="grow">${esc(p.nick)}<small>${p.chegou ? 'chegou ✓' : p.pos ? 'a caminho · ' + esc(p.pos.loja) + ' · ' + ago(p.pos.t) : 'sem localização'}</small></span></li>` }).join('')}</ul>`;
  } else if (st.fase === 'sorteio') {
    h += `<h2>Sorteio</h2>`;
    if (!st.draw) h += `<p class="note">Esperando o admin sortear…</p>`;
    else {
      const n = Object.keys(st.pulls).length;
      h += `<p class="note">${n} de ${st.draw.ids.length} já puxaram um card.${st.revealed ? ' Cards revelados!' : ''}</p><div class="row" style="margin-top:10px"><button class="btn" id="jDraw">Abrir sorteio</button></div>`;
      if (st.revealed) h += `<div id="jTarget"></div>`;
    }
  } else if (st.fase === 'compras') {
    h += `<h2>Hora das compras</h2>${st.timer ? '' : '<p class="note">O cronômetro ainda não começou.</p>'}<div id="jTarget"></div>
    <div class="row" style="margin-top:12px"><button class="btn ${me.status === 'pronto' ? 'ok' : 'sec'}" id="jReady">${me.status === 'pronto' ? 'Presente comprado ✓' : 'Já comprei o presente'}</button>
    <button class="btn sec" id="jWhere">Que loja estou vendo?</button></div>
    ${me.indo ? `<div class="box">Indo para <b>${esc(me.indo.n)}</b> <button class="btn sec sm" id="jStop">Parar</button></div>` : '<p class="note">Toque numa loja e escolha "Vou pra cá" pra galera ver seu caminho.</p>'}
    <h3>Quem já está pronto</h3><ul class="list">${ids.filter(id => st.players[id].status === 'pronto').map(id => { const p = st.players[id]; return `<li data-p="${esc(id)}">${avatar(p)}<span class="grow">${esc(p.nick)}<small>${esc(p.pos?.loja || '')} ${p.pos ? ago(p.pos.t) : ''}</small></span></li>` }).join('') || '<li><small>Ninguém ainda.</small></li>'}</ul>`;
  } else {
    h += `<h2>Reencontro</h2><p class="note">Todo mundo volta pro ponto: <b>${esc(ponto?.n || '—')}</b></p><div class="row" style="margin-top:10px">${ponto ? '<button class="btn" id="jRoute">Rota até o ponto</button>' : ''}</div><div id="jTarget"></div>`;
  }
  el.innerHTML = h;
  $('#jWhere')?.addEventListener('click', () => askWhere('Que loja você está vendo?'));
  $('#jRoute')?.addEventListener('click', () => ponto && routeTo(ponto));
  $('#jArr')?.addEventListener('click', () => send('chegou', {}));
  $('#jDraw')?.addEventListener('click', openDraw);
  $('#jReady')?.addEventListener('click', () => send('status', { s: me.status === 'pronto' ? 'comprando' : 'pronto' }));
  $('#jStop')?.addEventListener('click', () => send('indo', null));
  el.querySelectorAll('[data-p]').forEach(li => li.onclick = () => { const p = st.players[li.dataset.p]; if (p.pos) focus(p.pos); playerCard(li.dataset.p) });
  if (curTarget && $('#jTarget')) { const t = st.players[curTarget]; $('#jTarget').innerHTML = `<div class="box row">${avatar(t)}<span class="grow">Seu amigo secreto<br><b style="font-size:18px">${esc(t?.nick)}</b><small style="display:block;color:var(--mute)">${t?.pos ? esc(t.pos.loja) + ' · ' + ago(t.pos.t) : 'sem localização'}</small></span></div>` }
}
function renderGrupo() {
  const ids = liveIds().sort((a, b) => (st.players[b].pos?.t || 0) - (st.players[a].pos?.t || 0));
  $('#glist').innerHTML = `<div class="row"><h2 class="grow">Galera</h2><button class="btn sm sec" id="gWhere">Marcar onde estou</button></div>
  <ul class="list">${ids.map(id => {
    const p = st.players[id], old = p.pos && Date.now() - p.pos.t > 15 * 60000;
    return `<li data-p="${esc(id)}">${avatar(p)}<span class="grow"><span class="on-dot${isOnline(id) ? ' y' : ''}"></span>${esc(p.nick)}${id === actor ? ' (você)' : ''}${p.bot ? ' · bot' : ''}${p.status === 'pronto' ? ' · pronto ✓' : ''}
    <small>${p.pos ? '📍 ' + esc(p.pos.loja || fname(p.pos.f)) + ' · <b' + (old ? ' style="color:var(--warn)"' : '') + '>atualizado ' + ago(p.pos.t) + '</b>' : 'sem localização'}${p.indo ? '<br>→ indo para ' + esc(p.indo.n) : ''}</small></span>
    ${id !== actor ? `<button class="btn sm sec" data-ask="${esc(id)}">Pedir local</button>` : ''}</li>`
  }).join('')}</ul>`;
  $('#gWhere').onclick = () => askWhere('Que loja você está vendo?');
  $('#glist').querySelectorAll('[data-ask]').forEach(b => b.onclick = e => { e.stopPropagation(); askLoc(b.dataset.ask) });
  $('#glist').querySelectorAll('li[data-p]').forEach(li => li.onclick = () => { const p = st.players[li.dataset.p]; if (p.pos) focus(p.pos); playerCard(li.dataset.p) });
  const ms = Object.entries(st.meets); if (st.ponto) ms.unshift(['__ponto', { ...st.ponto, nome: st.ponto.n, local: 'Ponto principal da galera', por: room.admin }]);
  $('#elist').innerHTML = ms.length ? ms.map(([id, m]) => `<li data-m="${esc(id)}"><span class="num" style="background:var(--ok)">⌖</span><span class="grow">${esc(m.hora ? m.hora + ' · ' : '')}${esc(m.nome)}<small>${esc(m.local)}${id === '__ponto' ? '' : ' · por ' + esc(st.players[m.por]?.nick || '?')}</small></span><button class="btn sm sec" data-go="${esc(id)}">Rota</button>${id !== '__ponto' && (m.por === actor || isAdmin()) ? `<button class="x" data-del="${esc(id)}" aria-label="Apagar">×</button>` : ''}</li>`).join('') : '<li><small>Nenhum ainda.</small></li>';
}
$('#elist').onclick = e => { const li = e.target.closest('[data-m]'); if (!li) return; const m = li.dataset.m === '__ponto' ? { ...st.ponto, nome: st.ponto?.n } : st.meets[li.dataset.m]; if (!m) return; if (e.target.closest('[data-del]')) send('encontro_del', { id: li.dataset.m }); else { routeTo({ ...m, n: m.nome }); if (innerWidth <= 760) setSheet(0) } };
// pedidos de localização feitos a mim (ou ao bot que estou controlando)
const seenAsk = new Set();
function pedidosCheck() {
  for (const p of st.pedidos) {
    const k = p.de + p.ts; if (p.alvo !== actor || seenAsk.has(k)) continue; seenAsk.add(k);
    const mine = st.players[actor]?.pos; if (mine && mine.t > p.ts) continue; if (Date.now() - p.ts > 30 * 60000) continue;
    const t = toast(`${esc(st.players[p.de]?.nick || 'Alguém')} pediu sua localização <button class="btn sm">Marcar</button>`, 15000);
    t.querySelector('button').onclick = () => { t.remove(); askWhere('Que loja você está vendo?') };
  }
}
// lembrete a cada 15 min (opcional)
$('#remind').checked = ls.get('dp:remind', true); $('#remind').onchange = e => ls.set('dp:remind', e.target.checked);
setInterval(() => {
  if (!room || !$('#remind').checked || st.fase !== 'compras' || !$('#modal').hidden) return;
  const me = st.players[actor], last = Math.max(me?.pos?.t || 0, ls.get(LK('lastAsk'), 0));
  if (Date.now() - last > 15 * 60000) { ls.set(LK('lastAsk'), Date.now()); askWhere('Atualização rápida: que loja você está vendo?') }
}, 30000);
setInterval(() => { if (room) { banner(); renderGrupo() } }, 1000 * 15);
setInterval(() => { if (st.timer && st.fase === 'compras') banner() }, 1000);


/* ================= som do sorteio (tudo sintetizado, sem arquivos) ================= */
const SFX = (() => {
  let ac = null, master = null, bus = null, drone = null, nbuf = null, muted = localStorage.getItem('dp:mute') === '1';
  const init = () => {
    if (!ac) {
      const C = window.AudioContext || window.webkitAudioContext; if (!C) return null;
      ac = new C(); const comp = ac.createDynamicsCompressor(); comp.threshold.value = -14; comp.ratio.value = 6; comp.connect(ac.destination);
      master = ac.createGain(); master.gain.value = muted ? 0 : .8; master.connect(comp); bus = master;
      nbuf = ac.createBuffer(1, ac.sampleRate * 2, ac.sampleRate); const d = nbuf.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    }
    if (ac.state === 'suspended') ac.resume(); return ac;
  };
  const ok = () => !muted && init() && ac.state !== 'closed';
  const T = (t = 0) => ac.currentTime + t;
  // nota com envelope; f2 = glissando até f2
  function tone(f, { t = 0, a = .005, d = .25, v = .25, type = 'sine', f2 = 0, to = bus } = {}) {
    if (!ok()) return; const o = ac.createOscillator(), g = ac.createGain(), s0 = T(t);
    o.type = type; o.frequency.setValueAtTime(f, s0); if (f2) o.frequency.exponentialRampToValueAtTime(f2, s0 + a + d);
    g.gain.setValueAtTime(.0001, s0); g.gain.exponentialRampToValueAtTime(v, s0 + a); g.gain.exponentialRampToValueAtTime(.0001, s0 + a + d);
    o.connect(g).connect(to); o.start(s0); o.stop(s0 + a + d + .05);
  }
  // ruído filtrado (whoosh, estalo, explosão)
  function noise({ t = 0, a = .01, d = .3, v = .3, type = 'bandpass', f = 1200, f2 = 0, q = 1, to = bus } = {}) {
    if (!ok()) return; const n = ac.createBufferSource(), fl = ac.createBiquadFilter(), g = ac.createGain(), s0 = T(t);
    n.buffer = nbuf; n.loop = true; fl.type = type; fl.Q.value = q; fl.frequency.setValueAtTime(f, s0); if (f2) fl.frequency.exponentialRampToValueAtTime(f2, s0 + a + d);
    g.gain.setValueAtTime(.0001, s0); g.gain.exponentialRampToValueAtTime(v, s0 + a); g.gain.exponentialRampToValueAtTime(.0001, s0 + a + d);
    n.connect(fl).connect(g).connect(to); n.start(s0, Math.random()); n.stop(s0 + a + d + .05);
  }
  return {
    unlock: init,
    get muted() { return muted },
    setMuted(m) { muted = m; localStorage.setItem('dp:mute', m ? '1' : '0'); if (ac) master.gain.setTargetAtTime(m ? 0 : .8, ac.currentTime, .03); if (m) this.drone(0) },
    // cada cerimônia toca num "bus" próprio, que dá pra cortar no meio (pular/fechar)
    scene() { if (!ok()) return; const g = ac.createGain(); g.connect(master); bus = g; return g },
    cut() { if (!ac || bus === master) return; const g = bus; g.gain.setTargetAtTime(0, ac.currentTime, .05); setTimeout(() => g.disconnect(), 400); bus = master },
    tick(p = 1) { tone(1400 * p, { d: .035, v: .09, type: 'triangle' }); noise({ d: .02, v: .05, f: 4000 * p, q: 4 }) },
    pull() { noise({ d: .22, v: .22, f: 500, f2: 3500, q: 1.5 }); tone(520, { t: .12, d: .12, v: .18, type: 'triangle', f2: 900 }) },
    drop() { noise({ d: .22, v: .18, f: 3000, f2: 500, q: 1.5 }); tone(700, { t: .1, d: .12, v: .14, type: 'triangle', f2: 380 }) },
    swap() { tone(988, { d: .25, v: .16 }); tone(1319, { t: .09, d: .35, v: .16 }) },
    // zumbido que sobe conforme a galera segura "Revelar"
    drone(fr) {
      if (!fr || !ok()) { if (drone) { const dr = drone; drone = null; dr.g.gain.setTargetAtTime(0, ac.currentTime, .15); setTimeout(() => dr.o.forEach(o => o.stop()), 800) } return }
      if (!drone) { const g = ac.createGain(), fl = ac.createBiquadFilter(); g.gain.value = 0; fl.type = 'lowpass'; fl.Q.value = 6; fl.connect(g).connect(master);
        const o = [0, 7, -5].map(dt => { const x = ac.createOscillator(); x.type = 'sawtooth'; x.detune.value = dt; x.connect(fl); x.start(); return x }); drone = { g, fl, o } }
      const t = ac.currentTime; drone.g.gain.setTargetAtTime(.025 + fr * .07, t, .2); drone.fl.frequency.setTargetAtTime(250 + fr * fr * 2600, t, .2);
      drone.o.forEach((x, i) => x.frequency.setTargetAtTime((55 + fr * 55) * [1, 1.5, 2][i], t, .3));
    },
    // cerimônia
    flyIn() { noise({ d: .5, v: .3, f: 300, f2: 4000, q: 1.2 }) },
    riser(dur) { if (!ok()) return; const o = ac.createOscillator(), o2 = ac.createOscillator(), fl = ac.createBiquadFilter(), g = ac.createGain(), s0 = T();
      o.type = o2.type = 'sawtooth'; o2.detune.value = 12; fl.type = 'lowpass'; fl.Q.value = 8;
      o.frequency.setValueAtTime(90, s0); o.frequency.exponentialRampToValueAtTime(720, s0 + dur); o2.frequency.setValueAtTime(90, s0); o2.frequency.exponentialRampToValueAtTime(722, s0 + dur);
      fl.frequency.setValueAtTime(300, s0); fl.frequency.exponentialRampToValueAtTime(7000, s0 + dur);
      g.gain.setValueAtTime(.0001, s0); g.gain.exponentialRampToValueAtTime(.12, s0 + dur * .9); g.gain.linearRampToValueAtTime(0, s0 + dur + .05);
      o.connect(fl); o2.connect(fl); fl.connect(g).connect(bus); o.start(s0); o2.start(s0); o.stop(s0 + dur + .1); o2.stop(s0 + dur + .1);
      noise({ a: dur * .95, d: .05, v: .12, type: 'highpass', f: 800, f2: 9000 });
    },
    spinTicks(from, to) { // cliques acelerando, como uma roleta
      let t = from, k = 0; while (t < to) { const p = 1 + (t - from) / (to - from) * .8; tone(1500 * p, { t, d: .03, v: .07, type: 'triangle' }); noise({ t, d: .018, v: .04, f: 5000, q: 3 }); t += .3 * Math.pow(.88, k++) + .035 }
    },
    sparkle() { for (let i = 0; i < 2; i++) tone(2200 + Math.random() * 2600, { t: Math.random() * .1, d: .12, v: .035 }) },
    evo(k, alt) { // notas alternadas subindo, clima de evolução
      const f = 330 * Math.pow(2, k / 14) * (alt ? 1.5 : 1); tone(f, { d: .14, v: .1, type: 'square' }); tone(f * 2, { d: .1, v: .04 });
    },
    boom() { tone(140, { a: .005, d: 1.1, v: .7, f2: 38 }); noise({ a: .005, d: 1.4, v: .5, type: 'lowpass', f: 2500, f2: 120 }); noise({ a: .005, d: 1.8, v: .14, type: 'highpass', f: 6000, q: .5 }) },
    fanfare() {
      [523.25, 659.25, 783.99, 1046.5].forEach((f, i) => { tone(f, { t: .12 + i * .1, d: .35, v: .16, type: 'triangle' }); tone(f, { t: .12 + i * .1, d: .25, v: .05, type: 'square' }) });
      [523.25, 659.25, 783.99, 1046.5, 1318.5].forEach(f => { tone(f, { t: .55, a: .03, d: 1.9, v: .09, type: 'triangle' }); tone(f * 1.003, { t: .55, a: .03, d: 1.9, v: .05 }) });
      for (let i = 0; i < 14; i++) tone(2600 + Math.random() * 3000, { t: .6 + Math.random() * 1.6, d: .18, v: .04 });
    },
    pops(n = 10, span = 1.2) { for (let i = 0; i < n; i++) noise({ t: Math.random() * span, a: .002, d: .05, v: .18, f: 1500 + Math.random() * 2500, q: 2 }) }
  };
})();
// desbloqueia o áudio no primeiro toque na tela do sorteio (exigência dos celulares)
$('#draw').addEventListener('pointerdown', () => SFX.unlock(), true);
const muteBtn = $('#drawMute'), muteIcon = () => { muteBtn.textContent = SFX.muted ? '🔇' : '🔊'; muteBtn.setAttribute('aria-label', SFX.muted ? 'Ligar som' : 'Desligar som') };
muteIcon(); muteBtn.onclick = e => { e.stopPropagation(); SFX.setMuted(!SFX.muted); muteIcon(); if (!SFX.muted) SFX.swap() };

/* ================= sorteio: cards girando ================= */
let drawOpen = false, holding = false, holdTimer = 0;
function openDraw() { drawOpen = true; $('#draw').hidden = false; drawUpdate(true); clearInterval(spinTimer); spinTimer = setInterval(spinCtl, 60) }
$('#drawClose').onclick = () => { drawOpen = false; $('#draw').hidden = true; setHold(false); rvStop(); SFX.drone(0); clearInterval(spinTimer); spinAn.forEach(a => a.cancel()); spinAn = []; render() };
// a roda gira sozinha (animação na GPU, sem JS a cada quadro) e acelera conforme a galera segura "Revelar";
// os números giram ao contrário no mesmo ritmo, então ficam sempre de pé
const SPIN_MS = 18000, TAU = 2 * Math.PI;
let spinAn = [], spinV = 1, spinTimer = 0, spinSlot = -1, spinK = 0, holdFrac = 0;
function spinStart() {
  spinAn.forEach(a => a.cancel()); const ring = $('#ring'), t0 = document.timeline.currentTime;
  const mk = (el, a) => { const an = el.animate([{ transform: `rotate(${a}rad)` }, { transform: `rotate(${a + TAU}rad)` }], { duration: SPIN_MS, iterations: Infinity }); an.startTime = t0; an.playbackRate = spinV; return an };
  spinAn = [mk(ring, 0), ...[...ring.querySelectorAll('.cardx span')].map(sp => { const an = sp.animate([{ transform: `rotate(${-sp.dataset.a}rad)` }, { transform: `rotate(${-sp.dataset.a - TAU}rad)` }], { duration: SPIN_MS, iterations: Infinity }); an.startTime = t0; an.playbackRate = spinV; return an })];
}
function spinCtl() {
  if (!drawOpen || !spinAn.length) return;
  const want = st.revealed ? .25 : 1 + holdFrac * holdFrac * 9, nv = spinV + (want - spinV) * .12;
  if (Math.abs(nv - spinV) / spinV > .03 || (Math.abs(nv - want) < .02 && spinV !== want)) { spinV = Math.abs(nv - want) < .02 ? want : nv; spinAn.forEach(a => a.playbackRate = spinV) }
  // clique de roleta a cada card que passa, só quando alguém está segurando
  const n = st.draw?.ids.length || 1, slot = Math.floor((spinAn[0].currentTime % SPIN_MS) / SPIN_MS * n);
  if (holdFrac > 0 && slot !== spinSlot) SFX.tick(1 + holdFrac * .5); spinSlot = slot;
  if (++spinK % 4 === 0) SFX.drone(holdFrac);
}
// só escreve no DOM quando muda (a tela do sorteio atualiza várias vezes por segundo)
const setHTML = (el, h) => { if (el._h !== h) { el._h = h; el.innerHTML = h } };
async function drawUpdate(force) {
  if (!drawOpen || !st.draw) return; const d = st.draw, n = d.ids.length, ring = $('#ring');
  if (force || ring.childElementCount !== n || ring.dataset.seq != d.seq) {
    ring.dataset.seq = d.seq; ring.innerHTML = '';
    for (let i = 0; i < n; i++) { const c = document.createElement('button'); c.className = 'cardx'; c.dataset.c = i; c.setAttribute('aria-label', 'Puxar card ' + (i + 1)); c.innerHTML = `<span data-a="${i / n * TAU}">${i + 1}</span>`; ring.appendChild(c) }
    spinStart();
  }
  const R0 = ring.clientWidth * .38, owner = Object.fromEntries(Object.entries(st.pulls).map(([k, v]) => [v, k]));
  [...ring.children].forEach((c, i) => {
    const a = i / n * 2 * Math.PI, who = owner[i];
    if (who) { c.classList.add('gone'); c.style.transform = `rotate(${a}rad) translateY(${-R0 * 2.6}px) rotate(${-a}rad) scale(.6)` }
    else { c.classList.remove('gone'); c.style.transform = `rotate(${a}rad) translateY(${-R0}px)` }
  });
  const mine = st.pulls[actor] != null, mineEl = $('#mine');
  mineEl.hidden = !mine; setHTML(mineEl.querySelector('.f'), String(mine ? st.pulls[actor] + 1 : '?'));
  const all = d.ids.every(id => st.pulls[id] != null);
  const humans = d.ids.filter(id => !st.players[id]?.bot), anyHold = humans.some(id => holdOn(id));
  const holdingN = d.ids.filter(id => st.players[id]?.bot ? anyHold || holdOn(id) : holdOn(id)).length; holdFrac = all && !st.revealed ? holdingN / n : 0; if ($('#draw')._hf !== holdFrac) { $('#draw')._hf = holdFrac; $('#draw').style.setProperty('--hf', holdFrac.toFixed(2)) }
  setHTML($('#hold'), st.revealed ? 'Revelado!' : `Revelar<small>${all ? `${holdingN}/${n} segurando` : 'todos puxem primeiro'}</small>`);
  setHTML($('#drawMsg'), st.revealed ? 'Esse é o seu amigo secreto!' : !mine ? 'Arraste um card pra baixo (ou toque) pra pegar' : all ? 'Todo mundo segura "Revelar" junto!' : `Esperando: ${d.ids.filter(id => st.pulls[id] == null).map(id => esc(st.players[id]?.nick || '?')).join(', ')}`);
  // quem está com card: toque pra propor troca
  const hs = d.ids.filter(id => st.pulls[id] != null), pedem = Object.entries(st.trocas || {}).filter(([, b]) => b === actor).map(([a]) => a);
  setHTML($('#holders'), st.revealed ? '' : hs.map(id => { const p = st.players[id] || {}, me = id === actor, eu = st.trocas?.[actor] === id, ele = pedem.includes(id);
    return `<button class="hd${eu ? ' eu' : ''}${ele ? ' ele' : ''}" data-h="${esc(id)}"${me || !mine ? ' disabled' : ''}>${avatar(p)}<small>${esc(me ? 'você' : p.nick || '?')}<span class="n">${st.pulls[id] + 1}</span>${ele ? '<br>quer trocar!' : eu ? '<br>pedido…' : ''}</small></button>` }).join(''));
  $('#holders').hidden = st.revealed || !hs.length;
  if (!st.revealed && all && holdingN === n && isAdmin()) doReveal();
  const sw = (st.swaps || []).at(-1); if (sw && sw.ts > lastSwap) { lastSwap = sw.ts; if (Date.now() - sw.ts < 10000) { toast(`${st.players[sw.a]?.nick} e ${st.players[sw.b]?.nick} trocaram de card!`); SFX.swap() } }
  if (st.revealed && mine) {
    const t = st.players[await myTarget()];
    setHTML($('#mineB'), t ? `${avatar(t)}<b>${esc(t.nick)}</b><small>seu amigo secreto</small>` : '<b>?</b><small>não consegui abrir seu card neste celular</small>');
    // primeira vez neste aparelho: cerimônia completa; depois, só o card virado
    if (t && !ls.get(rvKey(), 0)) { if (!rvBusy) ceremony(t, st.pulls[actor] + 1) }
    else if (!rvBusy && !mineEl.classList.contains('flip')) setTimeout(() => mineEl.classList.add('flip'), 60);
  } else mineEl.classList.remove('flip');
}
const holdOn = id => { const h = holds[id]; return h && h.on && h.seq === st.draw?.seq && Date.now() - h.at < 4000 };
let lastSwap = Date.now();
const canPlay = () => st.draw && !st.revealed && (st.draw.ids.includes(actor) || (toast('Você não está neste sorteio.'), false));
// faz um "fantasma" de um elemento voar de um lugar até outro
function fly(el, from, to, ms = 650) {
  const g = el.cloneNode(true); g.removeAttribute('id'); g.classList.remove('gone', 'flip');
  Object.assign(g.style, { position: 'fixed', left: from.left + 'px', top: from.top + 'px', width: from.width + 'px', height: from.height + 'px', margin: 0, transform: 'none', zIndex: 40, pointerEvents: 'none', transition: `transform ${ms}ms cubic-bezier(.3,.7,.3,1)`, transformOrigin: '0 0' });
  document.body.appendChild(g);
  requestAnimationFrame(() => requestAnimationFrame(() => { g.style.transform = `translate(${to.left - from.left}px,${to.top - from.top}px) scale(${to.width / from.width},${to.height / from.height})` }));
  setTimeout(() => g.remove(), ms + 50);
}
const pegar = (i, animate = true) => {
  if (!canPlay()) return;
  const c = $(`#ring .cardx[data-c="${i}"]`), mineEl = $('#mine');
  if (animate && c && st.pulls[actor] != null && !mineEl.hidden) { // troca visível: o seu vai pro círculo, o novo desce
    const a = c.getBoundingClientRect(), b = mineEl.getBoundingClientRect();
    fly(mineEl.querySelector('.f'), b, a); fly(c, a, b);
    mineEl.style.visibility = c.style.visibility = 'hidden';
    setTimeout(() => { mineEl.style.visibility = c.style.visibility = '' }, 700);
  }
  SFX.pull(); send('puxar', { seq: st.draw.seq, card: i });
};
const soltar = () => canPlay() && st.pulls[actor] != null && (SFX.drop(), send('soltar', { seq: st.draw.seq }));
$('#holders').onclick = e => { const b = e.target.closest('[data-h]'); if (!b || b.disabled || !canPlay()) return; const id = b.dataset.h; send('trocar', { seq: st.draw.seq, com: st.trocas?.[actor] === id ? null : id }) };
// arrastar: card do círculo → embaixo = pegar (troca o seu se já tiver); seu card → círculo = devolver
function dragCard(src, x0, y0, onDrop) {
  const r = src.getBoundingClientRect(), g = src.cloneNode(true); g.className = (src.className + ' ghost').replace('gone', ''); g.removeAttribute('id');
  Object.assign(g.style, { position: 'fixed', left: r.left + 'px', top: r.top + 'px', width: r.width + 'px', height: r.height + 'px', margin: 0, transform: 'none', zIndex: 40, pointerEvents: 'none', transition: 'none' });
  document.body.appendChild(g); src.style.visibility = 'hidden'; let moved = 0;
  const mv = e => { const dx = e.clientX - x0, dy = e.clientY - y0; if (Math.hypot(dx, dy) > 8) moved = 1; g.style.transform = `translate(${dx}px,${dy}px) rotate(${dx / 12}deg) scale(1.08)` };
  const up = e => { removeEventListener('pointermove', mv); removeEventListener('pointerup', up); removeEventListener('pointercancel', up); g.remove(); src.style.visibility = ''; onDrop(moved, e.clientX, e.clientY) };
  addEventListener('pointermove', mv); addEventListener('pointerup', up); addEventListener('pointercancel', up);
}
const wheelHit = (x, y) => { const w = $('#wheel').getBoundingClientRect(); return Math.hypot(x - (w.left + w.width / 2), y - (w.top + w.height / 2)) < w.width / 2 };
$('#ring').addEventListener('pointerdown', e => {
  const c = e.target.closest('.cardx'); if (!c || c.classList.contains('gone') || !st.draw || st.revealed) return; e.preventDefault();
  dragCard(c, e.clientX, e.clientY, (moved, x, y) => { if (!moved || !wheelHit(x, y)) pegar(+c.dataset.c, !moved) });
});
$('#mine').addEventListener('pointerdown', async e => {
  if (st.revealed && st.pulls[actor] != null && !rvBusy) { const t = st.players[await myTarget()]; if (t) ceremony(t, st.pulls[actor] + 1); return } // toque no card revelado: ver de novo
  if (!st.draw || st.revealed || st.pulls[actor] == null) return; e.preventDefault();
  dragCard($('#mine'), e.clientX, e.clientY, (moved, x, y) => { if (!moved || wheelHit(x, y)) soltar() });
});
function setHold(on) {
  if (holding === on) return; holding = on; $('#hold').classList.toggle('down', on); clearInterval(holdTimer);
  const ping = () => sendEph('hold', { on: holding, seq: st.draw?.seq }); ping(); if (on) holdTimer = setInterval(() => { ping(); drawUpdate() }, 1200);
}
$('#hold').addEventListener('pointerdown', e => { e.preventDefault(); if (st.draw && st.pulls[actor] != null) setHold(true) });
for (const ev of ['pointerup', 'pointerleave', 'pointercancel']) $('#hold').addEventListener(ev, () => setHold(false));
setInterval(() => drawOpen && drawUpdate(), 1500);


/* ================= revelação: giro, brilho, evolução e confete ================= */
const sleep = ms => new Promise(r => setTimeout(r, ms));
const rvKey = () => LK('rv:' + st.draw?.seq + ':' + actor);
// camada de partículas: faíscas que convergem pro centro + confete com gravidade
function fxLayer(cv) {
  const ctx = cv.getContext('2d'), dpr = Math.min(1.25, devicePixelRatio || 1); let P = [], raf = 0;
  const W = cv.width = cv.clientWidth * dpr, H = cv.height = cv.clientHeight * dpr, R = Math.random;
  const loop = () => {
    ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.clearRect(0, 0, W, H); P = P.filter(p => --p.life > 0);
    ctx.globalCompositeOperation = 'lighter';
    for (const p of P) if (p.k === 's') { p.x += (p.tx - p.x) * p.e; p.y += (p.ty - p.y) * p.e; ctx.globalAlpha = Math.min(1, p.life / 15); ctx.fillStyle = p.c; ctx.fillRect(p.x - p.r, p.y - p.r, p.r * 2, p.r * 2) }
    ctx.globalCompositeOperation = 'source-over';
    for (const p of P) if (p.k !== 's') {
      p.vy += .22 * dpr; p.vx *= .986; p.vy *= .986; p.x += p.vx + Math.sin(p.life / 9) * p.sw; p.y += p.vy; p.rot += p.vr;
      if (p.y > H + 40) { p.life = 0; continue }
      const c = Math.cos(p.rot), sn = Math.sin(p.rot), k = Math.cos(p.rot * 2);
      ctx.globalAlpha = Math.min(1, p.life / 40); ctx.fillStyle = p.c; ctx.setTransform(c, sn, -sn * k, c * k, p.x, p.y); ctx.fillRect(-p.w / 2, -p.h / 2, p.w, p.h);
    }
    ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.globalAlpha = 1; raf = P.length ? requestAnimationFrame(loop) : 0;
  };
  const go = () => { if (!raf) raf = requestAnimationFrame(loop) };
  const bit = (x, y, vx, vy, c) => ({ k: 'c', x, y, vx, vy, c, w: (6 + R() * 7) * dpr, h: (9 + R() * 9) * dpr, rot: R() * 6, vr: (R() - .5) * .35, sw: R() * 1.2 * dpr, life: 170 + R() * 110 });
  return {
    burst(x, y, n, cs, pow = 1) { for (let i = 0; i < n; i++) { const a = R() * 7, v = (3 + R() * 13) * pow * dpr; P.push(bit(x * dpr, y * dpr, Math.cos(a) * v, Math.sin(a) * v - 5 * dpr, cs[i % cs.length])) } go() },
    cannon(x, y, dir, n, cs) { for (let i = 0; i < n; i++) { const a = -Math.PI / 2 + dir * (.25 + R() * .45), v = (14 + R() * 10) * dpr; P.push(bit(x * dpr, y * dpr, Math.cos(a) * v, Math.sin(a) * v, cs[i % cs.length])) } go() },
    rain(n, cs) { for (let i = 0; i < n; i++) P.push({ ...bit(R() * W, -R() * H * .6, (R() - .5) * 2 * dpr, (1 + R() * 3) * dpr, cs[i % cs.length]), life: 300 + R() * 160 }); go() },
    spark(x, y, n, cs) { for (let i = 0; i < n; i++) { const a = R() * 7, d = Math.max(W, H) * (.35 + R() * .3); P.push({ k: 's', x: x * dpr + Math.cos(a) * d, y: y * dpr + Math.sin(a) * d, tx: x * dpr, ty: y * dpr, e: .045 + R() * .04, r: (1.5 + R() * 2.5) * dpr, c: cs[i % cs.length], life: 55 + R() * 25 }) } go() },
    stop() { P = []; cancelAnimationFrame(raf); raf = 0 }
  };
}
let rvBusy = false, rvTok = 0;
function rvStop() { rvTok++; rvBusy = false; $('#rv')?.remove(); SFX.cut() }
async function ceremony(t, num) {
  rvStop(); rvBusy = true; const tok = rvTok, key = rvKey(); SFX.scene();
  const cor = colorOf(t), cs = [cor, '#ffffff', '#ffd23f', '#e0157a', '#8a3ffc', '#3ddc97', '#3fa9ff'];
  const rv = document.createElement('div'); rv.id = 'rv'; rv.style.setProperty('--c', cor);
  rv.innerHTML = `<div class="rays"></div><div class="halo"></div><canvas></canvas>
    <div class="stage"><div class="rcard"><div class="fc">${num}</div><div class="bk">?</div></div><div class="rp">${avatar(t)}</div></div><div class="flash"></div>
    <div class="rtxt"><small>Seu amigo secreto é</small><b>${esc(t.nick)}</b></div>
    <div class="rbtn row"><button class="btn sec" data-r="again">Ver de novo</button><button class="btn" data-r="ok">Fechar</button></div>
    <button class="rskip">pular ›</button>`;
  $('#draw').appendChild(rv);
  const q = s => rv.querySelector(s), card = q('.rcard'), pers = q('.rp'), stage = q('.stage'), halo = q('.halo'), flash = q('.flash'), fx = fxLayer(q('canvas'));
  const ctr = () => { const r = rv.getBoundingClientRect(), g = stage.getBoundingClientRect(); return [g.left - r.left, g.top - r.top] };
  let skip = false, ended = false;
  const alive = () => tok === rvTok && rv.isConnected;
  const w = async ms => { await sleep(ms); if (!alive() || skip) throw 0 };
  const buzz = p => navigator.vibrate?.(p);
  const finish = () => { // estado final: pessoa revelada, botões
    if (ended || !alive()) return; ended = true; ls.set(key, 1);
    rv.getAnimations({ subtree: true }).forEach(a => a.cancel());
    rv.classList.remove('evo', 'alt'); rv.classList.add('on', 'shown', 'end'); flash.style.opacity = 0; halo.style.opacity = '';
    $('#mine').classList.add('flip');
  };
  q('.rskip').onclick = () => { skip = true; SFX.cut(); SFX.scene(); finish(); const [x, y] = ctr(); fx.burst(x, y, 100, cs); SFX.boom(); SFX.fanfare(); SFX.pops(8, .8) };
  q('[data-r=ok]').onclick = () => { fx.stop(); rvStop() };
  q('[data-r=again]').onclick = () => { fx.stop(); ceremony(t, num) };
  try {
    if (matchMedia('(prefers-reduced-motion: reduce)').matches) throw 0;
    // 1) o card vai pro centro e começa a girar, cada vez mais rápido, com faíscas sendo sugadas
    await w(40); rv.classList.add('on'); buzz(30); SFX.drone(0); SFX.flyIn(); SFX.riser(5.9);
    // sem giro: o card sobe, pulsa e treme cada vez mais forte enquanto o brilho cresce
    const kf = [{ transform: 'translateY(60vh) scale(.4)', offset: 0 }, { transform: 'translateY(0) scale(1)', offset: .2, easing: 'ease-in-out' }];
    for (let i = 1; i < 24; i++) { const k = i / 24, a = 2 + k * k * 14; kf.push({ transform: `translate(${(i % 2 ? 1 : -1) * a}px,${(i % 3 - 1) * a * .5}px) scale(${1 + k * .15 + (i % 2) * .03 * k})`, offset: .2 + k * .8 }) }
    kf.push({ transform: 'translate(0,0) scale(1.15)', offset: 1 }); // termina reto e centralizado
    card.animate(kf, { duration: 3000, fill: 'forwards' });
    halo.animate([{ opacity: 0, transform: 'scale(.2)' }, { opacity: .85, transform: 'scale(1.35)' }], { duration: 3000, easing: 'ease-in', fill: 'forwards' });
    for (let i = 0; i < 25; i++) { const [x, y] = ctr(); fx.spark(x, y, 3 + (i >> 3), cs); if (i % 3 === 0) SFX.sparkle(); if (i % 5 === 4) buzz(15 + i); await w(120) }
    // 2) evolução: vira silhueta brilhante e pisca entre card e pessoa, acelerando
    rv.classList.add('evo'); buzz(60);
    stage.animate([{ transform: 'scale(1)' }, { transform: 'scale(1.25)' }], { duration: 3000, easing: 'ease-in', fill: 'forwards' });
    let alt = false, k = 0;
    for (const ms of [480, 420, 360, 300, 250, 210, 180, 150, 125, 105, 90, 75, 65, 55, 50, 45, 40, 40, 40, 40]) {
      alt = !alt; rv.classList.toggle('alt', alt); SFX.evo(k++, alt); const [x, y] = ctr(); if (k % 2) fx.spark(x, y, 4, cs); await w(ms);
    }
    // 3) clarão branco… e a pessoa aparece
    flash.animate([{ opacity: 0 }, { opacity: 1 }], { duration: 200, fill: 'forwards' }); buzz(120); SFX.boom();
    await w(260);
    stage.getAnimations().forEach(a => a.cancel()); rv.classList.remove('evo', 'alt'); rv.classList.add('shown'); halo.getAnimations().forEach(a => a.cancel());
    flash.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 1100, easing: 'ease-out', fill: 'forwards' });
    pers.animate([{ transform: 'scale(1.9)' }, { transform: 'scale(.9)', offset: .55 }, { transform: 'scale(1.05)', offset: .8 }, { transform: 'scale(1)' }], { duration: 1000, easing: 'ease-out' });
    const [x, y] = ctr(), r = rv.getBoundingClientRect(); fx.burst(x, y, 110, cs, 1.15); buzz([80, 60, 80, 60, 220]); SFX.fanfare(); SFX.pops(12, 1);
    await w(280); SFX.pops(10, .5); fx.cannon(0, r.height, 1, 55, cs); fx.cannon(r.width, r.height, -1, 55, cs);
    await w(500); fx.rain(80, cs);
    await w(900); finish();
  } catch { const was = ended; finish(); if (!was && alive()) { const [x, y] = ctr(); fx.burst(x, y, 100, cs); fx.rain(60, cs); if (!skip) { SFX.fanfare(); SFX.pops(8, .8) } } }
}

/* ================= admin (?adm) ================= */
function setActor(id) { actor = id; ls.set(LK('actor'), id); A = B = route = null; routeMe = false; routeBar(); render() }
function renderAdmin() {
  $('nav [data-t=admin]').hidden = false;
  const ids = liveIds(), bots = ids.filter(id => st.players[id].bot), t = st.timer;
  const base = location.origin + location.pathname, link = base + '#s=' + room.k + '.' + room.admin;
  $('#t-admin').innerHTML = `<h2>Admin</h2>
  <h3>Links</h3><div class="row" style="margin-top:8px"><button class="btn sec sm" id="aLink">Copiar link da galera</button><button class="btn sec sm" id="aAdm">Copiar meu link de admin</button></div>
  <p class="note">O link de admin leva a sua chave: não mande pra ninguém. Serve pra abrir o admin em outro aparelho.</p>
  <h3>Jogar como</h3><select id="aAs"><option value="${esc(myPub)}">Eu mesmo</option>${bots.map(id => `<option value="${esc(id)}"${id === actor ? ' selected' : ''}>${esc(st.players[id].nick)} (bot)</option>`).join('')}</select>
  <h3>Fase</h3><div class="row" style="margin-top:8px">${['chegada', 'sorteio', 'compras', 'reencontro'].map(f => `<button class="btn sm ${st.fase === f ? '' : 'sec'}" data-fase="${f}">${f}</button>`).join('')}</div>
  <h3>Ponto de encontro</h3><p style="margin:4px 0">${esc(st.ponto?.n || 'nenhum')}</p><button class="btn sec sm" id="aPonto">Escolher</button>
  <h3>Sorteio</h3><p class="note" style="margin-top:4px">${ids.filter(id => st.players[id].ecdh).length} pessoas com perfil. ${st.draw ? 'Já sorteado.' : ''}</p><button class="btn sm" id="aDraw">${st.draw ? 'Sortear de novo' : 'Sortear agora'}</button>${st.draw && !st.revealed ? ' <button class="btn sm sec" id="aBotPull">Bots puxam card</button>' : ''}
  <h3>Cronômetro</h3><div class="row" style="margin-top:8px"><input id="aMin" type="number" min="1" max="300" value="${t ? Math.round(t.dur / 60000) : 60}" style="width:90px"> min
  <button class="btn sm" id="aStart">Iniciar</button>${t ? `<button class="btn sm sec" id="aPause">${t.paused ? 'Retomar' : 'Pausar'}</button><button class="btn sm sec" id="aPlus">+5 min</button>` : ''}</div>
  <h3>Bots</h3><div class="row" style="margin-top:8px"><input id="aBot" placeholder="Nome do bot" maxlength="20" style="flex:1"><button class="btn sm" id="aAddBot">Criar bot</button></div>
  <ul class="list">${bots.map(id => { const p = st.players[id]; return `<li>${avatar(p)}<span class="grow">${esc(p.nick)}<small>${p.pos ? esc(p.pos.loja) + ' · ' + ago(p.pos.t) : 'sem posição'}${p.chegou ? ' · chegou' : ''}</small></span><button class="btn sm sec" data-play="${esc(id)}">Controlar</button><button class="btn sm sec" data-delbot="${esc(id)}" aria-label="Apagar ${esc(p.nick)}">🗑</button></li>` }).join('')}</ul>
  ${bots.length > 1 ? '<button class="btn sm sec" id="aDelBots">Apagar todos os bots</button>' : ''}
  <h3>Pessoas</h3><ul class="list">${ids.filter(id => !st.players[id].bot).map(id => `<li>${avatar(st.players[id])}<span class="grow">${esc(st.players[id].nick)}</span>${id !== myPub ? `<button class="btn sm sec" data-kick="${esc(id)}">Remover</button>` : ''}</li>`).join('')}</ul>
  <h3>Recomeçar</h3><div class="row" style="margin-top:8px"><button class="btn sec sm" id="aReset">Zerar o jogo (mantém perfis)</button><button class="btn sm danger" id="aWipe">Apagar tudo</button></div><p class="note">Apagar tudo remove perfis, bots, chat, posições, pontos, sorteio. Todo mundo começa do zero (o link continua o mesmo).</p>`;
  const copy = (txt, b) => navigator.clipboard.writeText(txt).then(() => b.textContent = 'Copiado!', () => prompt('Copie:', txt));
  $('#aLink').onclick = e => copy(link, e.target);
  $('#aAdm').onclick = e => copy(base + '?adm#s=' + room.k + '.' + room.admin + '&k=' + hex(mySk), e.target);
  $('#aAs').onchange = e => setActor(e.target.value);
  $('#t-admin').querySelectorAll('[data-fase]').forEach(b => b.onclick = () => send('fase', { fase: b.dataset.fase }, null));
  $('#aPonto').onclick = () => pickStore('Ponto de encontro principal', p => send('ponto', { f: p.f, x: p.x, y: p.y, n: p.n }, null));
  $('#aDraw').onclick = doDraw;
  $('#aBotPull')?.addEventListener('click', async () => {
    for (const id of st.draw.ids.filter(id => st.players[id]?.bot && st.pulls[id] == null)) {
      const taken = new Set(Object.values(st.pulls)), free = st.draw.ids.map((_, i) => i).filter(i => !taken.has(i));
      if (free.length) await send('puxar', { seq: st.draw.seq, card: free[Math.floor(Math.random() * free.length)] }, id);
    }
  });
  $('#aStart').onclick = () => send('timer', { start: Date.now(), dur: Math.max(1, +$('#aMin').value || 60) * 60000, paused: 0 }, null);
  $('#aPause')?.addEventListener('click', () => { const now = Date.now(); send('timer', t.paused ? { start: t.start + (now - t.paused), dur: t.dur, paused: 0 } : { ...t, paused: now }, null) });
  $('#aPlus')?.addEventListener('click', () => send('timer', { ...t, dur: t.dur + 5 * 60000 }, null));
  $('#aAddBot').onclick = async () => {
    const nick = $('#aBot').value.trim() || 'Bot ' + (bots.length + 1), id = 'bot-' + Math.random().toString(36).slice(2, 8), j = await ecdhKeys(id);
    await send('bot', { id, nick, cor: COLORS[(Object.keys(st.players).length + 3) % COLORS.length], ecdh: j.pub }, null);
  };
  $('#t-admin').querySelectorAll('[data-play]').forEach(b => b.onclick = () => { setActor(b.dataset.play); tab('jogo') });
  const delBot = id => { if (actor === id) setActor(myPub); return send('expulsar', { id }, null) };
  $('#t-admin').querySelectorAll('[data-delbot]').forEach(b => b.onclick = () => delBot(b.dataset.delbot));
  $('#aDelBots')?.addEventListener('click', async () => { if (!confirm(`Apagar ${bots.length} bots?`)) return; for (const id of bots) await delBot(id) });
  $('#t-admin').querySelectorAll('[data-kick]').forEach(b => b.onclick = () => send('expulsar', { id: b.dataset.kick }, null));
  $('#aReset').onclick = () => send('reset', {}, null);
  $('#aWipe').onclick = () => { if (prompt('Isso apaga TUDO da sala pra todo mundo. Digite APAGAR pra confirmar:')?.trim().toUpperCase() === 'APAGAR') send('limpar', {}, null) };
}

/* ================= início ================= */
function landing() {
  modal(`<h2>Rolê no Dom Pedro</h2><p class="note" style="margin-top:6px">Mapa do shopping, galera ao vivo e amigo secreto. Abra pelo link que o organizador mandou, ou crie uma sala nova.</p>
  <div class="row" style="margin-top:16px"><button class="btn" id="lNew">Criar sala (sou o organizador)</button></div>
  <label for="lIn">Já tenho um link</label><div class="row"><input id="lIn" placeholder="Cole o link aqui" style="flex:1"><button class="btn sec" id="lGo">Entrar</button></div>`);
  $('#lNew').onclick = () => {
    const k = b64(crypto.getRandomValues(new Uint8Array(32))), sk = generateSecretKey(), pub = getPublicKey(sk);
    location.href = location.pathname + '?adm#s=' + k + '.' + pub + '&k=' + hex(sk);
  };
  $('#lGo').onclick = () => { const v = $('#lIn').value.trim(), i = v.indexOf('#'); if (i >= 0) { location.hash = v.slice(i); location.reload() } };
}
suggest($('#qa'), $('#sa'), p => { A = p; calc() }); suggest($('#qb'), $('#sb'), p => { B = p; calc() });
fetch('data.json').then(r => r.json()).then(async d => {
  D = d; D.pois.forEach((p, i) => { p.i = i; if (p.p) { const xs = p.p.map(q => q[0]), ys = p.p.map(q => q[1]); p.bw = Math.max(...xs) - Math.min(...xs); p.bh = Math.max(...ys) - Math.min(...ys) } });
  buildGraph(); setFloor(0); renderCats(); renderList();
  const r = parseHash(); if (!r) { $('#status').textContent = 'Sem sala aberta.'; landing(); return }
  await openRoom(r);
  if (ADM && !isAdmin()) toast('Este aparelho não tem a chave de admin desta sala.');
  if (isAdmin() && !st.ponto) { const k = D.pois.find(p => p.n === 'Cabine de Fotos'); if (k) setTimeout(() => !st.ponto && send('ponto', { f: k.f, x: k.x, y: k.y, n: 'Cabine de Fotos' }, null), 5000) }
  render();
}).catch(e => { console.error(e); $('#status').textContent = 'Não consegui carregar o mapa.' });
addEventListener('hashchange', () => location.reload());
