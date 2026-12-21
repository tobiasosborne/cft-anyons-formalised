"use strict";
const REFRESH = 15, LATE = 60;   // seconds
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => "&#" + c.charCodeAt(0) + ";");
const ORDER = ["verified", "lean", "accepted", "draft", "prose", "open", "rejected", "unreadable"];
const NAMES = {verified: "verified", lean: "lean", accepted: "accepted", draft: "draft", prose: "prose", open: "open",
  rejected: "rejected", unreadable: "unreadable"};
const MEANS = {verified: "proved in Lean and reviewed", lean: "proved in Lean, review pending",
  accepted: "proof on paper accepted, not yet in Lean", draft: "structured proof written, not accepted",
  prose: "prose proof written", open: "no proof yet", rejected: "rejected", unreadable: "file cannot be read now"};
const PROVIDERS = {claudeAgent: "Claude", codex: "Codex", antigravity: "Gemini", muse: "Muse"};
const ROAD_STATES = {done: ["verified", "done"], part: ["draft", "in part"], missing: ["open", "missing"]};

let D = null, byId = {}, skew = 0, lastOk = 0, failure = "", raw = false, inflight = false, tries = 0;
let itemsById = new Map(), itemsByModule = new Map();
const F = {strand: "", status: "", blocked: false, text: ""};
const opened = new Set();        // keys of open <details> and expanded lists

// small helpers -----------------------------------------------------------
const now = () => Date.now() / 1000 - skew;
const st = m => m.status || "unreadable";
const ago = s => s < 0 ? "just now" : s < 60 ? `${Math.floor(s)} s ago` : s < 3600 ? `${Math.floor(s / 60)} min ago`
  : s < 172800 ? `${Math.floor(s / 3600)} h ago` : `${Math.floor(s / 86400)} days ago`;
const clock = (t, sec) => new Date(t * 1000).toLocaleTimeString("en-GB", {hour: "2-digit", minute: "2-digit", second: sec ? "2-digit" : undefined});
const day = t => new Date(t * 1000).toLocaleDateString("en-GB", {day: "numeric", month: "short"});
const when = t => t == null ? "" : `<time data-t="${t}" title="${esc(day(t) + " " + clock(t, true))}">${ago(now() - t)}</time>`;
const plural = (n, w) => `${n} ${w}${n === 1 ? "" : "s"}`;
const nodata = what => `<p class="nodata">No data: ${esc(what)} could not be read.</p>`;
const link = (id, label) => byId[id] ? `<a href="#m=${esc(id)}">${esc(label || id)}</a>` : esc(label || id);
const itemHash = id => "#i=" + encodeURIComponent(id);
const itemLink = id => itemsById.has(id) ? `<a href="${esc(itemHash(id))}">${esc(id)}</a>` : esc(id);
const moduleItems = id => (itemsByModule.get(id) || []).map(itemLink).join(", ");

/* circles: proofs on paper; squares: proofs in Lean */
function shape(s) {
  return {
    open: `<circle class="g-open" cx="6" cy="6" r="4.7"/>`,
    prose: `<circle class="g-prose" cx="6" cy="6" r="4.7"/><circle class="h-prose" cx="6" cy="6" r="2"/>`,
    draft: `<circle class="g-draft" cx="6" cy="6" r="4.7"/><path class="h-draft" d="M6 1.3a4.7 4.7 0 0 0 0 9.4z"/>`,
    accepted: `<circle class="h-accepted" cx="6" cy="6" r="5.5"/>`,
    lean: `<rect class="g-lean" x="1.2" y="1.2" width="9.6" height="9.6"/><path class="h-lean" d="M1.2 1.2H6v9.6H1.2z"/>`,
    verified: `<rect class="h-verified" x=".4" y=".4" width="11.2" height="11.2"/>`,
    rejected: `<path class="g-rejected" d="M6 .6 11.4 6 6 11.4 .6 6zM3.3 8.7 8.7 3.3"/>`,
    unreadable: `<rect class="g-unreadable" x="1" y="1" width="10" height="10"/>`,
  }[s];
}
const glyph = s => `<svg class="g" viewBox="0 0 12 12" aria-hidden="true">${shape(s)}</svg>`;

/* Replace content only when it changed, and keep focus and scroll inside it. */
const shown = {};
function put(id, html) {
  if (shown[id] === html) return;
  shown[id] = html;
  const el = $(id), a = document.activeElement;
  const key = el.contains(a) && a !== el ? a.getAttribute("href") || a.dataset.k : null;
  const inner = [...el.querySelectorAll(".scroll")].map(e => e.scrollTop), top = el.scrollTop;
  el.innerHTML = html;
  el.scrollTop = top;
  el.querySelectorAll(".scroll").forEach((e, i) => { e.scrollTop = inner[i] || 0; });
  if (key) [...el.querySelectorAll("a,button,summary")].find(
    e => (e.getAttribute("href") || e.dataset.k) === key)?.focus({preventScroll: true});
}
const details = (k, summary, body) =>
  `<details data-d="${esc(k)}"${opened.has(k) ? " open" : ""}><summary data-k="${esc(k)}">${summary}</summary>${body}</details>`;
function list(key, items, n = 7) {
  const all = opened.has(key), rest = items.length - n;
  return `<ul>${(all ? items : items.slice(0, n)).join("")}</ul>` + (rest > 0
    ? `<button class="more" data-k="more-${key}" data-more="${key}">${all ? "Show fewer" : `${rest} more`}</button>` : "");
}

// sections ------------------------------------------------------------------
const total = key => D.strands.reduce((n, s) => n + s.counts[key], 0);

function roadmap() {
  if (!D.roadmap) return put("roadmap", nodata("roadmap.toml"));
  const {stars, items} = D.roadmap;
  const h = stars.map(s => {
    const groups = new Map(), counts = {done: 0, part: 0, missing: 0};
    for (const i of items) {
      if (i.star !== s.id) continue;
      if (!groups.has(i.group)) groups.set(i.group, []);
      groups.get(i.group).push(i);
      counts[i.state]++;
    }
    const bar = Object.entries(ROAD_STATES).filter(([state]) => counts[state]).map(([state, [shape]]) =>
      `<i class="s-${shape}" style="flex:${counts[state]}"></i>`).join("");
    const legend = Object.entries(ROAD_STATES).map(([state, [shape, label]]) =>
      `<span>${glyph(shape)} ${counts[state]} ${label}</span>`).join("");
    const blocks = [...groups].map(([group, list]) => `<div class="road-group"><h4>${esc(group)}</h4><div class="road-grid">${list.map(i => {
      const [shape, label] = ROAD_STATES[i.state], ms = i.resolved_modules;
      const meta = [label, i.kind !== "result" && i.kind, (i.rows || []).join(", "),
        ms.length && `${ms.filter(m => m.status === "verified").length} of ${ms.length} modules verified`];
      return `<a class="road-card" href="${esc(itemHash(i.id))}"${selectedItem() === i.id ? ' aria-current="true"' : ""}>
        ${glyph(shape)} <span><span class="road-title">${i.title_html}</span>
        <span class="note">${meta.filter(Boolean).map(esc).join(" · ")}</span></span></a>`;
    }).join("")}</div></div>`).join("");
    return `<article class="road-star"><h3>${esc(s.title)} <span class="dim">(${esc(s.id)})</span></h3>
      <p class="tex">${s.statement_html}</p><p class="note">Set by ${esc(s.set)} · ${esc(s.source)}</p>
      <div class="road-progress"><div class="legend">${legend}</div><div class="bar" aria-hidden="true">${bar}</div></div>
      ${blocks}</article>`;
  }).join("");
  put("roadmap", h || '<p class="dim">No north stars recorded.</p>');
}

function register() {
  const reg = D.upstream_register;
  if (!reg) return put("register", nodata("the upstream register"));
  const stars = Object.keys(reg.closures);
  const cells = r => `<td>${r.reviewed}</td><td>${r.with_module}</td>` + stars.map(id => {
    const c = r.closures[id];
    return `<td>${c?.rows ?? "—"}</td><td>${c?.with_module ?? "—"}</td>`;
  }).join("");
  const table = `<div class="register-scroll" tabindex="0" role="region" aria-label="Register counts by series">
    <table><thead><tr><th scope="col">Series</th><th scope="col">Reviewed</th><th scope="col">Reviewed with module</th>${
      stars.map(id => `<th scope="col">${esc(id)} closure</th><th scope="col">${esc(id)} closure with module</th>`).join("")}</tr></thead>
    <tbody>${reg.series.map(r => `<tr><th scope="row">${esc(r.series)}</th>${cells(r)}</tr>`).join("")}</tbody>
    <tfoot><tr><th scope="row">Total</th>${cells(reg.total)}</tr></tfoot></table></div>`;
  const lists = stars.map(id => {
    if (!reg.closures[id]) return `<p class="note">No closure data for ${esc(id)}. The register has no such row.</p>`;
    const missing = reg.closures[id].filter(r => !r.modules.length);
    return details(`register/${id}`, `${esc(id)} closure · ${plural(missing.length, "row")} without a module`,
      missing.length ? `<ul class="plain register-rows">${missing.map(r => `<li><b>${esc(r.label)}</b>
        <span>${esc(r.claim)}</span> <span class="note">Depth ${r.depth}</span></li>`).join("")}</ul>` : "<p>All rows have a module.</p>");
  }).join("");
  put("register", `<p class="note">Upstream HEAD <code>${esc(reg.head)}</code></p>${table}${lists}`);
}

function strands() {
  if (!D.modules) return put("strands", nodata("modules/"));
  const cols = ORDER.slice(0, 7), running = s => D.threads && D.threads.filter(t => t.active && (s == null || t.strand === s)).length;
  const cell = (n, name, g, extra = "") => `<div class="c${n ? "" : " zero"}">${g ? `<span class="lab">${glyph(g)}</span> ` : ""}${n ?? "–"}<span class="lab">${name}</span>${extra}</div>`;
  const line = (counts, blocked, waived, run) => cols.map(k => cell(counts[k], NAMES[k], k,
    k === "accepted" && waived ? `<small title="accepted on the strength of the upstream review">${waived} waived</small>` : "")).join("")
    + cell(blocked, "waiting") + cell(run, "running");
  const sum = Object.fromEntries(ORDER.map(k => [k, total(k)]));
  const all = D.modules.length;
  let h = `<div class="st"><div class="row head"><div></div><div></div>` + cols.map(k =>
    `<div class="c" title="${MEANS[k]}">${glyph(k)}${k === "lean" ? "lean, unreviewed" : NAMES[k]}</div>`).join("")
    + `<div class="c" title="modules with an input that is not accepted">waiting for an input</div><div class="c">agents running</div></div>`;
  h += `<div class="row all"><div class="name">All strands</div><div class="viz"><div class="bar">` + ORDER.filter(k => sum[k]).map(k =>
    `<i class="s-${k}" data-tip="${sum[k]} of ${all} ${NAMES[k]}: ${MEANS[k]}" style="flex:${sum[k]}"></i>`).join("") + `</div></div>`
    + line(sum, D.strands.reduce((n, s) => n + s.blocked, 0), D.strands.reduce((n, s) => n + s.waived, 0), running()) + `</div>`;
  for (const s of D.strands) {
    const ms = D.modules.filter(m => (m.strand || "") === s.id).sort((a, b) => ORDER.indexOf(st(a)) - ORDER.indexOf(st(b)));
    h += `<div class="row${F.strand === s.id ? " sel" : ""}"><div class="name"><b>${esc(s.id || "no strand")}</b><span>${esc(s.about)}</span></div>
      <div class="viz marks">` + ms.map(m => `<a href="#m=${esc(m.id)}" class="${m.blocked_by.length ? "b" : ""}${cur() === m.id ? " on" : ""}" data-tip="${esc(m.id)}: ${st(m)}${
        m.blocked_by.length ? ", waits for " + esc(m.blocked_by.map(b => b.id).join(", ")) : ""}" aria-label="${esc(m.id)}, ${st(m)}">${glyph(st(m))}</a>`).join("")
      + `</div>${line(s.counts, s.blocked, s.waived, running(s.id))}</div>`;
  }
  put("strands", h + `</div>`);
  const bad = sum.unreadable ? ` ${glyph("unreadable")} ${plural(sum.unreadable, "module file")} cannot be read at the moment.` : "";
  put("key", `One mark per module. Circles are proofs on paper, squares are proofs in Lean. A <b>bar under a mark</b> means that an input is not accepted yet. Counts are from the files on disk, which can be ahead of main.${bad}`);
  put("sum", `<b>${sum.verified} of ${all}</b> results verified in Lean. <b>${sum.accepted + sum.lean}</b> more accepted on paper${
    sum.lean ? `, of which ${sum.lean} await the check of their Lean statements` : ""}. <b>${sum.rejected}</b> rejected.`);
}

function progress() {
  if (!D.threads) put("threads", nodata("T3's thread list"));
  else {
    const act = D.threads.filter(t => t.active), names = D.strands.map(s => s.id).filter(Boolean);
    const groups = [...names, ""].map(s => [s, act.filter(t => names.includes(t.strand) ? t.strand === s : !s)]).filter(g => g[1].length);
    put("threads", groups.map(([s, ts]) => `<h4>${esc(s || "other")}</h4><ul>` + ts.sort((a, b) => b.lead - a.lead || a.since - b.since).map(t =>
      `<li>${esc(t.title)}<span class="sub">${esc(t.model || "model unknown")}, ${t.active === "running" ? "since" : esc(t.active) + " since"} ${
        t.since ? clock(t.since) : "unknown"}, last activity ${when(t.updated)}</span></li>`).join("") + `</ul>`).join("")
      || `<p class="dim">None.</p>`);
  }

  if (!D.changes) put("changes", nodata("git status"));
  else {
    const g = {};
    for (const c of D.changes) (g[c.path.split("/")[1]] ??= []).push(c);
    const rows = Object.entries(g).map(([id, cs]) => ({id, cs, t: Math.max(...cs.map(c => c.mtime || 0))})).sort((a, b) => b.t - a.t);
    put("changes", (rows.length ? list("changes", rows.map(r => {
      const m = byId[r.id], moved = m && m.head_status && m.status && m.head_status !== m.status;
      return `<li>${m ? glyph(st(m)) + " " : ""}${link(r.id)}<span class="sub">${r.cs.map(c => esc(c.path.split("/").slice(2).join("/"))
        + (c.state === "new" ? "" : ` (${c.state})`)).join(", ")}${r.t ? ", " + when(r.t) : ""}</span>${
        moved ? `<span class="sub">status ${m.head_status} on main, ${m.status} here</span>` : ""}</li>`;
    })) : `<p class="dim">None.</p>`) + (D.other_changes ? `<p class="note">${plural(D.other_changes, "more file")} outside modules/.</p>` : ""));
  }

  if (!D.branches) put("branches", nodata("the list of branches"));
  else {
    const owner = {};
    for (const m of D.modules || []) if (m.lean_module) owner["lean/" + m.lean_module.replaceAll(".", "/") + ".lean"] = m.id;
    const rows = D.branches.active.map(b => {
      const un = b.uncommitted || [], t = D.threads && b.worktree && D.threads.find(t => t.worktree === b.worktree);
      const ids = [...new Set([...b.files, ...un.map(u => u.path)].map(p => owner[p]).filter(Boolean))];
      const last = Math.max(b.time || 0, ...un.map(u => u.mtime || 0));
      const facts = [b.ahead ? plural(b.ahead, "commit") + " not on main" : "", un.length ? plural(un.length, "uncommitted file") : "",
        b.behind ? `${b.behind} behind main` : "", b.detached ? "no local branch" : ""].filter(Boolean).join(", ");
      return `<li>${esc(b.branch.replace(/^t3\//, ""))}${t?.active ? ` <span class="dim">(agent ${esc(t.active)})</span>` : ""}<span class="sub">${facts}${
        last ? ", " + when(last) : ""}</span>${ids.length ? `<span class="sub">${ids.map(i => link(i)).join(", ")}</span>` : ""}${
        b.error ? `<span class="sub">worktree could not be read: ${esc(b.error)}</span>` : ""}</li>`;
    });
    put("branches", (rows.length ? list("branches", rows, 6) : `<p class="dim">None.</p>`)
      + (D.branches.idle ? `<p class="note">${plural(D.branches.idle, "other branch").replace("branchs", "branches")} with nothing new.</p>` : ""));
  }

  put("commits", !D.commits ? nodata("git log") : list("commits", D.commits.map(c =>
    `<li>${esc(c.subject)}<span class="sub">${esc(c.hash)}, ${when(c.time)}</span></li>`), 6));
}

// history chart ---------------------------------------------------------------
let H = null;
function history_() {
  const label = F.strand || "all strands";
  if (!D.history) return put("history", nodata("the git history"));
  const pts = D.history.map(p => {
    const n = Object.fromEntries(ORDER.map(k => [k, 0]));
    for (const [s, c] of Object.entries(p.counts)) if (!F.strand || s === F.strand) for (const k in c) n[k] += c[k];
    return {t: p.time, hash: p.hash, n, sum: ORDER.reduce((a, k) => a + n[k], 0)};
  });
  if (!pts.length) return put("history", `<p class="dim">No module has been committed yet.</p>`);
  const W = Math.max(300, $("history").clientWidth - 2), ht = 270, L = 40, R = 14, T = 14, B = 28;
  const t0 = pts[0].t, t1 = Math.max(Math.ceil(now() / 60) * 60, t0 + 60), top = Math.max(1, ...pts.map(p => p.sum));
  const x = t => L + (W - L - R) * (t - t0) / (t1 - t0), y = v => T + (ht - T - B) * (1 - v / yMax);
  const step = [1, 2, 5, 10, 20, 50, 100, 200, 500, 1000].find(s => top / s <= 5), yMax = Math.ceil(top / step) * step;
  const used = ORDER.filter(k => pts.some(p => p.n[k]));
  let s = "";
  for (let v = 0; v <= yMax; v += step) s += `<line class="${v ? "grid" : "axis"}" x1="${L}" x2="${W - R}" y1="${y(v)}" y2="${y(v)}"/><text x="${L - 8}" y="${y(v) + 4}" text-anchor="end">${v}</text>`;
  const tick = [60, 300, 600, 1800, 3600, 10800, 21600, 43200, 86400, 172800, 604800, 1209600, 2592000, 7776000].find(q => (t1 - t0) / q <= W / 95) || 31536000;
  const off = new Date(t0 * 1000).getTimezoneOffset() * 60;
  for (let t = Math.ceil((t0 - off) / tick) * tick + off; t <= t1; t += tick)
    if (x(t) > L + 12 && x(t) < W - 24) s += `<line class="axis" x1="${x(t)}" x2="${x(t)}" y1="${y(0)}" y2="${y(0) + 4}"/><text x="${x(t)}" y="${ht - 9}" text-anchor="middle">${
      tick >= 86400 || (t - off) % 86400 === 0 ? day(t) : clock(t)}</text>`;
  const base = pts.map(() => 0);
  for (const k of used) {
    const lo = base.slice();
    pts.forEach((p, i) => { base[i] += p.n[k]; });
    const up = [], down = [];
    pts.forEach((p, i) => {
      const a = x(p.t), b = x(i + 1 < pts.length ? pts[i + 1].t : t1), gap = p.n[k] && lo[i] ? 1.5 : 0;
      up.push(`${a.toFixed(1)},${y(base[i]).toFixed(1)} ${b.toFixed(1)},${y(base[i]).toFixed(1)}`);
      down.unshift(`${b.toFixed(1)},${(y(lo[i]) - gap).toFixed(1)} ${a.toFixed(1)},${(y(lo[i]) - gap).toFixed(1)}`);
    });
    s += `<polygon class="f-${k}" points="${up.join(" ")} ${down.join(" ")}"/>`;
  }
  H = {pts, x, t0, t1, L, R, W, T, B, ht, used};
  const rows = pts.slice().reverse().map(p => `<tr><td>${day(p.t)} ${clock(p.t)}</td><td>${p.hash}</td>${used.map(k => `<td>${p.n[k]}</td>`).join("")}<td>${p.sum}</td></tr>`);
  put("history", `<p class="note">Modules by status on main, ${esc(label)}, one step per commit. The total grows as results are added.</p>
    <div class="legend">${used.map(k => `<span>${glyph(k)} ${NAMES[k]} <b class="num">${pts.at(-1).n[k]}</b></span>`).join("")}</div>
    <svg class="chart" height="${ht}" viewBox="0 0 ${W} ${ht}" role="img" aria-label="Modules by status over time, table below">${s}<line class="cross" id="cross" y1="${T}" y2="${ht - B}" visibility="hidden"/></svg>
    ${details("hist", "Show as table", `<div class="scroll"><table><tr><th>time</th><th>commit</th>${used.map(k => `<th>${NAMES[k]}</th>`).join("")}<th>total</th></tr>${rows.join("")}</table></div>`)}`);
}
$("history").addEventListener("pointermove", e => {
  const svg = e.target.closest("svg.chart");
  if (!svg || !H) return hideTip();
  const r = svg.getBoundingClientRect(), px = (e.clientX - r.left) * H.W / r.width;
  if (px < H.L || px > H.W - H.R) return hideTip();
  const t = H.t0 + (px - H.L) / (H.W - H.L - H.R) * (H.t1 - H.t0), p = H.pts.findLast(p => p.t <= t) || H.pts[0];
  const c = $("cross"); c.setAttribute("x1", px); c.setAttribute("x2", px); c.setAttribute("visibility", "visible");
  tip(`${day(t)} ${clock(t)}, after ${esc(p.hash)}<br>${H.used.map(k => `${p.n[k]} ${NAMES[k]}`).join("<br>")}<br>${p.sum} in total`, e);
});

// quota -----------------------------------------------------------------------
function quota() {
  if (!D.quota) return put("quota", nodata("the quota cache"));
  put("quota", D.quota.providers.map(p => {
    const stale = p.checked_at && now() - p.checked_at > D.quota.stale_minutes * 60;
    const wins = p.windows.map(w => {
      const n = v => `${Math.round(v)}%`;
      if (w.reset_passed) return `<div class="win">${esc(w.label)}<br><span class="dim">No data since this window was reset.</span></div>`;
      if (w.used == null) return `<div class="win">${esc(w.label)}<br><span class="dim">No data.</span></div>`;
      const gap = w.gap == null ? null : Math.round(w.gap);
      const pace = w.short || gap == null ? "" : gap === 0 ? "on pace" : `${plural(Math.abs(gap), "point")} ${gap > 0 ? "over" : "under"} pace`;
      return `<div class="win"><div><span>${esc(w.label)}</span><span>${pace}</span></div>
        <div class="track"><i style="width:${Math.min(100, Math.max(0, w.used))}%"></i>${w.elapsed == null ? "" : `<b style="left:calc(${w.elapsed}% - 1px)"></b>`}</div>
        <span class="dim num">${n(w.used)} used, ${w.elapsed == null ? "elapsed time unknown" : n(w.elapsed) + " of the time gone"}${
          w.resets_at ? `, resets ${day(w.resets_at)} ${clock(w.resets_at)}` : ""}</span></div>`;
    }).join("");
    return `<div class="q"><div class="top"><b>${PROVIDERS[p.provider] || esc(p.provider)}</b><span class="dim">${
      p.checked_at ? (stale ? "old reading, " : "read ") + when(p.checked_at) : "never read"}</span></div>${wins || `<p class="dim">No data.</p>`}</div>`;
  }).join("") + `<p class="note">The bar is the share used, the upright line the share of the time gone.</p>`);
}

// filters -----------------------------------------------------------------------
const matches = m => (!F.strand || m.strand === F.strand) && (!F.status || st(m) === F.status) && (!F.blocked || m.blocked_by.length > 0)
  && (!F.text || `${m.id} ${m.title || ""} ${(m.rows || []).join(" ")}`.toLowerCase().includes(F.text));
function filters() {
  if (!D.modules) return;
  put("f-strand", ["", ...D.strands.map(s => s.id).filter(Boolean)].map(s =>
    `<button data-k="s-${esc(s)}" data-strand="${esc(s)}" aria-pressed="${F.strand === s}">${esc(s || "all")}</button>`).join(""));
  if (!$("f-status").options.length) $("f-status").innerHTML = `<option value="">any</option>` + ORDER.map(s => `<option>${s}</option>`).join("");
  $("f-count").textContent = `${D.modules.filter(matches).length} of ${D.modules.length} modules`;
}

// dependency graph ----------------------------------------------------------------
const ROW = 30, BOX = 24, GAP = 54, LANE = 14;
const measure = (() => { const c = document.createElement("canvas").getContext("2d"), memo = {};
  return t => { c.font = `12.5px ${getComputedStyle(document.body).fontFamily}`; return memo[t] ??= Math.ceil(c.measureText(t).width) + 34; }; })();

/* Column of every module: one more than its deepest input. Modules without inputs move next to their first use. */
function columns(mods) {
  const here = new Set(mods.map(m => m.id)), col = {}, users = {};
  const depth = (id, trail) => {
    if (col[id] != null) return col[id];
    if (trail.has(id)) return 0;      // a cycle, which db.py check reports
    trail.add(id);
    return col[id] = Math.max(-1, ...byId[id].deps.filter(d => here.has(d)).map(d => depth(d, trail))) + 1;
  };
  for (const m of mods) { depth(m.id, new Set()); for (const d of m.deps) (users[d] ??= []).push(m.id); }
  for (const m of mods) if (!m.deps.some(d => here.has(d)) && users[m.id]) col[m.id] = Math.max(0, Math.min(...users[m.id].map(u => col[u])) - 1);
  return col;
}
/* Layered layout of one connected component. Returns nodes with column and y, and edges as chains. */
function layer(ids, deps, col) {
  const inside = new Set(ids), up = {}, down = {}, inputs = id => deps[id];
  const cols = [], chains = [], add = (n, c) => { (cols[c] ??= []).push(n); up[n] = []; down[n] = []; };
  ids.forEach(i => add(i, col[i]));
  ids.forEach(i => inputs(i).forEach(d => {
    const chain = [d];
    for (let c = col[d] + 1; c < col[i]; c++) { const v = `${d}>${i}@${c}`; add(v, c); chain.push(v); }
    chain.push(i);
    chain.slice(1).forEach((n, k) => { down[chain[k]].push(n); up[n].push(chain[k]); });
    chains.push({from: d, to: i, chain});
  }));
  for (let c = 0; c < cols.length; c++) cols[c] ??= [];
  const pos = {}, index = () => cols.forEach(c => c.forEach((n, k) => { pos[n] = k; }));
  index();
  const mean = (ns, f) => ns.length ? ns.reduce((a, n) => a + f(n), 0) / ns.length : null;
  for (let it = 0; it < 12; it++) {
    const fwd = it % 2 === 0, seq = fwd ? cols : cols.slice().reverse();
    for (const c of seq) {
      const key = Object.fromEntries(c.map(n => [n, mean((fwd ? up : down)[n], m => pos[m]) ?? pos[n]]));
      c.sort((a, b) => key[a] - key[b] || (a < b ? -1 : 1));
      index();
    }
  }
  const tall = n => inside.has(n) ? ROW : 12, Y = {};
  cols.forEach(c => { let y = 0; c.forEach(n => { Y[n] = y + tall(n) / 2; y += tall(n); }); });
  const settle = (c, want) => {      // keep the order and the spacing, move towards the wanted heights
    const blocks = [];
    c.forEach(n => {
      blocks.push({ns: [n], h: tall(n), w: want[n], k: 1});
      while (blocks.length > 1) {
        const b = blocks.at(-1), a = blocks.at(-2);
        if (a.w + a.h / 2 <= b.w - b.h / 2 + 1e-6) break;
        const start = (a.k * (a.w - a.h / 2) + b.k * (b.w - b.h / 2 - a.h)) / (a.k + b.k);
        blocks.splice(-2, 2, {ns: [...a.ns, ...b.ns], h: a.h + b.h, w: start + (a.h + b.h) / 2, k: a.k + b.k});
      }
    });
    blocks.forEach(b => { let y = b.w - b.h / 2; b.ns.forEach(n => { Y[n] = y + tall(n) / 2; y += tall(n); }); });
  };
  for (let it = 0; it < 10; it++) for (const c of it % 2 ? cols.slice().reverse() : cols)
    settle(c, Object.fromEntries(c.map(n => [n, mean([...up[n], ...down[n]], m => Y[m]) ?? Y[n]])));
  const lo = Math.min(...Object.values(Y)) - ROW / 2;
  for (const n in Y) Y[n] -= lo;
  return {cols, col, Y, chains, height: Math.max(...Object.values(Y)) + ROW / 2, inside};
}

let G = null, layoutKey = "";
function layout() {
  const mods = D.modules.filter(m => !F.strand || m.strand === F.strand);
  const key = JSON.stringify([D.strands.map(s => s.id), mods.map(m => [m.id, m.strand, m.deps])]);
  if (key === layoutKey) return G;
  layoutKey = key;
  const lanes = [], at = {}, widths = [], edges = [], col = columns(mods);
  for (const s of D.strands) {
    const ids = mods.filter(m => (m.strand || "") === s.id).map(m => m.id), here = new Set(ids);
    if (!ids.length) continue;
    const deps = Object.fromEntries(ids.map(i => [i, byId[i].deps.filter(d => here.has(d))]));
    const near = Object.fromEntries(ids.map(i => [i, [...deps[i]]]));
    ids.forEach(i => deps[i].forEach(d => near[d].push(i)));
    const seen = new Set(), comps = [], alone = [];
    for (const i of ids) {
      if (seen.has(i)) continue;
      const c = [], todo = [i]; seen.add(i);
      while (todo.length) { const n = todo.pop(); c.push(n); near[n].forEach(m => { if (!seen.has(m)) { seen.add(m); todo.push(m); } }); }
      c.length > 1 ? comps.push(layer(c.sort(), deps, col)) : alone.push(i);
    }
    comps.sort((a, b) => b.inside.size - a.inside.size);
    comps.forEach(c => c.cols.forEach((ns, k) => { widths[k] = Math.max(widths[k] || 0, ...ns.filter(n => c.inside.has(n)).map(measure), 60); }));
    lanes.push({s, comps, alone, n: ids.length});
  }
  const X = []; let w = LANE;
  widths.forEach((v, k) => { X[k] = w; w += v + GAP; });
  const width = Math.max(w - GAP + 16, 900);
  let y = 0;
  for (const l of lanes) {
    l.y = y; y += 38;
    for (const c of l.comps) {
      c.cols.forEach((ns, k) => ns.forEach(n => { if (c.inside.has(n)) at[n] = {x: X[k], y: y + c.Y[n], w: measure(n)}; }));
      for (const e of c.chains) {
        const a = at[e.from]; let d = `M${a.x + a.w} ${a.y}`, px = a.x + a.w, py = a.y, k = c.col[e.from];
        const right = X[k] + widths[k];
        if (right > px) { d += `H${right}`; px = right; }
        for (const n of e.chain.slice(1)) {
          k++;
          const ny = y + c.Y[n], nx = X[k], m = (px + nx) / 2;
          d += `C${m} ${py} ${m} ${ny} ${nx} ${ny}`; px = nx; py = ny;
          if (n !== e.to) { px = X[k] + widths[k]; d += `H${px}`; }
        }
        edges.push({from: e.from, to: e.to, d});
      }
      y += c.height + 8;
    }
    if (l.alone.length) {
      let x = LANE; y += 2;
      for (const n of l.alone) {
        if (x > LANE && x + measure(n) > width - 16) { x = LANE; y += ROW; }
        at[n] = {x, y: y + ROW / 2, w: measure(n)}; x += measure(n) + 12;
      }
      y += ROW + 6;
    }
    y += 8;
  }
  for (const m of mods) for (const d of m.deps) if (at[d] && byId[d].strand !== m.strand) {   // between strands
    const a = at[d], b = at[m.id], x1 = a.x + a.w, bend = Math.max(40, Math.abs(b.x - x1) / 2);
    edges.push({from: d, to: m.id, d: `M${x1} ${a.y}C${x1 + bend} ${a.y} ${b.x - bend} ${b.y} ${b.x} ${b.y}`});
  }
  return G = {lanes, at, edges, width, height: y};
}
function family(id) {
  const out = new Set([id]);
  for (const key of ["deps", "used_by"]) {
    const todo = [id], seen = new Set([id]);
    while (todo.length) for (const n of byId[todo.pop()]?.[key] || []) if (!seen.has(n)) { seen.add(n); out.add(n); todo.push(n); }
  }
  return out;
}
function graph() {
  if (!D.modules) return put("graph", nodata("modules/"));
  const g = layout(), sel = byId[cur()] && g.at[cur()] ? cur() : "", fam = sel ? family(sel) : null;
  const ok = id => matches(byId[id]) && (!fam || fam.has(id));
  const order = g.edges.slice().sort((a, b) => (ok(a.from) && ok(a.to)) - (ok(b.from) && ok(b.to)));
  const s = g.lanes.map((l, i) => (i ? `<line class="sep" x1="0" x2="${g.width}" y1="${l.y}" y2="${l.y}"/>` : "")
    + `<text class="lane" x="14" y="${l.y + 25}">${esc(l.s.id || "no strand")} <tspan class="lane2" dx="6">${plural(l.n, "module")}</tspan></text>`).join("")
    + order.map(e => `<path class="e ${ok(e.from) && ok(e.to) ? fam ? "on" : "" : "off"}" data-a="${esc(e.from)}" data-b="${esc(e.to)}" d="${e.d}"/>`).join("")
    + Object.entries(g.at).map(([id, p]) => { const m = byId[id]; return `<a href="#m=${esc(id)}" aria-label="${esc(id)}, ${st(m)}"><g class="n${m.blocked_by.length ? " b" : ""}${ok(id) ? "" : " off"}${id === sel ? " cur" : ""}" data-id="${esc(id)}" transform="translate(${p.x} ${(p.y - BOX / 2).toFixed(1)})"><rect class="box" width="${p.w}" height="${BOX}" rx="3"/><g transform="translate(8 6)">${shape(st(m))}</g><text x="26" y="16.5">${esc(id)}</text></g></a>`; }).join("");
  put("graph", `<svg width="${g.width}" height="${g.height}" viewBox="0 0 ${g.width} ${g.height}">${s}</svg>`);
}
for (const [ev, on] of [["pointerover", true], ["pointerout", false]]) $("graph").addEventListener(ev, e => {
  const id = e.target.closest(".n")?.dataset.id;
  if (!id || cur()) return;
  $("graph").querySelectorAll(".e").forEach(p => { if (p.dataset.a === id || p.dataset.b === id) p.classList.toggle("on", on); });
});

// module list ------------------------------------------------------------------------
const proved = m => D.proved.includes(m.status);
const statusText = m => st(m) + (proved(m) && (m.review_waived || m.upstream_review) ? `<span class="sub">paper review waived</span>` : "");
function modules() {
  if (!D.modules) return put("modules", nodata("modules/"));
  let h = "";
  for (const s of D.strands) {
    const ms = D.modules.filter(m => (m.strand || "") === s.id && matches(m)).sort((a, b) => ORDER.indexOf(st(a)) - ORDER.indexOf(st(b)));
    if (!ms.length) continue;
    // strands are folded on a phone until opened or filtered
    const key = "fold-" + s.id, fold = innerWidth <= 640 && !opened.has(key) && !(F.strand || F.status || F.text || F.blocked);
    h += `<div class="mh"><h3>${esc(s.id || "no strand")}</h3><span class="dim">${esc(s.about)}</span></div>`;
    if (fold) { h += `<button class="more" data-k="${key}" data-unfold="${key}">Show ${plural(ms.length, "module")}</button>`; continue; }
    h += `<div class="mt">
      <div class="m head"><div>Status</div><div>Module</div><div>Upstream</div><div>Prover</div><div>Reviewer</div><div>Waiting for</div></div>`;
    h += ms.map(m => {
      const links = moduleItems(m.id), road = links ? `<span class="sub">Roadmap ${links}</span>` : "";
      if (m.unreadable) return `<div class="m" data-id="${esc(m.id)}"><div>${glyph("unreadable")} unreadable</div><div><a class="id" href="#m=${esc(m.id)}">${esc(m.id)}</a><span class="sub">${esc(m.unreadable)}${m.head_status ? `. On main: ${m.head_status}` : ""}</span>${road}</div><div class="none"></div><div class="none"></div><div class="none"></div><div class="none"></div></div>`;
      const wait = m.blocked_by.length ? m.blocked_by.map(b => `${link(b.id)} <span class="dim">(${b.status})</span>`).join(", ")
        : m.lean_waits.length ? `<span class="dim">Lean proof of</span> ${m.lean_waits.map(b => link(b.id)).join(", ")}` : "";
      return `<div class="m${cur() === m.id ? " on" : ""}" data-id="${esc(m.id)}"><div>${glyph(m.status)} ${statusText(m)}</div>
        <div><a class="id" href="#m=${esc(m.id)}">${esc(m.id)}</a><span class="ti">${m.title_html}</span>${
          m.uncommitted.length ? `<span class="sub">uncommitted: ${esc(m.uncommitted.join(", "))}</span>` : ""}${road}</div>
        <div class="${m.rows.length ? "" : "none"}"><span class="lab">Upstream </span>${esc(m.rows.join(", "))}</div>
        <div class="${m.prover ? "" : "none"}"><span class="lab">Prover </span>${esc(m.prover)}</div>
        <div class="${m.reviewer ? "" : "none"}"><span class="lab">Reviewer </span>${esc(m.reviewer)}</div>
        <div class="${wait ? "" : "none"}"><span class="lab">Waiting for </span>${wait}</div></div>`;
    }).join("") + `</div>`;
  }
  put("modules", h || `<p class="dim">No module matches.</p>`);
}

// detail panel ---------------------------------------------------------------------------
const cur = () => decodeURIComponent((location.hash.match(/^#m=([\w-]+)$/) || [])[1] || "");
function selectedItem() {
  if (!location.hash.startsWith("#i=")) return "";
  try { return decodeURIComponent(location.hash.slice(3)); } catch { return ""; }
}
const tex = x => raw ? `<pre>${esc(x.source ?? x.statement)}</pre>` : `<div class="tex">${x.html}</div>`;
const fields = rows => `<dl>${rows.filter(r => r[1]).map(([label, value]) => `<dt>${label}</dt><dd>${value}</dd>`).join("")}</dl>`;

function itemPanel(id, close) {
  if (!D.roadmap) return `<div class="top"><span></span>${close}</div>${nodata("roadmap.toml")}`;
  const i = itemsById.get(id);
  if (!i) return `<div class="top"><h2>${esc(id)}</h2>${close}</div><p>There is no roadmap item with this id.</p>`;
  const [shape, label] = ROAD_STATES[i.state];
  const withStatus = (entries, status, showId) => entries.map(e => `${showId(e.id)} <span class="dim">(${esc(e[status])})</span>`).join(", ");
  const neededBy = D.roadmap.items.filter(x => x.needs?.includes(i.id)).map(x => itemLink(x.id)).join(", ");
  return `<div class="top"><span>${glyph(shape)} ${label}</span>${close}</div><h2>${esc(id)}</h2>
    <p class="ti">${i.title_html}</p>${i.note_html ? `<p class="tex">${i.note_html}</p>` : ""}` + fields([
    ["Kind", esc(i.kind)], ["Coverage", esc(i.coverage)], ["Needs", (i.needs || []).map(itemLink).join(", ")],
    ["Needed by", neededBy], ["Upstream rows", esc((i.rows || []).join(", "))],
    ["Modules", withStatus(i.resolved_modules, "status", link)], ["Planned modules", esc((i.planned || []).join(", "))],
    ["Definitions", withStatus(i.resolved_definitions, "lean_status", esc)], ["Truths", withStatus(i.resolved_truths, "status", esc)],
  ]);
}

function panel() {
  const id = cur(), item = selectedItem(), p = $("panel"), open = !!(id || item);
  if (p.hidden === open) { p.hidden = !open; document.body.classList.toggle("open", open); }
  if (!open || !D) return;
  p.setAttribute("aria-label", item ? "Roadmap item" : "Module");
  const close = `<button class="text" data-k="close" data-close>Close</button>`, m = byId[id];
  if (item) return put("panel", itemPanel(item, close));
  if (!D.modules) return put("panel", `<div class="top"><span></span>${close}</div>${nodata("modules/")}`);
  if (!m) return put("panel", `<div class="top"><h2>${esc(id)}</h2>${close}</div><p>There is no module with this id.</p>`);
  const file = f => `<li><a href="/file/${esc(id)}/${esc(f.name)}" target="_blank" rel="noopener">${esc(f.path || f.name)}</a>${
    m.uncommitted.includes(f.name) ? ` <span class="dim">uncommitted,</span>` : ""} ${when(f.mtime)}</li>`;
  let h = `<div class="top"><span>${glyph(st(m))} ${st(m)}${m.status ? ": " + MEANS[m.status] : ""}</span>${close}</div><h2>${esc(id)}</h2>`;
  if (m.unreadable) {
    h += `<p class="warn">module.toml cannot be read at the moment. ${esc(m.unreadable)}</p>${m.head_status ? `<p>Status on main: ${m.head_status}.</p>` : ""}${
      fields([["Roadmap", moduleItems(id)]])}
      <h3>Files</h3><ul class="plain">${m.files.map(file).join("")}</ul>`;
    return put("panel", h);
  }
  h += `<p class="ti">${m.title_html}</p>`;
  if (m.in_head === false) h += `<p class="warn">This module is not on main yet.</p>`;
  else if (m.head_status && m.head_status !== m.status) h += `<p class="warn">The status on main is still ${m.head_status}.</p>`;
  if (m.blocked_by.length) h += `<p class="warn">Waits for ${m.blocked_by.map(b => `${link(b.id)} (${b.status})`).join(", ")}.</p>`;
  const rows = [["Strand", esc(m.strand)], ["Kind", esc(m.kind)], ["Upstream", esc(m.rows.join(", "))], ["Prover", esc(m.prover)],
    ["Reviewer", esc(m.reviewer)], ["Review waived", m.review_waived && `on the strength of ${esc(m.review_waived)}`],
    ["Upstream review", esc(m.upstream_review)], ["Source", esc(m.source_files.join(", ")) + (m.source_commit ? ` at ${esc(m.source_commit)}` : "")],
    ["Roadmap", moduleItems(id)], ["Inputs not in Lean", m.lean_waits.map(b => link(b.id)).join(", ")],
    ["Used by", m.used_by.map(u => link(u)).join(", ")]];
  h += fields(rows);
  h += `<h3>Files</h3><ul class="plain">${m.files.map(file).join("")}</ul>${m.lean_module && !m.files.some(f => f.name === "lean") ? `<p class="note">${esc(m.lean_module)} is not on main yet.</p>` : ""}`;
  h += `<h3>${m.outputs.length === 1 ? "Statement" : "Statements"}</h3><p class="note">${raw ? "LaTeX source." : "Converted from LaTeX by simple substitution. The source decides."}
    <button class="text" data-k="raw" data-raw>${raw ? "Show converted" : "Show LaTeX source"}</button></p>`;
  h += m.outputs.map(o => `<div class="out"><b>${esc(o.name)}</b>${tex(o)}${details(`${id}/t/${o.name}`, o.lean ? "Lean type of " + esc(o.lean) : "Planned Lean type", `<pre>${esc(o.type)}</pre>`)}</div>`).join("");
  const ins = k => m.inputs.filter(i => i.kind === k), parts = [];
  if (ins("module").length) parts.push(`<h3>Inputs from modules</h3>` + ins("module").map(i => {
    const [d, o] = i.ref.split("."), dep = byId[d], out = dep?.outputs?.find(x => x.name === o);
    return details(`${id}/i/${i.ref}`, `${dep ? glyph(st(dep)) + " " : ""}${esc(i.ref)} <span class="dim">(${dep ? st(dep) : "missing"})</span>`,
      (out ? tex(out) : `<p class="dim">No such output.</p>`) + (dep ? `<a href="#m=${esc(d)}">Open ${esc(d)}</a>` : ""));
  }).join(""));
  for (const [kind, title, table] of [["definition", "Definitions used", D.definitions], ["truth", "External results used", D.truths]])
    if (ins(kind).length) parts.push(`<h3>${title}</h3>` + ins(kind).map(i => {
      const e = table[i.ref];
      return details(`${id}/${kind}/${i.ref}`, e ? `${esc(kind === "definition" ? e.title : i.ref)}${kind === "truth" ? ` <span class="dim">(${esc(e.note)})</span>` : ""}`
        : `${esc(i.ref)} <span class="dim">(not found)</span>`,
        e ? `${kind === "truth" ? `<p class="note">${esc(e.title)}</p>` : ""}${tex(e)}${e.lean ? `<pre>${esc(e.lean)}</pre>` : ""}` : "");
    }).join(""));
  h += parts.join("");
  if (m.notes) h += `<h3>Notes</h3>${details(`${id}/notes`, "Show notes of the interface", `<pre>${esc(m.notes.trim())}</pre>`)}`;
  put("panel", h);
}
let panelFor = "";
function navigate() {
  hideTip();
  const id = cur(), target = (id || selectedItem()) ? location.hash : "";
  if (!D) return;
  panel(); roadmap(); strands(); graph(); modules();
  if (target && target !== panelFor) { $("panel").scrollTop = 0; $("panel").focus({preventScroll: true}); }
  if (id && target !== panelFor) {        // bring its box into the part of the graph that the panel leaves free
    const at = G?.at[id], g = $("graph"), free = g.clientWidth - (innerWidth < 2100 && innerWidth > 640 ? 490 : 0);
    if (at && (at.x < g.scrollLeft || at.x + at.w > g.scrollLeft + free)) g.scrollLeft = at.x + at.w / 2 - free / 2;
  }
  panelFor = target;
}
function closePanel() {
  const id = cur(), item = selectedItem();
  history.pushState(null, "", location.pathname + location.search);
  navigate();
  const origin = item ? `#roadmap a[href="${CSS.escape(itemHash(item))}"]` : `#modules a.id[href="#m=${id}"]`;
  document.querySelector(origin)?.focus({preventScroll: true});
}

// tooltip ---------------------------------------------------------------------------------
function tip(html, e) {
  const t = $("tip"); t.innerHTML = html; t.hidden = false;
  const r = t.getBoundingClientRect();
  t.style.left = Math.max(6, Math.min(e.clientX + 14, innerWidth - r.width - 6)) + "px";
  t.style.top = (e.clientY + 18 + r.height > innerHeight ? e.clientY - r.height - 10 : e.clientY + 18) + "px";
}
function hideTip() { $("tip").hidden = true; $("cross")?.setAttribute("visibility", "hidden"); }
document.addEventListener("pointerover", e => { const t = e.target.closest?.("[data-tip]"); if (t) tip(esc(t.dataset.tip), e); });
document.addEventListener("pointerout", e => { if (e.target.closest?.("[data-tip], svg.chart")) hideTip(); });

// events ------------------------------------------------------------------------------------
function refilter() { strands(); filters(); history_(); graph(); modules(); }
document.addEventListener("toggle", e => { const k = e.target.dataset?.d; if (k) opened[e.target.open ? "add" : "delete"](k); }, true);
document.addEventListener("click", e => {
  const b = e.target.closest("button, a, summary, .m[data-id]");
  if (!b) return;
  if (b.matches(".m")) { if (!String(getSelection())) location.hash = "m=" + b.dataset.id; return; }
  if (b.dataset.more) { opened.has(b.dataset.more) ? opened.delete(b.dataset.more) : opened.add(b.dataset.more); progress(); }
  else if (b.dataset.unfold) { opened.add(b.dataset.unfold); modules(); }
  else if (b.dataset.strand != null) { F.strand = b.dataset.strand; refilter(); }
  else if (b.dataset.raw != null) { raw = !raw; panel(); }
  else if (b.dataset.close != null) closePanel();
});
$("f-status").addEventListener("change", e => { F.status = e.target.value; refilter(); });
$("f-blocked").addEventListener("change", e => { F.blocked = e.target.checked; refilter(); });
$("f-text").addEventListener("input", e => { F.text = e.target.value.trim().toLowerCase(); refilter(); });
document.addEventListener("keydown", e => { if (e.key === "Escape" && (cur() || selectedItem())) closePanel(); });
addEventListener("hashchange", navigate);
addEventListener("popstate", navigate);
let width = 0;
new ResizeObserver(() => { const w = $("history").clientWidth; if (D && w !== width) { width = w; history_(); } }).observe($("history"));

const system = matchMedia("(prefers-color-scheme: dark)"), saved = () => { try { return localStorage.getItem("theme") || ""; } catch { return ""; } };
function theme() { document.documentElement.dataset.theme = saved() || (system.matches ? "dark" : "light"); $("theme").value = saved(); }
$("theme").addEventListener("change", e => { try { localStorage.setItem("theme", e.target.value); } catch { /* not kept */ } theme(); });
system.addEventListener("change", theme);
theme();

// refresh --------------------------------------------------------------------------------------
function freshness() {
  const age = lastOk ? (Date.now() - lastOk) / 1000 : null, late = age != null && age > LATE;
  $("fresh").textContent = age == null ? (failure ? "No data" : "Loading") : `Updated ${ago(age)}`;
  document.body.classList.toggle("stale", !!(age != null && (late || tries > 1)));
  let h = "";
  if (failure && (tries > 1 || age == null)) h += `<p class="bad">The dashboard server does not answer (${esc(failure)}). ${
    age == null ? "Nothing has been loaded." : `Everything below is from ${clock(D.generated_at, true)}.`}</p>`;
  else if (late) h += `<p class="bad">This page has not been refreshed since ${clock(D.generated_at, true)}.</p>`;
  const bad = D ? D.sources.filter(s => s.error) : [];
  if (bad.length) h += `<p>Could not be read: ${bad.map(s => `${esc(s.name)} since ${clock(s.since)} (${esc(s.error)})`).join("; ")}.</p>`;
  put("alerts", h);
}
async function refresh() {
  if (inflight) return;
  inflight = true;
  const stop = new AbortController(), timer = setTimeout(() => stop.abort(), 25000);
  try {
    const r = await fetch("/api/state", {signal: stop.signal, cache: "no-store"});
    if (!r.ok) throw new Error((await r.text()).trim() || r.status);
    const d = await r.json();
    D = d; skew = Date.now() / 1000 - d.generated_at; lastOk = Date.now(); failure = ""; tries = 0;
    byId = Object.fromEntries((d.modules || []).map(m => [m.id, m]));
    const items = d.roadmap?.items || [];
    itemsById = new Map(items.map(i => [i.id, i]));
    itemsByModule = new Map();
    for (const i of items) for (const m of i.resolved_modules) {
      if (!itemsByModule.has(m.id)) itemsByModule.set(m.id, []);
      itemsByModule.get(m.id).push(i.id);
    }
    if (F.strand && !d.strands.some(s => s.id === F.strand)) F.strand = "";
    for (const f of [roadmap, strands, progress, filters, history_, quota, graph, modules, register, panel]) f();
    if (!panelFor && (cur() || selectedItem())) navigate();
  } catch (e) {
    tries++;
    failure = e.name === "AbortError" ? "no answer within 25 s" : e.message;
  } finally { clearTimeout(timer); inflight = false; }
  freshness(); ticks();
}
const ticks = () => document.querySelectorAll("time[data-t]").forEach(t => {
  const s = ago(now() - t.dataset.t); if (t.textContent !== s) t.textContent = s; });
setInterval(refresh, REFRESH * 1000);
setInterval(() => { freshness(); ticks(); }, 1000);
document.addEventListener("visibilitychange", () => { if (!document.hidden && Date.now() - lastOk > REFRESH * 1000) refresh(); });
refresh();
