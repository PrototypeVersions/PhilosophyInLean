// Philosophy in Lean: "Your commitments".
// For every argument in the atlas, the reader's theses are mapped to that argument's
// premises and checked against its Lean-checked results:
//   conflict     — a Lean proof derives a contradiction (or the denial of a thesis the
//                  reader holds) from premises the reader holds;
//   consequence  — a Lean proof derives something notable from premises the reader holds;
//   consistent   — a Lean-checked model makes all the reader's relevant theses true;
//   open         — neither exists yet.
(() => {
  const data = JSON.parse(document.getElementById("commit-data").textContent);
  const thesisById = Object.fromEntries(data.theses.map((t) => [t.id, t]));
  const form = document.querySelector(".commit-theses");
  const out = document.querySelector(".commit-results");
  const boxes = [...form.querySelectorAll("input[type=checkbox]")];
  const key = "pil-commitments";

  const h = (tag, attrs = {}, ...kids) => {
    const n = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (k === "class") n.className = v;
      else n.setAttribute(k, v);
    }
    for (const k of kids) if (k !== null && k !== undefined) n.append(k);
    return n;
  };
  const clean = (s) => s.replace(/\*/g, "");

  const selected = () => new Set(boxes.filter((b) => b.checked).map((b) => b.value));
  const setSelected = (ids) => boxes.forEach((b) => { b.checked = ids.has(b.value); });
  const save = () => {
    const ids = [...selected()];
    history.replaceState(null, "", ids.length ? `#t=${ids.join(",")}` : location.pathname);
    try { localStorage.setItem(key, ids.join(",")); } catch (e) { /* storage unavailable */ }
  };

  function analyse(entry, T) {
    const byId = Object.fromEntries(entry.premises.map((p) => [p.id, p]));
    const A = new Set(entry.premises.filter((p) => T.has(p.thesis)).map((p) => p.id));
    const targetThesis = entry.lab.target_thesis || null;
    const targetHeld = targetThesis ? T.has(targetThesis) : false;
    if (A.size === 0) return null;
    const holds = (m, set) => [...set].every((x) => m.satisfies.includes(x)) && (!targetHeld || m.target);
    const claims = Object.fromEntries(entry.claims.map((c) => [c.id, c]));
    const ent = (entry.lab.entailing || []).map((id) => claims[id])
      .filter((c) => c && c.uses.every((u) => A.has(u)));
    const link = (set) => `../${entry.id}/#lab&on=${[...set].join(",")}`;
    if (ent.length) {
      const c = ent[0];
      const isConflict = !targetThesis || targetHeld;
      // ways out: drop one premise the proof uses, if a Lean-checked model then fits
      const outs = c.uses.map((u) => {
        const rest = new Set([...A].filter((x) => x !== u));
        const m = entry.models.find((mm) => holds(mm, rest));
        return m ? { drop: byId[u], model: m } : null;
      }).filter(Boolean);
      return { kind: isConflict ? "conflict" : "consequence", entry, A, claim: c, outs, link: link(A), byId, targetThesis };
    }
    const m = entry.models.find((mm) => holds(mm, A));
    if (m) return { kind: "consistent", entry, A, model: m, link: link(A), byId, targetHeld };
    return { kind: "open", entry, A, link: link(A), byId };
  }

  function card(r) {
    const thesisNames = [...r.A].map((id) => thesisById[r.byId[id].thesis]?.name || r.byId[id].name);
    const names = h("p", { class: "commit-uses" }, "Your theses here: " + thesisNames.join(" · "));
    const title = h("h3", {}, h("a", { href: `../${r.entry.id}/` }, r.entry.title));
    const kids = [title];
    if (r.kind === "conflict") {
      const what = r.targetThesis
        ? `These commitments entail that nobody has a choice about P, which contradicts “${thesisById[r.targetThesis].name}”.`
        : "These commitments are jointly inconsistent.";
      kids.push(h("p", { class: "verdict verdict-entailed" }, "Conflict"), h("p", {}, what),
        h("p", { class: "commit-proof" }, "Lean proof: ", clean(r.claim.headline)));
      if (r.outs.length) {
        const ul = h("ul", { class: "commit-outs" });
        for (const o of r.outs) ul.append(h("li", {}, "Give up ", h("strong", {}, o.drop.name),
          ": consistent, as Lean’s model ", h("em", {}, o.model.title), " shows."));
        kids.push(h("p", { class: "meta-label" }, "Lean-checked ways out"), ul);
      }
    } else if (r.kind === "consequence") {
      kids.push(h("p", { class: "verdict verdict-open" }, "Consequence"),
        h("p", {}, "These commitments entail that nobody has a choice about P. (Tick “We have choices” to see the conflict.)"),
        h("p", { class: "commit-proof" }, "Lean proof: ", clean(r.claim.headline)));
    } else if (r.kind === "consistent") {
      kids.push(h("p", { class: "verdict verdict-possible" }, "Consistent"),
        h("p", {}, "Lean has checked a model where all of these hold", r.targetHeld ? ", and someone has a choice about P" : "", ": ",
          h("em", {}, r.model.title), "."));
    } else {
      kids.push(h("p", { class: "verdict verdict-open" }, "Open"),
        h("p", {}, "No proof or countermodel for exactly this combination yet."));
    }
    kids.push(names, h("a", { class: "btn btn-small", href: r.link }, "Open in the lab →"));
    return h("article", { class: `commit-card is-${r.kind}` }, ...kids);
  }

  function render() {
    const T = selected();
    const results = data.entries.map((e) => analyse(e, T)).filter(Boolean);
    const order = { conflict: 0, consequence: 1, open: 2, consistent: 3 };
    results.sort((a, b) => order[a.kind] - order[b.kind]);
    const n = results.filter((r) => r.kind === "conflict").length;
    const head = T.size === 0
      ? h("p", { class: "commit-empty" }, "Tick a few theses to begin. Try Knowability, Factivity, Distribution and Non-omniscience.")
      : h("p", { class: "commit-summary" }, n
        ? `${n} conflict${n > 1 ? "s" : ""} among your ${T.size} commitments.`
        : `No conflicts found among your ${T.size} commitments.`);
    out.replaceChildren(head, ...results.map(card));
  }

  form.addEventListener("change", () => { save(); render(); });
  document.getElementById("commit-clear").addEventListener("click", () => { setSelected(new Set()); save(); render(); });
  document.getElementById("commit-share").addEventListener("click", async () => {
    save();
    const note = document.querySelector(".lab-copied");
    try { await navigator.clipboard.writeText(location.href); note.textContent = "Link copied"; }
    catch (e) { note.textContent = location.href; }
    note.hidden = false;
    setTimeout(() => { note.hidden = true; }, 4000);
  });

  const m = location.hash.match(/t=([^&]*)/);
  let initial = m ? decodeURIComponent(m[1]) : null;
  if (initial === null) { try { initial = localStorage.getItem(key); } catch (e) { initial = null; } }
  if (initial) setSelected(new Set(initial.split(",").filter((x) => thesisById[x])));
  render();
})();
