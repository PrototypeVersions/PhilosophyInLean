// Philosophy in Lean: prediction prompt and premise lab.
// Every verdict comes from Lean-checked material embedded in the page:
//   "entailed"  — a Lean proof uses only premises that are switched on;
//   "possible"  — a Lean-checked model satisfies every premise that is switched on;
//   "open"      — neither exists yet.
(() => {
  const dataEl = document.getElementById("entry-data");
  if (!dataEl) return;
  const data = JSON.parse(dataEl.textContent);
  const byId = Object.fromEntries(data.premises.map((p) => [p.id, p]));
  const claims = Object.fromEntries(data.claims.map((c) => [c.id, c]));
  const ids = data.premises.map((p) => p.id);
  const lab = data.lab;

  const h = (tag, attrs = {}, ...kids) => {
    const n = document.createElement(tag);
    for (const [k, v] of Object.entries(attrs)) {
      if (k === "class") n.className = v;
      else if (k === "html") n.innerHTML = v;
      else n.setAttribute(k, v);
    }
    for (const k of kids) n.append(k);
    return n;
  };
  const tag = (id) => (byId[id].name.includes(byId[id].label) ? byId[id].name : `${byId[id].label} ${byId[id].name}`);
  const chip = (id, cls = "chip") => h("span", { class: cls, title: byId[id].name }, tag(id));

  // ---- prediction -------------------------------------------------------
  const resp = document.querySelector(".predict .response");
  const choiceBtns = [...document.querySelectorAll(".predict .choice")];
  const showPrediction = (i) => {
    choiceBtns.forEach((b) => b.setAttribute("aria-pressed", String(+b.dataset.choice === i)));
    resp.replaceChildren(
      h("p", {}, data.prediction[i]),
      h("a", { href: "#argument" }, "Read the argument ↓")
    );
    resp.hidden = false;
  };
  choiceBtns.forEach((b) => {
    b.setAttribute("aria-pressed", "false");
    b.addEventListener("click", () => {
      const i = +b.dataset.choice;
      showPrediction(i);
      try { localStorage.setItem(`pil-prediction-${data.id}`, String(i)); } catch (e) { /* storage unavailable */ }
    });
  });
  try {
    const saved = localStorage.getItem(`pil-prediction-${data.id}`);
    if (saved !== null && data.prediction[+saved]) showPrediction(+saved);
  } catch (e) { /* storage unavailable */ }

  // ---- lab ----------------------------------------------------------------
  const box = document.querySelector(".lab-premises");
  const out = document.querySelector(".lab-result");
  if (!box || !out || !lab) return;

  let active = new Set(lab.default_on);
  const readHash = () => {
    const m = location.hash.match(/on=([^&]*)/);
    if (!m) return false;
    active = new Set(decodeURIComponent(m[1]).split(",").filter((x) => byId[x]));
    return true;
  };
  const writeHash = () => {
    const on = ids.filter((x) => active.has(x)).join(",");
    history.replaceState(null, "", `#lab&on=${on}`);
  };

  const grouped = data.premises.some((p) => p.group);
  let lastGroup = null;
  const toggles = {};
  for (const p of data.premises) {
    const g = p.group || "main";
    if (grouped && g !== lastGroup) {
      box.append(h("p", { class: "lab-group" }, g === "main" ? "The argument’s premises" : "Alternatives"));
      lastGroup = g;
    }
    const t = h("button", { class: "toggle", type: "button", "aria-pressed": "true" },
      h("span", { class: "tl" }, p.label), h("span", { class: "tn" }, p.name), h("span", { class: "sw", "aria-hidden": "true" }));
    t.addEventListener("click", () => {
      active.has(p.id) ? active.delete(p.id) : active.add(p.id);
      writeHash();
      render();
    });
    toggles[p.id] = t;
    box.append(t);
  }

  // Named positions ("readings"): presets that switch on a known set of premises.
  const presetBox = document.querySelector(".lab-presets");
  const presetBtns = [];
  const presetNote = h("p", { class: "preset-note" });
  if (presetBox && (lab.presets || []).length) {
    presetBox.append(h("span", { class: "meta-label" }, "Try a known position"));
    for (const pr of lab.presets) {
      const b = h("button", { class: "preset", type: "button", "aria-pressed": "false" }, pr.label);
      b.addEventListener("click", () => {
        active = new Set(pr.on);
        writeHash();
        render();
      });
      presetBtns.push([b, pr]);
      presetBox.append(b);
    }
    presetBox.append(presetNote);
  }
  const sameSet = (xs) => xs.length === active.size && xs.every((x) => active.has(x));

  const subset = (xs) => xs.every((x) => active.has(x));

  const verdict = () => {
    const ent = (lab.entailing || []).map((id) => claims[id]).filter((c) => c && subset(c.uses));
    if (ent.length) return { kind: "entailed", claim: ent[0] };
    const off = ids.filter((x) => !active.has(x));
    const ms = data.models.filter(
      (m) => [...active].every((x) => m.satisfies.includes(x)) && (!lab.target || m.target)
    );
    if (ms.length) {
      const best = ms.find((m) => off.includes(m.drops)) || ms[0];
      return { kind: "possible", model: best };
    }
    return { kind: "open" };
  };

  const render = () => {
    for (const id of ids) toggles[id].setAttribute("aria-pressed", String(active.has(id)));
    let current = null;
    for (const [b, pr] of presetBtns) {
      const on = sameSet(pr.on);
      b.setAttribute("aria-pressed", String(on));
      if (on) current = pr;
    }
    presetNote.textContent = current ? current.note : "";
    const v = verdict();
    out.className = `lab-result is-${v.kind}`;
    const kids = [h("p", { class: `verdict verdict-${v.kind}` }, lab.labels[v.kind])];

    if (v.kind === "entailed") {
      const d = h("div", { class: "lab-detail" });
      d.append("Lean’s proof uses only premises that are still on: ");
      v.claim.uses.forEach((u) => d.append(chip(u)));
      d.append(h("br"), h("a", { href: "#findings" }, v.claim.headline.replace(/\*/g, "")));
      kids.push(d);
    } else if (v.kind === "possible") {
      const m = v.model;
      const d = h("div", { class: "lab-detail" });
      d.append("Countermodel: ", h("a", { href: `#model-${m.id}` }, h("strong", {}, m.title)), ". ");
      d.append(lab.target
        ? `Every premise still on holds there, and ${lab.target_label}.`
        : "Every premise still on holds there.");
      if (m.violates.length) {
        d.append(h("br"), "Fails there: ");
        m.violates.forEach((u) => d.append(chip(u, "chip chip-no")));
      }
      kids.push(d);
    } else {
      const d = h("div", { class: "lab-detail" });
      d.append("Nobody has supplied a proof or a countermodel for exactly this combination. ",
        h("a", { href: data.propose_url }, "Send one →"));
      kids.push(d);
    }

    const list = h("ul", { class: "lab-follow" });
    list.append(h("li", {}, h("span", { class: "meta-label" }, "Results that still follow")));
    for (const c of data.claims.filter((c) => !c.minor)) {
      const on = subset(c.uses);
      list.append(h("li", { class: on ? "on" : "off" },
        h("span", { class: "mark" }, on ? "✓" : "–"),
        h("span", {}, c.headline.replace(/\*/g, ""))));
    }
    kids.push(list);
    out.replaceChildren(...kids);
  };

  document.getElementById("lab-reset")?.addEventListener("click", () => {
    active = new Set(lab.default_on);
    writeHash();
    render();
  });
  document.getElementById("lab-share")?.addEventListener("click", async () => {
    writeHash();
    const note = document.querySelector(".lab-copied");
    try {
      await navigator.clipboard.writeText(location.href);
      note.textContent = "Link copied";
    } catch (e) {
      note.textContent = location.href;
    }
    note.hidden = false;
    setTimeout(() => { note.hidden = true; }, 4000);
  });

  window.addEventListener("hashchange", () => { if (readHash()) render(); });
  if (readHash()) document.getElementById("lab").scrollIntoView();
  render();
})();
