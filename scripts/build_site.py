#!/usr/bin/env python3
"""Build the Philosophy in Lean site.

Reads content/*.json (the prose) and site/data/audit.json (what Lean reports, written
by scripts/ExportAudit.lean) and writes static pages to _site/.

--strict  fail unless every claim in the prose matches Lean's audit: which premises
          each proof uses, whether it uses classical logic, and which premises each
          countermodel satisfies or violates. CI always runs in strict mode.

Standard library only.
"""
import argparse
import html
import json
import re
import shutil
import sys
import urllib.parse
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONTENT = ROOT / "content"
AUDIT = ROOT / "site" / "data" / "audit.json"
ASSETS = ROOT / "site" / "assets"
OUT = ROOT / "_site"

REPO = "https://github.com/PrototypeVersions/PhilosophyInLean"
RAW = "https://raw.githubusercontent.com/PrototypeVersions/PhilosophyInLean/main/"
WEB_EDITOR = "https://live.lean-lang.org/#url="
SITE_URL = "https://prototypeversions.github.io/PhilosophyInLean/"
EDITOR = ("Blake A. Myers", "https://sites.google.com/view/blake-a-myers/home")
YEAR = "2026"


def esc(s):
    return html.escape(s or "", quote=True)


def md(s):
    """Tiny inline markup: **bold**, *italic*, `code`, [text](url)."""
    s = esc(s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"\*([^*]+)\*", r"<em>\1</em>", s)
    s = re.sub(r"\[([^\]]+)\]\((https?://[^)\s]+)\)", r'<a href="\2">\1</a>', s)
    return s


def short(name):
    return name.rsplit(".", 1)[-1] if name else ""


def strip_ns(s):
    return re.sub(r"PhilosophyInLean\.\w+\.", "", s or "")


# --------------------------------------------------------------------------- audit


class Audit:
    def __init__(self, path):
        self.present = path.exists()
        self.decls, self.lean_version = {}, None
        if self.present:
            data = json.loads(path.read_text())
            self.lean_version = data.get("lean_version")
            self.decls = {d["name"]: d for d in data["declarations"]}

    def get(self, name):
        return self.decls.get(name)


def resolve(entry, audit, errors, report):
    """Attach Lean-derived facts to an entry; record any disagreement with the prose."""
    eid = entry["id"]
    prem_by_lean = {p["lean"]: p["id"] for p in entry["premises"]}
    target = entry.get("lab", {}).get("target")

    def need(name, what):
        d = audit.get(name)
        if audit.present and d is None:
            errors.append(f"[{eid}] {what} {name} is not in Lean's audit")
        return d

    for p in entry["premises"]:
        d = need(p["lean"], "premise")
        p["lean_statement"] = strip_ns(d["statement"]) if d else None
    if target:
        need(target, "lab target")

    for c in entry["claims"]:
        d = need(c["lean"], "claim")
        c["verified"] = False
        if not d:
            continue
        used = []
        for h in d.get("hypotheses", []):
            pid = prem_by_lean.get(h.get("head"))
            if pid and h.get("used") is not False:
                used.append(pid)
        classical = "Classical.choice" in d.get("axioms", [])
        c["lean_statement"] = strip_ns(d.get("statement"))
        c["axioms"] = d.get("axioms", [])
        if sorted(used) != sorted(c["uses"]):
            errors.append(f"[{eid}] claim {c['id']}: prose says it uses {sorted(c['uses'])}, Lean says {sorted(used)}")
        if classical != c["classical"]:
            errors.append(f"[{eid}] claim {c['id']}: prose says classical={c['classical']}, Lean says {classical}")
        c["uses"], c["classical"], c["verified"] = used, classical, True
        report.append(f"  {eid}.{c['id']:<14} uses {', '.join(used) or '-':<40} classical={'yes' if classical else 'no'}")

    lg = entry.get("logic")
    if lg:
        for row in lg["rows"]:
            d = need(row["lean"], "logic row")
            row["verified"] = bool(d)
            if d:
                invalid = d.get("statement", "").lstrip().startswith("¬")
                if invalid == row["lp"]:
                    errors.append(f"[{eid}] logic row {row['form'][:40]!r}: prose says LP-valid={row['lp']}, Lean's statement says {not invalid}")
                report.append(f"  {eid}.logic {'valid  ' if not invalid else 'INVALID'} in LP: {row['form'][:60]}")
        for k in ("after_lean", "classical_lean"):
            if lg.get(k):
                need(lg[k], "logic reference")

    for m in entry["models"]:
        names = [m["lean"]] + m.get("also", [])
        m["verified"] = False
        ds = [need(n, "model") for n in names]
        if not all(ds):
            continue
        sat, vio, tgt = set(), set(), False
        for d in ds:
            for cj in d.get("conjuncts", []):
                head = cj.get("head")
                if head == target and not cj.get("negated"):
                    tgt = True
                elif head in prem_by_lean:
                    (vio if cj.get("negated") else sat).add(prem_by_lean[head])
        if sat != set(m["satisfies"]) or vio != set(m.get("violates", [])) or tgt != bool(m.get("target")):
            errors.append(
                f"[{eid}] model {m['id']}: prose says holds={sorted(m['satisfies'])} fails={sorted(m.get('violates', []))}"
                f" target={bool(m.get('target'))}; Lean says holds={sorted(sat)} fails={sorted(vio)} target={tgt}")
        m["satisfies"], m["violates"], m["target"], m["verified"] = sorted(sat), sorted(vio), tgt, True
        report.append(f"  {eid}.{m['id']:<14} holds {', '.join(sorted(sat)):<40} fails {', '.join(sorted(vio)) or '-'}")


# --------------------------------------------------------------------------- pages


def issue_link(template, title, **fields):
    q = {"template": template, "title": title}
    q.update(fields)
    return f"{REPO}/issues/new?" + urllib.parse.urlencode(q)


def layout(title, body, *, depth, desc, active="", version=None):
    up = "../" * depth
    nav = [("Arguments", f"{up}#entries", "args"), ("Your commitments", f"{up}commitments/", "commit"),
           ("How it works", f"{up}how-it-works/", "how"), ("Contribute", f"{up}contribute/", "contrib")]
    nav_html = "".join(
        f'<a href="{h}"{" aria-current=\"page\"" if k == active else ""}>{t}</a>' for t, h, k in nav)
    checked = f"Checked with Lean {esc(version)}" if version else "Preview build: not checked by Lean"
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<meta name="description" content="{esc(desc)}">
<meta property="og:title" content="{esc(title)}">
<meta property="og:description" content="{esc(desc)}">
<meta property="og:type" content="website">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Source+Serif+4:ital,opsz,wght@0,8..60,400;0,8..60,600;0,8..60,700;1,8..60,400&family=IBM+Plex+Sans:wght@400;500;600&family=IBM+Plex+Mono:wght@400;500&display=swap" rel="stylesheet">
<link rel="stylesheet" href="{up}assets/style.css">
</head>
<body>
<header class="site-head">
  <div class="site-head-inner">
    <a class="brand" href="{up or './'}"><span class="brand-mark" aria-hidden="true">⊢</span> Philosophy in Lean</a>
    <nav class="site-nav">{nav_html}<a href="{REPO}">GitHub</a></nav>
  </div>
</header>
{body}
<footer class="site-foot">
  <div class="site-foot-inner">
    <p><strong>Philosophy in Lean</strong> · Edited by <a href="{EDITOR[1]}">{EDITOR[0]}</a> · <a href="{REPO}">Source on GitHub</a></p>
    <p>{checked}. Text CC BY 4.0; code MIT.</p>
  </div>
</footer>
</body>
</html>
"""


def chips(ids, premises, cls=""):
    by = {p["id"]: p for p in premises}
    out = []
    for i in ids:
        p = by.get(i)
        if p:
            text = p["name"] if p["label"] in p["name"] else f'{p["label"]} {p["name"]}'
            out.append(f'<span class="chip {cls}" title="{esc(p["name"])}">{esc(text)}</span>')
    return "".join(out) or '<span class="chip chip-none">none</span>'


def web_editor_url(entry):
    return WEB_EDITOR + urllib.parse.quote(RAW + entry["lean_file"], safe="")


def lean_link(entry, name):
    return f'<a class="lean-ref" href="{REPO}/blob/main/{entry["lean_file"]}">{esc(short(name))}</a>'


def render_entry(entry, audit):
    eid, prem = entry["id"], entry["premises"]
    by = {p["id"]: p for p in prem}
    objs = entry.get("objections", [])
    obj_on = {}
    for o in objs:
        obj_on.setdefault(o["on"], []).append(o)

    def obj_link(key):
        lst = obj_on.get(key, [])
        if not lst:
            return ""
        n = len(lst)
        return f'<a class="obj-count" href="#objection-{lst[0]["id"]}">{n} objection{"s" if n > 1 else ""} ↓</a>'

    def target_label(key):
        kind, _, ref = key.partition(":")
        if kind == "premise":
            return f'{by[ref]["label"]} {by[ref]["name"]}'
        if kind == "claim":
            return next(md(c["headline"]) for c in entry["claims"] if c["id"] == ref)
        if kind == "choice":
            return "Translation choice: " + next(md(c["title"]) for c in entry["choices"] if c["id"] == ref)
        return esc(key)
    version = audit.lean_version
    status = (f'<li class="st st-ok">Every result checked by Lean {esc(version)}</li>' if audit.present
              else '<li class="st st-warn">Preview: not yet checked by Lean</li>')
    review = entry.get("review", {}).get("status", "pending")
    status += (f'<li class="st st-pending">Fidelity review: {esc(review)}</li>')

    # prediction
    pred = entry["prediction"]
    pred_btns = "".join(
        f'<button class="choice" data-choice="{i}" type="button">{esc(o["label"])}</button>'
        for i, o in enumerate(pred["options"]))

    # premises
    def premise_li(p):
        lean = (f'<details class="plean"><summary>Lean statement</summary><pre><code>{esc(p["lean_statement"])}</code></pre></details>'
                if p.get("lean_statement") else "")
        ch = issue_link("challenge.yml", f"[{eid}] Challenge: {p['label']} {p['name']}", entry=eid,
                        target=f"Premise {p['label']}: {p['name']}")
        return (f'<li class="premise" id="premise-{p["id"]}"><span class="plabel">{esc(p["label"])}</span>'
                f'<div class="pbody"><p class="pname">{esc(p["name"])}</p><p class="ptext">{md(p["text"])}</p>'
                f'<p class="pformal"><code>{esc(p["formal"])}</code></p>{lean}{obj_link("premise:" + p["id"])}</div>'
                f'<a class="challenge" href="{ch}" title="Disagree with how this premise is stated or formalized?">Challenge</a></li>')

    main_p = [p for p in prem if p.get("group") != "alternative"]
    alt_p = [p for p in prem if p.get("group") == "alternative"]
    premises_html = '<ol class="premises">' + "".join(premise_li(p) for p in main_p) + "</ol>"
    if alt_p:
        premises_html += (f'<p class="premise-note">{md(entry.get("premise_note", ""))}</p>'
                          '<ol class="premises premises-alt">' + "".join(premise_li(p) for p in alt_p) + "</ol>")
    concl = entry["conclusion"]
    premises_html += (f'<div class="conclusion"><span class="plabel">∴</span><p>{md(concl["text"])}'
                      f' <code>{esc(concl["formal"])}</code></p></div>')

    # steps
    steps = []
    for s in entry["steps"]:
        uses = chips(s["uses"], prem) if s["uses"] else ""
        lean = f'<span class="step-lean">Lean: {lean_link(entry, s["lean"])}</span>' if s.get("lean") else ""
        steps.append(f'<li><p>{md(s["text"])}</p><div class="step-meta">{uses}{lean}</div></li>')

    # findings
    def claim_card(c):
        classical = ('<span class="flag flag-classical">Uses classical logic</span>' if c["classical"]
                     else '<span class="flag flag-constructive">No classical logic</span>')
        verified = '<span class="flag flag-ok">✓ Lean-checked</span>' if c.get("verified") else '<span class="flag flag-warn">unchecked preview</span>'
        stmt = (f'<details class="plean"><summary>Lean statement</summary><pre><code>{esc(c["lean_statement"])}</code></pre></details>'
                if c.get("lean_statement") else "")
        return (f'<article class="finding"><h3>{md(c["headline"])}</h3><p>{md(c["text"])}</p>'
                f'<div class="finding-meta"><span class="meta-label">Premises used</span>{chips(c["uses"], prem)}</div>'
                f'<div class="finding-flags">{verified}{classical}<span class="flag">Lean: {lean_link(entry, c["lean"])}</span>{obj_link("claim:" + c["id"])}</div>{stmt}</article>')

    major = [c for c in entry["claims"] if not c.get("minor")]
    minor = [c for c in entry["claims"] if c.get("minor")]
    findings = "".join(claim_card(c) for c in major)
    if minor:
        findings += ('<div class="minor"><h3>Other routes Lean checks</h3><ul>' + "".join(
            f'<li>{md(c["headline"])} <span class="minor-uses">{chips(c["uses"], prem)}</span> {lean_link(entry, c["lean"])}</li>'
            for c in minor) + "</ul></div>")

    # models
    tl = entry["lab"].get("target_label")

    def model_card(m):
        holds = chips(m["satisfies"], prem, "chip-yes")
        fails = chips(m.get("violates", []), prem, "chip-no") if m.get("violates") else ""
        tgt = f'<span class="chip chip-yes">{esc(tl)}</span>' if (tl and m.get("target")) else ""
        verified = '<span class="flag flag-ok">✓ Lean-checked</span>' if m.get("verified") else '<span class="flag flag-warn">unchecked preview</span>'
        drop = by.get(m.get("drops"), {})
        return (f'<article class="model" id="model-{m["id"]}"><p class="model-drop">Drops {esc(drop.get("label", ""))} {esc(drop.get("name", ""))}</p>'
                f'<h3>{md(m["title"])}</h3><p>{md(m["text"])}</p>'
                f'<div class="model-row"><span class="meta-label">Holds</span>{holds}{tgt}</div>'
                + (f'<div class="model-row"><span class="meta-label">Fails</span>{fails}</div>' if fails else "")
                + f'<div class="finding-flags">{verified}<span class="flag">Lean: {lean_link(entry, m["lean"])}</span></div></article>')

    models = "".join(model_card(m) for m in entry["models"])

    # translation choices
    choices = "".join(
        f'<li><h3>{md(c["title"])}</h3><p>{md(c["text"])}</p>{obj_link("choice:" + c["id"])}'
        f'<a class="challenge" href="{issue_link("challenge.yml", f"[{eid}] Challenge: {c["title"]}", entry=eid, target="Translation choice: " + c["title"])}">Challenge this choice</a></li>'
        for c in entry["choices"])

    sources = "".join(
        f'<li>{md(s["text"])}' + (f' <a href="{esc(s["url"])}">Link</a>' if s.get("url") else "") + "</li>"
        for s in entry["sources"])

    url = f"{SITE_URL}{eid}/"
    cite = (f'Myers, B. A. (ed.) ({YEAR}). “{esc(entry["title"])}.” <em>Philosophy in Lean</em>. '
            f'<a href="{url}">{url}</a>' + (f' (checked with Lean {esc(version)}).' if version else "."))

    lab_data = {
        "id": eid,
        "title": entry["title"],
        "premises": [{"id": p["id"], "label": p["label"], "name": p["name"], "group": p.get("group"),
                      "thesis": p.get("thesis")} for p in prem],
        "claims": [{"id": c["id"], "headline": c["headline"], "uses": c["uses"], "classical": c["classical"],
                    "minor": bool(c.get("minor")), "verified": c.get("verified", False)} for c in entry["claims"]],
        "models": [{"id": m["id"], "title": m["title"], "satisfies": m["satisfies"], "violates": m.get("violates", []),
                    "target": bool(m.get("target")), "drops": m.get("drops"), "verified": m.get("verified", False)}
                   for m in entry["models"]],
        "lab": entry["lab"],
        "prediction": [o["response"] for o in pred["options"]],
        "propose_url": issue_link("countermodel.yml", f"[{eid}] Proof or countermodel for a premise set", entry=eid),
    }

    entry["_lab_data"] = lab_data
    lg = entry.get("logic")
    logic_html = ""
    if lg:
        rows = "".join(
            f'<tr class="{"ok" if r["lp"] else "fails"}"><td>{md(r["form"])}<span class="logic-where">{md(r["where"])}</span></td>'
            f'<td class="lv">valid</td><td class="lv">{"valid" if r["lp"] else "<strong>invalid</strong>"}'
            f'{" <span class=check>✓ Lean</span>" if r.get("verified") else ""}<br>{lean_link(entry, r["lean"])}</td></tr>'
            for r in lg["rows"])
        logic_html = (f'<section class="wrap" id="logic"><h2>{md(lg["title"])}</h2><p>{md(lg["intro"])}</p>'
                      f'<div class="logic-wrap"><table class="logic"><thead><tr><th>Inference form</th><th>Classical</th><th>LP</th></tr></thead>'
                      f'<tbody>{rows}</tbody></table></div><p>{md(lg["after"])}</p>'
                      f'<p class="muted-note">Lean: {lean_link(entry, lg["after_lean"])} (counter-valuation) · {lean_link(entry, lg["classical_lean"])} (classical disjunctive syllogism). '
                      f'Classical validity of the other forms is standard.</p></section>')
    add_obj = issue_link("challenge.yml", f"[{eid}] Objection: ", entry=eid, target="(premise, step, result or choice)")
    if objs:
        cards = "".join(
            f'<article class="objection" id="objection-{esc(o["id"])}"><p class="obj-on">On {target_label(o["on"])}</p>'
            f'<h3>{md(o["title"])}</h3><p>{md(o["text"])}</p><p class="obj-source">{md(o["source"])}</p></article>'
            for o in objs)
        objections_html = (f'<section class="wrap" id="objections"><h2>Objections</h2>'
                           f'<p>Objections from the literature, each attached to the premise, result or translation choice it targets. '
                           f'A strong objection can become a rival reading in the lab.</p><div class="objections">{cards}</div>'
                           f'<p><a class="btn" href="{add_obj}">Add an objection</a></p></section>')
    else:
        objections_html = (f'<section class="wrap" id="objections"><h2>Objections</h2><p>None recorded yet. '
                           f'<a href="{add_obj}">Add the first</a>.</p></section>')
    body = f"""
<main class="entry">
<header class="entry-head wrap">
  <p class="kicker">{esc(entry["kicker"])}</p>
  <h1>{esc(entry["title"])}</h1>
  <p class="dek">{md(entry["dek"])}</p>
  {f'<p class="entry-note">{md(entry["note"])}</p>' if entry.get("note") else ""}
  <ul class="status">{status}</ul>
  <nav class="toc" aria-label="On this page"><a href="#argument">Argument</a><a href="#steps">Step by step</a><a href="#lab">Lab</a><a href="#findings">Findings</a>{'<a href="#logic">Switch the logic</a>' if entry.get("logic") else ""}<a href="#models">Countermodels</a><a href="#objections">Objections</a><a href="#choices">Translation choices</a><a href="#sources">Sources</a></nav>
</header>

<section class="predict wrap" id="predict">
  <p class="eyebrow">Before you read, make a prediction</p>
  <p class="question">{md(pred["question"])}</p>
  <div class="choices" role="group" aria-label="Your answer">{pred_btns}</div>
  <div class="response" aria-live="polite" hidden></div>
</section>

<section class="wrap" id="argument">
  <h2>The argument</h2>
  {"".join(f"<p>{md(p)}</p>" for p in entry["intro"])}
  {premises_html}
</section>

<section class="wrap" id="steps">
  <h2>Step by step</h2>
  <ol class="steps">{"".join(steps)}</ol>
</section>

<section class="lab-band" id="lab">
  <div class="wrap-wide">
    <p class="eyebrow">The lab</p>
    <h2>Switch premises off and see what survives</h2>
    <p class="lab-q">{md(entry["lab"]["question"])}</p>
    <div class="lab-presets" aria-label="Known positions"></div>
    <div class="lab-grid">
      <div class="lab-premises" role="group" aria-label="Premises"></div>
      <div class="lab-result" aria-live="polite"></div>
    </div>
    <div class="lab-actions">
      <button type="button" class="btn" id="lab-share">Copy link to this version</button>
      <button type="button" class="btn btn-quiet" id="lab-reset">Reset</button>
      <span class="lab-copied" hidden>Link copied</span>
    </div>
    <p class="lab-how">How verdicts are decided: <strong>No</strong> means Lean has a proof that uses only the premises still switched on. <strong>Yes</strong> means Lean has checked a model where every premise still on holds. <strong>Open</strong> means neither exists yet. Nothing in the lab is guessed.</p>
    <noscript><p class="lab-how">The lab needs JavaScript. The countermodels below give the same information.</p></noscript>
  </div>
</section>

<section class="wrap" id="findings">
  <h2>What Lean found</h2>
  <div class="findings">{findings}</div>
</section>

{logic_html}
<section class="wrap" id="models">
  <h2>Countermodels</h2>
  <p>Each model is a small structure that Lean has checked: every premise listed under <em>Holds</em> is true in it, and every premise under <em>Fails</em> is false. Together they show that each premise does real work.</p>
  <div class="models">{models}</div>
</section>

{objections_html}
<section class="wrap" id="choices">
  <h2>Translation choices</h2>
  <p>Formalizing an argument means settling things the prose leaves open. These are the choices this formalization makes. If you think one is wrong, challenge it; a rival formalization can sit alongside this one.</p>
  <ul class="tchoices">{choices}</ul>
</section>

<section class="wrap" id="lean">
  <h2>The Lean</h2>
  <p>The full source is <a href="{REPO}/blob/main/{entry["lean_file"]}">{esc(entry["lean_file"])}</a>. Lean’s kernel rechecks every proof whenever the site is rebuilt, and the build fails if any statement on this page disagrees with what Lean reports.</p>
  <p><a class="btn" href="{web_editor_url(entry)}">Open the proofs in Lean’s web editor</a> <span class="muted-note">Runs in your browser. Nothing to install; change a premise and see what breaks.</span></p>
</section>

<section class="wrap" id="sources">
  <h2>Sources</h2>
  <ul class="sources">{sources}</ul>
</section>

<section class="wrap" id="cite">
  <h2>Cite this entry</h2>
  <p class="cite">{cite}</p>
  <p class="credits">Formalization drafted with AI assistance (Claude, Anthropic) and checked by Lean. Fidelity review: {esc(review)}. Corrections and rival formalizations are welcome; see <a href="../contribute/">Contribute</a>.</p>
</section>
</main>
<script type="application/json" id="entry-data">{json.dumps(lab_data, ensure_ascii=False).replace("</", "<\\/")}</script>
<script src="../assets/lab.js" defer></script>
"""
    return layout(f"{entry['title']} · Philosophy in Lean", body, depth=1, desc=entry["dek"], version=version)


def render_home(entries, audit):
    cards = []
    for e in entries:
        n_models = len(e["models"])
        n_claims = len([c for c in e["claims"] if not c.get("minor")])
        cards.append(f"""<a class="card" href="{e["id"]}/">
  <p class="kicker">{esc(e["kicker"])}</p>
  <h3>{esc(e["title"])}</h3>
  <p class="card-dek">{md(e["dek"])}</p>
  <p class="card-finding">{md(e["card_finding"])}</p>
  <p class="card-stats">{len([p for p in e["premises"] if p.get("group") != "alternative"])} premises · {n_claims} results · {n_models} countermodels</p>
  <span class="card-cta">Open the argument →</span>
</a>""")
    first = entries[0]
    body = f"""
<main>
<header class="hero">
  <div class="wrap-wide">
    <p class="eyebrow">Philosophy in Lean</p>
    <h1>Famous arguments, taken apart and checked by machine.</h1>
    <p class="lede">Each entry states a classic argument in plain English, formalizes it in the <a href="https://lean-lang.org/">Lean</a> proof assistant, and lets you switch premises off to see what survives. Every claim on this site that something follows, or doesn’t, is backed by a proof or a countermodel that Lean has checked.</p>
    <div class="hero-q">
      <p class="eyebrow">Start with a question</p>
      <p class="question">{md(first["prediction"]["question"])}</p>
      <a class="btn btn-primary" href="{first["id"]}/#predict">Answer it →</a>
    </div>
  </div>
</header>

<section class="wrap-wide" id="entries">
  <h2>The arguments</h2>
  <div class="cards">{"".join(cards)}</div>
  <p class="planned"><strong>In preparation:</strong> Grim’s Cantorian argument against omniscience · Curry’s paradox · the Knower paradox · Gödel’s ontological argument. <a href="contribute/">Propose an argument</a>.</p>
</section>

<section class="wrap-wide" id="commit-teaser">
  <a class="feature" href="commitments/">
    <p class="eyebrow">Your commitments</p>
    <h2>Can you hold your views together?</h2>
    <p>Tick the theses you accept across debates. The site checks them against every argument here, shows any conflict with the Lean-checked proof behind it, and lists the Lean-checked ways out.</p>
    <span class="card-cta">Check your commitments →</span>
  </a>
</section>

<section class="wrap" id="what">
  <h2>What an audit tells you</h2>
  <ol class="qs">
    <li><strong>Does the conclusion follow?</strong> Lean checks every step. Nothing is waved through, and hidden premises have to be stated.</li>
    <li><strong>Which premises does the proof actually use?</strong> Read off the proof itself, not from the author’s say-so. A premise that does no work shows up as unused.</li>
    <li><strong>Does it need classical logic?</strong> Lean’s axiom report shows whether a proof uses classical reasoning, such as double-negation elimination. That matters for intuitionists and anti-realists.</li>
    <li><strong>Is each premise needed?</strong> For each premise, a countermodel where the others hold and the conclusion fails, checked by Lean.</li>
    <li><strong>Where could a reader reasonably disagree?</strong> Every place where the formalization had to interpret the prose is listed as a translation choice, open to challenge.</li>
  </ol>
</section>

<section class="wrap" id="limits">
  <h2>What it can’t tell you</h2>
  <p>Lean can’t tell you whether a premise is true. It also can’t tell you whether a formalization is faithful to what an author meant; that judgment is philosophical, and it belongs to readers. The site is built to make that judgment easier, not to replace it: every interpretive decision is written down, and every one can be challenged.</p>
</section>
</main>
"""
    return layout("Philosophy in Lean: famous arguments, checked by machine", body, depth=0,
                  desc="Classic philosophical arguments in plain English, formalized and checked in the Lean proof assistant. Switch premises off and see what survives.",
                  active="args", version=audit.lean_version)


def render_how(audit):
    body = f"""
<main class="wrap prose">
<p class="eyebrow">How it works</p>
<h1>From prose to proof, and back</h1>
<p class="lede">Every entry is built in the same way, and every step below is visible in the <a href="{REPO}">public repository</a>.</p>

<h2>1. State the argument</h2>
<p>We restate the argument as numbered premises and a conclusion, in plain English, with sources. Steps the original leaves implicit are written out.</p>

<h2>2. Formalize it</h2>
<p>Each premise becomes a definition in <a href="https://lean-lang.org/">Lean 4</a>, a proof assistant whose small trusted kernel checks every inference. Each result is a theorem that takes the premises as explicit hypotheses. Where the prose admits more than one reading, we pick one and record the choice under <em>Translation choices</em>.</p>

<h2>3. Prove it, and audit the proof</h2>
<p>Once Lean accepts a proof, a script asks Lean three questions about it:</p>
<ul>
<li><strong>Which premises does the proof use?</strong> We read this from the proof term itself. If a premise never appears in it, the proof doesn’t need that premise.</li>
<li><strong>Does it use classical logic?</strong> Lean reports every axiom a proof depends on (the same information as <code>#print axioms</code>). If <code>Classical.choice</code> appears, the proof reasons classically somewhere.</li>
<li><strong>What does each countermodel satisfy?</strong> For a countermodel, we read off which premises Lean has verified hold in it, and which fail.</li>
</ul>

<h2>4. Build the page, and refuse to disagree with Lean</h2>
<p>The prose on each page says which premises each result uses, whether it is classical, and what each model satisfies. The build compares those statements with Lean’s answers and fails if they differ. A page can’t claim a premise is idle, or a model works, unless Lean agrees.</p>

<h2>5. The lab</h2>
<p>When you switch premises off, the verdict comes from the same checked material:</p>
<ul>
<li><strong>No</strong>: some Lean proof uses only premises that are still switched on.</li>
<li><strong>Yes</strong>: some Lean-checked model makes every premise still switched on true.</li>
<li><strong>Open</strong>: neither exists yet. Open combinations are invitations: send us a proof or a countermodel.</li>
</ul>

<h2>6. Review for fidelity</h2>
<p>Lean guarantees that the logic is right. It can’t guarantee that a formalization captures what an author meant. Each entry therefore shows a separate <em>fidelity review</em> status, which records whether a philosopher has checked that the formal statements match the text. Challenges to a translation choice stay attached to the entry, and a well-supported alternative reading becomes a rival formalization alongside the original.</p>

<h2>On AI assistance</h2>
<p>Formalizations on this site are drafted with the help of an AI model (Claude, by Anthropic). That is exactly why the design doesn’t ask you to trust the drafting: Lean checks every proof, the build checks every claim against Lean, and fidelity is reviewed by people. Each entry’s credits say who did what.</p>

<h2>Limits</h2>
<p>Lean’s own logic is classical higher-order logic with dependent types. Arguments in non-classical logics can be studied by building a model of the logic inside Lean, which takes more work. Inductive, abductive and probabilistic arguments are mostly out of scope for now. And a formalization is an interpretation: the site makes interpretations explicit and comparable, but it can’t make them uncontroversial.</p>
</main>
"""
    return layout("How it works · Philosophy in Lean", body, depth=1, desc="How Philosophy in Lean formalizes, checks and audits philosophical arguments.",
                  active="how", version=audit.lean_version)


def render_contribute(audit):
    body = f"""
<main class="wrap prose">
<p class="eyebrow">Contribute</p>
<h1>Bring an argument, an objection, or a countermodel</h1>
<p class="lede">You don’t need to know Lean to make the most valuable contribution: a precise objection to a step or to a translation choice.</p>

<div class="ways">
  <a class="way" href="{issue_link('challenge.yml', 'Challenge: ')}"><h3>Challenge a step</h3><p>Point to a premise, an inference or a translation choice you think is wrong, and say why. Challenges stay attached to the entry, and a strong one can become a rival formalization.</p><span class="card-cta">Open a challenge →</span></a>
  <a class="way" href="{issue_link('propose.yml', 'Proposal: ')}"><h3>Propose an argument</h3><p>Give us the argument in prose: its source, its premises, its conclusion, and the step you most want tested. An editor will scope a formalization.</p><span class="card-cta">Propose an argument →</span></a>
  <a class="way" href="{issue_link('countermodel.yml', 'Proof or countermodel: ')}"><h3>Settle an open case</h3><p>The lab marks some premise combinations as <em>open</em>. Send a derivation or a countermodel, in prose or in Lean, and we’ll check it.</p><span class="card-cta">Send a proof or model →</span></a>
  <a class="way" href="{REPO}/blob/main/CONTRIBUTING.md"><h3>Submit a formalization</h3><p>If you write Lean, open a pull request. The build checks every proof and rejects any prose that disagrees with Lean’s audit.</p><span class="card-cta">Read the guide →</span></a>
</div>

<h2>How submissions are reviewed</h2>
<ol>
<li><strong>Checked by Lean.</strong> Automatic, on every pull request: every proof compiles, nothing is left unfinished, and the prose agrees with Lean’s audit.</li>
<li><strong>Technical review.</strong> A Lean reviewer checks that each theorem states what the page says it states.</li>
<li><strong>Fidelity review.</strong> A philosopher checks that the formalization is a fair reading of the source, and that every interpretive decision is listed.</li>
</ol>
<p>Contributors are credited by name on the entry: the original author of the argument, whoever reconstructed it, and anyone who supplied an objection or a countermodel that changed the page.</p>
</main>
"""
    return layout("Contribute · Philosophy in Lean", body, depth=1, desc="Propose arguments, challenge formalizations, and settle open cases.",
                  active="contrib", version=audit.lean_version)


def render_commitments(entries, theses, audit):
    data = {"theses": theses, "entries": [e["_lab_data"] for e in entries]}
    areas = []
    for t in theses:
        if t["area"] not in areas:
            areas.append(t["area"])
    groups = []
    for a in areas:
        items = "".join(
            f'<label class="thesis"><input type="checkbox" value="{esc(t["id"])}"><span><strong>{esc(t["name"])}</strong>'
            f'<span class="thesis-stmt">{md(t["statement"])}</span></span></label>'
            for t in theses if t["area"] == a)
        groups.append(f'<fieldset class="thesis-group"><legend>{esc(a)}</legend>{items}</fieldset>')
    body = f"""
<main class="wrap-wide commit-page">
<header class="commit-head">
  <p class="eyebrow">Your commitments</p>
  <h1>Can you hold these together?</h1>
  <p class="lede">Tick the theses you accept. The site checks them against every argument in the atlas and reports any conflict, with the Lean-checked proof behind it and the Lean-checked ways out. Your selection stays in this browser; the link below shares it.</p>
</header>
<div class="commit-grid">
  <form class="commit-theses" aria-label="Theses">{"".join(groups)}</form>
  <section class="commit-results" aria-live="polite"></section>
</div>
<div class="lab-actions">
  <button type="button" class="btn" id="commit-share">Copy link to these commitments</button>
  <button type="button" class="btn btn-quiet" id="commit-clear">Clear</button>
  <span class="lab-copied" hidden>Link copied</span>
</div>
<p class="lab-how">How this works: each argument’s Lean results say which sets of theses are inconsistent (a proof that uses only theses you hold) and which are consistent (a Lean-checked model where they all hold). Nothing here is guessed; where the atlas has neither, it says so. The atlas is small for now, so silence means only that no argument here connects your theses yet.</p>
</main>
<script type="application/json" id="commit-data">{json.dumps(data, ensure_ascii=False).replace("</", "<\\/")}</script>
<script src="../assets/commitments.js" defer></script>
"""
    return layout("Your commitments · Philosophy in Lean", body, depth=1,
                  desc="Tick the philosophical theses you accept and see which arguments put them in conflict, with Lean-checked proofs and ways out.",
                  active="commit", version=audit.lean_version)


# --------------------------------------------------------------------------- main


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict", action="store_true", help="fail if the prose disagrees with Lean")
    args = ap.parse_args()

    audit = Audit(AUDIT)
    if args.strict and not audit.present:
        sys.exit("strict build needs site/data/audit.json (run: lake env lean scripts/ExportAudit.lean)")

    theses = json.loads((CONTENT / "theses.json").read_text())["theses"]
    thesis_ids = {t["id"] for t in theses}
    entries = sorted((d for d in (json.loads(p.read_text()) for p in CONTENT.glob("*.json")) if "premises" in d),
                     key=lambda e: e.get("order", 99))
    errors, report = [], []
    for e in entries:
        for p in e["premises"]:
            if p.get("thesis") and p["thesis"] not in thesis_ids:
                errors.append(f"[{e['id']}] premise {p['id']} has unknown thesis {p.get('thesis')!r}")
        tt = e.get("lab", {}).get("target_thesis")
        if tt and tt not in thesis_ids:
            errors.append(f"[{e['id']}] lab target_thesis {tt!r} is not in theses.json")
        valid = ({f"premise:{q['id']}" for q in e["premises"]} | {f"claim:{c['id']}" for c in e["claims"]}
                 | {f"choice:{c['id']}" for c in e["choices"]})
        for o in e.get("objections", []):
            if o["on"] not in valid:
                errors.append(f"[{e['id']}] objection {o['id']} targets unknown {o['on']!r}")
        for pr in e.get("lab", {}).get("presets", []):
            bad = [x for x in pr["on"] if x not in {q["id"] for q in e["premises"]}]
            if bad:
                errors.append(f"[{e['id']}] preset {pr['id']} names unknown premises {bad}")
    for e in entries:
        resolve(e, audit, errors, report)

    if audit.present:
        print(f"Lean {audit.lean_version}: what each proof uses and each model satisfies")
        print("\n".join(report))
    if errors:
        print("\nThe prose disagrees with Lean:", file=sys.stderr)
        print("\n".join("  " + x for x in errors), file=sys.stderr)
        if args.strict:
            sys.exit(1)

    if OUT.exists():
        shutil.rmtree(OUT)
    (OUT / "assets").mkdir(parents=True)
    for f in ASSETS.iterdir():
        shutil.copy(f, OUT / "assets" / f.name)
    if audit.present:
        (OUT / "data").mkdir()
        shutil.copy(AUDIT, OUT / "data" / "audit.json")
    (OUT / ".nojekyll").write_text("")
    (OUT / "index.html").write_text(render_home(entries, audit))
    for e in entries:
        (OUT / e["id"]).mkdir()
        (OUT / e["id"] / "index.html").write_text(render_entry(e, audit))
    (OUT / "commitments").mkdir()
    (OUT / "commitments" / "index.html").write_text(render_commitments(entries, theses, audit))
    for slug, fn in (("how-it-works", render_how), ("contribute", render_contribute)):
        (OUT / slug).mkdir()
        (OUT / slug / "index.html").write_text(fn(audit))
    print(f"\nBuilt {len(entries)} entries into {OUT.relative_to(ROOT)}/"
          + ("" if audit.present else " (preview: no Lean audit found)"))


if __name__ == "__main__":
    main()
