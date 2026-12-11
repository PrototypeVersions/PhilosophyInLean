# AGENTS.md: orientation for AI assistants (and humans) working on this repo

Read this first. Then read `docs/ROADMAP.md` (where we're going and what's next),
`docs/DECISIONS.md` (why things are the way they are) and the latest entry in
`docs/LOG.md` (what happened last session and what is waiting on the editor).

## What this project is

**Philosophy in Lean** (working name) is a public scholarly website, an *argument atlas*.
Each philosophical argument gets a page that:

1. states it in plain English (numbered premises, conclusion, sources);
2. formalizes it in Lean 4 and reports, from Lean itself, which premises each proof
   uses and whether it uses classical logic;
3. gives a Lean-checked countermodel for each premise (showing it is needed);
4. lists every *translation choice* the formalization made, each open to challenge;
5. offers a **lab** where readers switch premises off, or pick a named position
   (a "reading"), and see what still follows.

Across entries, premises point to a shared registry of **theses**
(`content/theses.json`). The **Your commitments** page lets a reader tick theses they
hold and checks them against every Lean result in the atlas.

The aim is to complement the Stanford Encyclopedia of Philosophy rather than compete
with it: SEP supplies exposition, and this site supplies arguments as objects readers
can inspect, test and cite. The first audience is professional philosophers. The editor,
Blake A. Myers, plans to pitch a public release to Brian Leiter's blog (Leiter Reports)
once it meets the readiness criteria in `docs/ROADMAP.md`.

Live site: https://prototypeversions.github.io/PhilosophyInLean/

## Non-negotiable rules

* **The prose never claims what Lean doesn't report.** `scripts/build_site.py --strict`
  (run in CI) fails if a content file's `uses`, `classical`, `satisfies`, `violates` or
  `target` disagree with `site/data/audit.json`. Don't weaken this check; fix the
  prose or the proof.
* **No `sorry` or `admit`.** CI rejects them.
* **Readers never run code.** Everything a philosopher does (read, explore, use the lab,
  check commitments, contribute) happens on the website. Contributions must not require
  Lean, Python or (eventually) a GitHub account.
* **Core Lean only** (no Mathlib) until a decision says otherwise. This keeps CI fast
  and lets every file open in Lean's web editor (`live.lean-lang.org/#url=…`).
* **Honesty about AI.** Formalizations are drafted with AI assistance; each entry says
  so, and records a separate human *fidelity review* status. Never mark an entry as
  reviewed unless a named person reviewed it.
* **Don't overclaim attributions or literature.** Cite only sources you have verified.
  Soften claims you can't support (see the log for examples).
* **`PrototypeVersions/Philosophy_in_Lean` (GPT's earlier prototype) is read-only for
  us.** Port from it with credit; never push to it.

## Repository layout

```
PhilosophyInLean.lean           root module; `audited` = every declaration the site reports on
PhilosophyInLean/<Entry>.lean   one formalization per argument (core Lean only)
scripts/ExportAudit.lean        asks Lean about each audited declaration → site/data/audit.json
scripts/build_site.py           content + audit → static site in _site/ (stdlib Python)
content/<entry>.json            the plain-English page for each argument
content/theses.json             shared thesis registry (ids used by premises and commitments)
site/assets/                    style.css, lab.js (prediction, presets, lab), commitments.js
.github/workflows/site.yml      CI: lake build → export audit → strict build → deploy Pages
.github/ISSUE_TEMPLATE/         contribution forms (challenge, propose, settle open case)
docs/                           ROADMAP, DECISIONS, LOG (keep these current)
```

## How the pieces fit

```
Lean files --lake build--> proofs checked
     └─ ExportAudit.lean ──> audit.json: for each theorem, its hypotheses (with the
                             premise def at their head, and whether the proof term
                             uses them), its axioms, and, for countermodels, the
                             conjuncts it proves (negated = premise fails in the model)
content/*.json + audit.json --build_site.py --strict--> _site/ (fails on disagreement)
```

Lab and commitments verdicts are computed in the browser from that checked data:

* **entailed / conflict**: some claim listed in `lab.entailing` uses only premises
  that are switched on (or held);
* **possible / consistent**: some model satisfies every premise that is on (and the
  lab `target`, if the entry has one);
* **open**: neither. That is an honest gap, and an invitation for a contribution.

## Lean house style (see CONTRIBUTING.md for more)

* Each premise is a `def … : Prop` with a docstring starting `**<label> · <Name>.**`.
* Each theorem takes premises as **named hypotheses before the colon**, because the
  audit reads usage from the proof term's lambda binders.
* Countermodels are theorems whose statement is a conjunction of premise applications
  and negated premise applications on a concrete model (`abbrev` models work well).
* Isolate classical steps in their own theorem so the axiom report pinpoints them.
* Add every declaration the page mentions to the file's `audited` list.
* `decide` needs an explicit ascription when the goal is stated through model
  projections, e.g. `(by decide : ¬ (false = true)) h`.

## Content schema (content/<entry>.json), in brief

`id, order, title, kicker, dek, card_finding, lean_file, prediction{question, options[label,response]},
intro[], premises[{id,label,name,text,formal,lean,thesis,group?}], premise_note?, conclusion{text,formal},
steps[{text,uses[],lean?}], lab{question, default_on[], target (Lean name or null), target_label?,
target_thesis?, entailing[claim ids], labels{entailed,possible,open}, presets[{id,label,on[],note}]},
claims[{id,lean,headline,text,uses[],classical,minor?}], models[{id,lean,also?[],title,drops,text,
satisfies[],violates[],target?}], choices[{id,title,text}], sources[{text,url?}], review{status}`

Inline markup in text fields: `*italic*`, `**bold**`, `` `code` ``, `[text](https://…)`.

## Working environment notes (for Claude sessions in Anthropic's sandbox)

* The sandbox cannot download Lean (`release.lean-lang.org` is blocked), so proofs are
  checked by pushing and reading CI: `gh run list`, `gh run view <id> --log`.
  Artifact downloads are blocked too; `build_site.py` prints the audit summary into the
  CI log for that reason.
* Local preview: `python3 scripts/build_site.py` (no audit → "preview" badges), then
  serve `_site/` and screenshot with Playwright.
* GitHub Pages is deployed by the workflow (Pages source = GitHub Actions). If a deploy
  is ever missing, re-run with `gh workflow run site.yml --ref main`.

## At the end of every session

1. Append to `docs/LOG.md`: what changed, what's verified, what's next, and what
   **needs the editor**.
2. Update the queue in `docs/ROADMAP.md`.
3. Record any decision with lasting consequences in `docs/DECISIONS.md`.
