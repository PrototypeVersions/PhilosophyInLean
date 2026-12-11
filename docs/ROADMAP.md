# Roadmap

## Vision

An **argument atlas**: the layer underneath the encyclopedias. Every argument is a map
(premises, conclusion, sources, objections attached to the exact step), and where Lean
can settle a question the map carries Lean-checked results. Maps share a vocabulary of
theses, so readers can follow one assumption across a literature and check whether
their own views hang together.

The model is not to rival the Stanford Encyclopedia of Philosophy but to link to it for
exposition and do the thing it can't: let readers test arguments.

### Depth tiers (breadth needn't wait for formalization)

| Tier | What it has |
|---|---|
| **Mapped** | Premises, conclusion, page-cited sources, objections attached to steps. No Lean. (Inductive, abductive and historical arguments.) |
| **Checked** | Lean verifies the derivation; premise audit and classical-logic report. |
| **Fully audited** | Plus a countermodel for every premise, rival readings as lab presets, translation choices. |

Every entry also carries a **fidelity review** status (pending / editor-reviewed /
specialist-reviewed by a named person).

### A "finished map" (for counting toward milestones)

Plain-English premises and conclusion; primary and secondary sources with page cites;
at least two sourced objections attached to specific steps; translation choices listed;
premises linked to theses in `content/theses.json`; review status recorded. For
Checked/Fully audited tiers, the Lean criteria above.

## Milestones

### M1: Working prototype (target: about 3–5 sessions)
- [x] Static site + CI that checks proofs and refuses prose that disagrees with Lean
- [x] Two fully audited entries (Fitch; Consequence Argument)
- [x] Lab with premise toggles, named positions (presets), shareable links
- [x] Shared thesis registry; **Your commitments** page
- [x] "Open in Lean's web editor" links (nothing to install)
- [x] Myers' paradox entry: classical derivation audited, Priest's LP analysis as a "switch the logic" table, one countermodel
- [ ] Contributions without a GitHub account (on-site form) **needs editor's choice of backend**
- [ ] Site search
- [x] Objections attached to specific premises, results and translation choices, displayed on the page
- [x] Third entry: Russell–Myhill paradox

### M2: Public release (Leiter-ready) (target: 12–18 further sessions)
Contents: 8–10 fully audited entries (tentative: Fitch, Consequence, Myers/Priest,
Russell–Myhill, Grim's Cantorian argument, Curry's paradox, the Knower paradox,
Gödel/Scott ontological argument), Your commitments across all, on-site contribution
forms, search, editorial-policy and AI-disclosure page, Zenodo DOI per release.

**Ready when:**
1. every entry passes the strict build;
2. ≥3 flagship entries have a named outside fidelity reviewer;
3. 3–5 philosophers new to the site each find "the step where I disagree" within ten minutes;
4. someone without GitHub has submitted an objection through the site;
5. one seminar or reading group has used a page.

Postponed past M2: accounts, private drafts, open-ended editing, Mathlib-dependent
entries (probability, social choice), graph visualizations, the Mapped tier at scale.

### M3: First 100 finished maps (target: 40–60 further sessions)
About 40% Fully audited; the rest Checked or Mapped. Bottlenecks: access to paywalled
sources (the editor supplies PDFs) and specialist review.

## Queue (next sessions, in order)

1. **Myers, deeper**: countermodels for P1–P4 and P6 (the scenario world without each condition);
   Priest's full modal-LP countermodel (a world where G ∧ M is both true and false) and his
   Stage-1 "everything is possible" model; a page on the family (Prior 1961, Kaplan 1995).
2. **On-site contribution form** (no GitHub account): either a Google Form (zero setup)
   or a small serverless endpoint that files GitHub issues. Blocked on: editor's choice.
3. **Search** across entries and theses (static index, client-side).
4. **Grim's Cantorian argument against omniscience** (links to Fitch via theses; shares the Cantorian core with Russell–Myhill, so factor out a common Cantor lemma).
5. **Curry's paradox** and **the Knower paradox** (links to Fitch: knowability/factivity).
6. **Gödel/Scott ontological argument** (credit Benzmüller et al.'s formalizations).
7. Editorial-policy page; release tagging + Zenodo DOI.
8. Syntactic version of Tennant's restriction (consistency of Kp) for Fitch.
9. Formalize Edgington's actuality-operator reading of knowability as a rival Fitch reading (objection already on the page).
10. **Editor's inbox**: one file format the editor can send (notes, PDFs, contributions) that a session turns into reviewed edits. Deferred at the editor's request.
