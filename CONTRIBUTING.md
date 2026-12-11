# Contributing to Philosophy in Lean

Thank you for helping. There are four ways in, and only one of them needs Lean.

| Contribution | How | Lean needed? |
|---|---|---|
| Challenge a premise, step, countermodel or translation choice | [Challenge form](../../issues/new?template=challenge.yml) | No |
| Propose an argument to formalize | [Proposal form](../../issues/new?template=propose.yml) | No |
| Settle a premise combination the lab marks *open* | [Open-case form](../../issues/new?template=countermodel.yml) | Optional |
| Add or correct a formalization | Pull request | Yes |

## How review works

1. **Checked by Lean (automatic).** Every pull request runs CI: all proofs must compile, nothing may be left as `sorry`, and the build fails if any page's prose disagrees with what Lean reports.
2. **Technical review.** A Lean reviewer checks that each theorem states what the page says it states.
3. **Fidelity review.** A philosopher checks that the formalization is a fair reading of the source, and that every interpretive decision is listed under *translation choices*. The entry's `review.status` records this.

Disagreements about interpretation are settled by adding a **rival formalization** alongside the original, not by edit wars.

## Credit

Entries credit the argument's original author, whoever reconstructed and formalized it, and anyone whose objection or countermodel changed the page.

## Writing a formalization

An entry is two files:

* `PhilosophyInLean/<Name>.lean`: the formalization.
* `content/<id>.json`: the plain-English page.

### Lean house style

* **Premises are `def`s with docstrings.** The docstring starts with the premise's label and name in bold, e.g. `**P1 · Knowability.**`.
* **Theorems take premises as named hypotheses before the colon**, e.g. `theorem paradox (M : Frame) (kp : Knowability M) ... : False`. The audit reads off which hypotheses the proof term uses, so this matters.
* **Prefer constructive proofs.** If a step needs classical logic, isolate it in its own theorem so the axiom report shows exactly where it enters.
* **Give every premise a countermodel**: a theorem whose statement is a conjunction of premises (and negated premises) that hold (fail) in a concrete model.
* **List every declaration the page mentions** in the file's `audited` list, and add the file to `PhilosophyInLean.lean`.
* Core Lean only for now (no Mathlib), so CI stays fast.

### The content file

See `content/fitch.json` for a complete example. The fields the build checks against Lean:

* each claim's `uses` (premise ids) and `classical` (true/false);
* each model's `satisfies`, `violates` and (for entries with a lab target) `target`.

Run locally:

```sh
lake build                              # check every proof
lake env lean scripts/ExportAudit.lean  # write site/data/audit.json
python3 scripts/build_site.py --strict  # build _site/, failing on any disagreement
```

Without `audit.json`, `python3 scripts/build_site.py` builds an unchecked preview.
