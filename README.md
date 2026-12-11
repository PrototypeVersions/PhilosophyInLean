# Philosophy in Lean

**Famous philosophical arguments, taken apart and checked by machine.**

Site: https://prototypeversions.github.io/PhilosophyInLean/

Each entry states a classic argument in plain English, formalizes it in the [Lean 4](https://lean-lang.org/) proof assistant, and lets readers switch premises off to see what survives. Every claim on the site that something follows, or doesn't, is backed by a proof or a countermodel that Lean has checked.

For each entry the site reports:

* whether the conclusion follows (Lean checks every step);
* **which premises each proof actually uses**, read from the proof term;
* **whether a proof uses classical logic**, from Lean's own axiom report;
* a **countermodel** for each premise, showing it is needed;
* every **translation choice** the formalization had to make, each open to challenge;
* named **readings** (known positions) to try in the lab, and a **Your commitments** page that checks a reader's views against every Lean result on the site.

## Entries

| Entry | Lean | Page |
|---|---|---|
| Fitch's paradox of knowability | [`Fitch.lean`](PhilosophyInLean/Fitch.lean) | [`content/fitch.json`](content/fitch.json) |
| Myers' paradox, with Priest's LP analysis | [`Myers.lean`](PhilosophyInLean/Myers.lean) | [`content/myers.json`](content/myers.json) |
| Van Inwagen's Consequence Argument | [`Consequence.lean`](PhilosophyInLean/Consequence.lean) | [`content/consequence.json`](content/consequence.json) |
| The Russell–Myhill paradox | [`RussellMyhill.lean`](PhilosophyInLean/RussellMyhill.lean) | [`content/russell-myhill.json`](content/russell-myhill.json) |

## How the build keeps the prose honest

```
PhilosophyInLean/*.lean  --lake build-->  checked proofs
        |
        +--scripts/ExportAudit.lean-->  site/data/audit.json   (premises used, axioms, model facts)
                                              |
content/*.json  --scripts/build_site.py --strict-->  _site/   (fails if prose ≠ Lean)
```

CI (`.github/workflows/site.yml`) runs all three steps on every push and pull request, and deploys `_site/` to GitHub Pages from `main`.

## For AI assistants and new collaborators

Start with [AGENTS.md](AGENTS.md), then [docs/ROADMAP.md](docs/ROADMAP.md), [docs/DECISIONS.md](docs/DECISIONS.md) and the latest entry in [docs/LOG.md](docs/LOG.md).

## Contributing

Challenges, proposals and countermodels are welcome, and none of them need Lean. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Credits and licence

Edited by [Blake A. Myers](https://sites.google.com/view/blake-a-myers/home). Formalizations are drafted with AI assistance (Claude, Anthropic), checked by Lean, and reviewed for fidelity by people; each entry records its review status.

Code is MIT-licensed (see `LICENSE`); the text of the entries is CC BY 4.0.
