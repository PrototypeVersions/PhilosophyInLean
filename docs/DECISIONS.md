# Decisions

A log of decisions with lasting consequences. Newest last. "Pending" items need the editor.

| # | Date | Decision | Why |
|---|---|---|---|
| D1 | 2026-12-10 | Static site on GitHub Pages, built by CI; no server, accounts or database. | Cheap, permanent, auditable; the public build is itself a credibility argument. |
| D2 | 2026-12-10 | Core Lean 4 only (no Mathlib); toolchain pinned in `lean-toolchain`. | Fast CI; files open directly in Lean's web editor. Revisit for probability/social-choice entries. |
| D3 | 2026-12-10 | Premise usage is read from the proof term (lambda binders) and classical logic from Lean's axiom report (`collectAxioms`). | Lean reports these facts itself, so they don't depend on what the author says. |
| D4 | 2026-12-10 | The strict build fails if prose disagrees with Lean's audit. | The site's core promise: nothing claimed that Lean doesn't back. |
| D5 | 2026-12-10 | One page per argument (`/<id>/`), content in JSON separate from code. | Citable URLs, search engines, scales to hundreds of entries; non-programmers can edit prose. |
| D6 | 2026-12-10 | Lab verdicts: entailed (a Lean proof uses only active premises), possible (a Lean model satisfies them), else **open**. | Never guess; open cases invite contributions. |
| D7 | 2026-12-10 | Every premise gets a countermodel where feasible; artificial models are labelled as such. | Shows each premise does work. |
| D8 | 2026-12-11 | Shared thesis registry (`content/theses.json`); premises reference thesis ids. | Enables cross-argument links and Your commitments. |
| D9 | 2026-12-11 | "Readings" are implemented as alternative premises plus named lab presets (e.g. Tennant's restriction, McKay–Johnson). | Reuses the checked machinery; rival readings sit side by side. |
| D10 | 2026-12-11 | This repo is canonical. GPT's `PrototypeVersions/Philosophy_in_Lean` is read-only; port its Myers' paradox and restricted-Fitch work with credit, then archive it. | One codebase; keep the best of both prototypes. |
| D11 | 2026-12-11 | Lead public messaging with Lean, not AI; disclose AI assistance plainly on every entry; separate human fidelity review. | Target audience (and Leiter) is skeptical of AI-written scholarship. |
| D12 | 2026-12-10 | Code MIT, entry text CC BY 4.0. **Pending editor confirmation.** | Permissive and citable. |
| D13 | — | Site name. **Pending**: "Philosophy in Lean" (current) vs "The Philosophy Lab" (GPT's) vs something like "Argument Atlas". | Decide before public release. |
| D14 | — | Contribution backend without GitHub accounts. **Pending**: Google Form vs serverless endpoint filing GitHub issues. | Philosophers shouldn't need GitHub. |
