# 🧠 The proof-term trace

**Revision 5 of this page, 26 December 2026.** The Lean file ran on 21 December 2026 with Lean v4.34.0-rc2 on OpenAI's Navier–Stokes release (every file that the main theorems' file imports; the trace took 2 minutes 13 seconds) and on the small test project in this folder. On 22 December 2026 GitHub's own machines ran the test project and gave the kept output line for line. From 24 to 26 December 2026 they compiled seven released proofs and read their proof terms (runs 2, 3 and 4 of the workflow).

## 📌 What it does

Lean keeps, for every theorem it has accepted, the proof term its kernel checked. The Lean file of this kit reads those terms for a released proof and prints:

1. every declaration of the release whose checked term holds one of the 74 rules that give a value to an operation that cannot be done, whether the proof wrote the rule by name or a tactic applied it unnamed;
2. the chain from the release's main theorems down to each such declaration, through the proof terms;
3. the totals, rule by rule.

A chain it prints is Lean's own record: each step is a constant that stands in the checked term of the step before.

## 🗂️ The files

| File or folder | What it is |
|---|---|
| `proof_term_trace_body.lean` | The Lean file. Put `import Lean` and the release's import lines above it, set `TRACE_ROOTS` (the first names of the release's own modules, separated by commas) and `TRACE_MAINS` (the full names of the main theorems, separated by commas), and run `lake env lean` on the result. |
| `../.github/workflows/proof-term-trace.yml` | The recipe for GitHub's machines. For each release in its list it fetches the release at the counted commit, tries the trace on the test project with that release's own version of Lean, compiles the release, and runs the trace. Its list: the community repository of the Riemann proof, at its versions of 16 and 21 December 2026; OpenAI's Navier–Stokes proof, its Euler proof and its proof on the smooth Poincaré conjecture in dimension four; the Navier–Stokes proof of Alpöge and Buckmaster; and the exotic four-sphere of Levent Alpöge. A run reads the whole list, or the releases named in its field *only*. |
| `../.github/workflows/proof-term-trace-in-stages.yml` | The recipe for a release that takes longer to compile than the six hours GitHub gives one job. It compiles in stages, one after another, each going on from the files that the last one saved, and then runs the same trace. Its list: the exotic four-sphere of Levent Alpöge (6,421 files) and OpenAI's proof on the Birch and Swinnerton-Dyer conjecture (14,695 files). Written on 26 December 2026; its first run is still to come. |
| `recorded/` | What Lean printed, kept as files. The run of 21 December 2026 on OpenAI's Navier–Stokes proof stands here; the runs on GitHub's machines stand in the folder of the next row. |
| `recorded/by-githubs-machines/` | What Lean printed on GitHub's machines, one folder for each run of the workflow, written there by the run itself. |
| `scripts/`, `reports/` | The program that sets Lean's record beside the counted division lines, release by release, and what it printed: revision 1 for four proofs, revision 2 for the seven of 26 December 2026. Beside it stand the program that counts what Lean warned of while it compiled each proof, and the program that counts the declarations in which the rule stands and no line of the code names it. |
| `questions_asked_of_lean/` | Two small files that ask Lean how it ties a written name and what a checked term holds, with what Lean v4.34.0-rc2 printed. |
| `stand_in_project/` | A small Lean project made to test the trace: lemmas that use the division rule in a rewrite, as a term, in a list given to the simplifier, and through the simplifier's own rule set, plus one lemma that lists the rule and leaves it unused. The trace found the first four and left out the fifth, and Lean's own build printed its warning for the unused one. |

## ▶️ To run it on GitHub

Fork this repository, open the *Actions* tab, choose *proof-term-trace* and press *Run workflow*. Each release's result appears in the run's log, as a file of the run named `trace-<release>`, and in this repository under `recorded/by-githubs-machines/`, where the run writes it when it ends.

## ▶️ To run it by hand, where Lean and the release's compiled files are present

```
{ echo "import Lean"; echo "import NavierStokes.ComparatorSolution"; cat proof_term_trace_body.lean; } > trace.lean
TRACE_ROOTS=NavierStokes TRACE_MAINS=NavierStokes.Comparator.navier_stokes_breakdown_R3,NavierStokes.Comparator.navier_stokes_breakdown_periodic lake env lean trace.lean
```

## 🧾 What a term does and does not record

A `have` whose result is never used still puts its lemma into the term (asked of Lean v4.37.0-rc2 on 21 December 2026). A tactic written after `<;>` is not run when no goal is left, and its lemma is then absent. A rule that the simplifier applies as a step true by definition leaves no constant in the term; none of the division rules is of that kind in a field or in the real numbers.

Copyright © 2026 Grimm Oracular Δαίμων. Licensed under the MIT License. Written by Claude Fable 5.2 (21 and 24 December 2026) and Claude Opus 5.6 (22 and 26 December 2026) via claude.ai, under the author's direction; the first Lean file, of 16 December 2026, was by Claude Opus 5.5.
