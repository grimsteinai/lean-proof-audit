# Lean proof audit

**Proofs announced as checked by a machine pass their checking program while they divide by zero. Each one that does so is invalid as released, until it is corrected.**

The checking program is Lean 4. Its library, Mathlib, holds the rule that a number divided by zero equals zero (`div_zero`), the rule that one over zero equals zero (`inv_zero`), and further rules that give a value where mathematics gives none. Division by zero cannot be done, so a proof that steps through one of these rules cannot get past that step as written.

This repository holds the programs that count those steps in publicly released proofs, the lines they found, the traces from the main theorems down to those lines, and the recipe by which GitHub's own machines repeat the last and strictest of the three checks. Anyone can run all of it again.

## 🔎 Check it yourself in one minute

OpenAI published its Navier–Stokes proof on 8 September 2026. These four commands fetch the version counted here and print every line that names one of the two rules:

```
git clone https://github.com/openai/NavierStokesAndEuler
cd NavierStokesAndEuler
git checkout f9e8bc5b38b6e212696e8a30e3e91517af887bbd
grep -rnwE 'div_zero|inv_zero' NavierStokes --include='*.lean'
```

Seven lines come back. On a phone, open them on GitHub:

| # | File and line | The line as OpenAI wrote it |
|---|---|---|
| 1 | [ActualInitialCoherence.lean, line 127](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/ActualInitialCoherence.lean#L127) | `simp only [GaugeStateCoherence.bandChartEquiv_apply, hR, mul_zero, zero_mul, BaseContextAssembly.slowCoordinates_apply, div_zero]` |
| 2 | [LeadingStress.lean, line 58](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/LeadingStress.lean#L58) | `simp only [hL, mul_zero, zero_mul, div_zero, add_zero, zero_add]` |
| 3 | [ShapeTransition.lean, line 830](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/ShapeTransition.lean#L830) | `simp only [separation, hP, mul_zero, zero_pow (by decide : 10 ≠ 0), div_zero]` |
| 4 | [SlowFirstOrderEdge.lean, line 66](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/SlowFirstOrderEdge.lean#L66) | `simp only [FlatCutoff.edge_zero, zero_pow (by norm_num : 6 ≠ 0), div_zero, zero_mul]` |
| 5 | [TorusInverse.lean, line 264](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/TorusInverse.lean#L264) | `simp only [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, norm_zero]` |
| 6 | [SmoothFamilyTorusInverse.lean, line 601](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/SmoothFamilyTorusInverse.lean#L601) | `simp only [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, zero_mul]` |
| 7 | [PhysicalSignedWave.lean, line 60](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PhysicalSignedWave.lean#L60) | `simp only [hb, mul_zero, div_zero]` |

## 🧠 Does the result rest on them? Lean's own record says yes

Lean keeps, for every theorem it accepts, the proof term its kernel checked. On 21 December 2026 Lean 4.34.0-rc2, the version OpenAI's release names, compiled every file that the main theorems' file imports, and a Lean program read those terms.

| What Lean's record holds | Count |
|---|---|
| Declarations of the proof (its named pieces) whose checked term holds `div_zero` or `inv_zero` | 51 |
| Of them, declarations that the two main theorems rest on | **45** |
| Of the seven lines above, lines whose lemma is among the 45 | **7** |

In the other declarations a tactic applied the rule without the proof naming it, so a search for the word cannot see them. Lean's shortest chain from the main theorem `navier_stokes_breakdown_R3` down to a use of `div_zero` is 12 steps long and ends in the lemma `context_angular_band`, which holds line 1 of the table above. Lean's printed output is in [`lean-trace/recorded/openai-navier-stokes`](lean-trace/recorded/openai-navier-stokes).

### 🖥️ Four releases, compiled on GitHub's own machines

On 24 December 2026 GitHub's machines compiled four releases with Lean, each at the commit counted here and with the version of Lean that the release itself names (run 2 of the workflow [`proof-term-trace`](.github/workflows/proof-term-trace.yml)). A Lean program then read the proof terms the checker had accepted. For OpenAI's Navier–Stokes proof Lean printed the same figures as on 21 December 2026.

| Release | Lean's version; main theorems found | Declarations whose checked term holds `div_zero` or `inv_zero` | Of them, declarations that the main theorems rest on | Division lines that stand in a declaration of the column before |
|---|---|---|---|---|
| OpenAI, Navier–Stokes blow-up | 4.34.0-rc2; 2 of 2 | 51 | **45** | **7** of 7 |
| OpenAI, Euler blow-up | 4.34.0-rc2; 2 of 2 | 16 | **13** | **8** of 11 |
| Levent Alpöge and Tristan Buckmaster, Navier–Stokes blow-up without a force | 4.33.1; 19 of 19 | 131 | **131** | **10** of 14 |
| Community repository of the Riemann proof | 4.37.0-rc2; 5 of 5 | 18 | **18** | **5** of 5 |

The last column counts the division lines of a release that stand in a declaration whose checked term holds one of the two rules and on which the main theorems rest. What Lean printed is in [`lean-trace/recorded/by-githubs-machines/run-2-20261225`](lean-trace/recorded/by-githubs-machines/run-2-20261225). The program [`set_leans_record_beside_the_counted_division_lines-r1-20261225.py`](lean-trace/scripts/set_leans_record_beside_the_counted_division_lines-r1-20261225.py) copies the figures from that output and ties each division line to its declaration by name; [what it printed](lean-trace/reports/set_leans_record_beside_the_counted_division_lines-r1-report-20261225.txt), line by line, is kept beside it.

## 📊 The releases counted

*Division lines* are lines of released code that name `div_zero` or `inv_zero`. *On a certain chain* counts those that a main theorem reaches through names that Lean ties to one lemma each, by steps the checker has to carry out, ending where the rule is applied. A line that only offers the rule to a tactic is left out of that column, and Lean's own record settles it. Where Lean has compiled the release, the column gives Lean's figure as well: the division lines that stand in a declaration whose checked term holds the rule and on which the main theorems rest.

| Who | Release | Division lines | On a certain chain from a main theorem |
|---|---|---|---|
| OpenAI | Navier–Stokes blow-up, 8 September 2026 | 7 | all 7, by Lean's own record |
| OpenAI | Euler blow-up, the same repository | 11 | 0 in the source trace; 8 by Lean's own record |
| OpenAI | Birch and Swinnerton-Dyer rank conjecture, 19 December 2026 | 32 in the files its theorem imports | 3 |
| Levent Alpöge and Tristan Buckmaster, with Anthropic's models | Navier–Stokes blow-up without a force, 20 November 2026 | 14 | 6 in the source trace; 10 by Lean's own record |
| Community repository of the Riemann proof | Newest version counted, 16 December 2026 | 5 | 0 in the source trace, and 1 line reached by certain links that offers the rule; 5 by Lean's own record |
| Anthropic | Refutation of the Exponential Time Hypothesis | 7 | 3 |
| Levent Alpöge, an anonymous colleague and Anthropic's models; edition by Andrew Sutherland | The proofs of the 41 statements, 15 projects | 636, each distinct file counted once | 547, a line counted once in each project that uses it |
| Google DeepMind | AlphaProof Nexus results | 2 | 0 |
| Google DeepMind | Formal Papers and PaperLib | 1,085 under any name space | a library, with no main theorem named |

For Google DeepMind's library two counts are kept apart. 1,085 lines of code hold one of the two names under any name space. The strict count, which leaves out a lemma of the library's own that carries the same name, a declaration, and a line where the text cannot say which rule is meant, gives 1,053; the program [`exact_name_counts_for_every_version-r1-20261210.py`](count/scripts/exact_name_counts_for_every_version-r1-20261210.py) states that sorting in its first lines.

Every release, every version and every kind of rule: [the two reports of the count](count/reports) and [one table of lines for each release](count/lines-by-release). The program [`check_the_front_page_counts_against_the_tables-r2-20261225.py`](count/scripts/check_the_front_page_counts_against_the_tables-r2-20261225.py) counts the figures of this page's tables again from those files; [what it printed](count/reports/check_the_front_page_counts_against_the_tables-r2-report-20261225.txt) is kept beside it.

## 🪜 Three kinds of evidence, kept apart

1. **The count of names** ([`count`](count)): which lines write a rule, with the file, the line number and the code.
2. **The trace through the source** ([`source-trace`](source-trace)): the chain of names from a main theorem down to such a line.
3. **Lean's own record** ([`lean-trace`](lean-trace)): the proof terms the checker accepted, read by Lean itself. This is the last word, and it also shows the rules that a tactic applied unnamed.

## 🗂️ What is here

| Folder | What it holds |
|---|---|
| [`count`](count) | The counting programs, the list of 74 rules, the reports, and one table of lines for each release |
| [`source-trace`](source-trace) | The program that follows the names, its report for each release, and one summary for each release |
| [`lean-trace`](lean-trace) | The Lean program that reads the proof terms, a small project that tests it, and what Lean printed |
| [`.github/workflows`](.github/workflows) | The recipe by which GitHub's own machines compile a release and read its proof terms, and the check that runs on every change |
| [`checks`](checks) | The program that reads this repository before a change is merged: links, private matter, file sizes |

## ▶️ Run Lean's own record again

Fork this repository, open the *Actions* tab, choose *proof-term-trace* and press *Run workflow*. GitHub's machines first run the small test project and compare the result with the one kept here; then they fetch four releases at the counted commits, compile them, and read their proof terms. What Lean prints is in the run's log, is kept as files of the run, and is written by the run itself into [`lean-trace/recorded/by-githubs-machines`](lean-trace/recorded), one folder for each run.

## 💬 What the makers of the checker answer, and what arithmetic says to it

The makers of Lean and Mathlib answer that this is a convention. Lean's own page, [Why is 1/0 = 0?](https://lean-lang.org/faq/), says that division is not defined when the divisor is zero, and that returning zero there is a convenient choice that stays compatible with standard mathematics. Arithmetic says: division by zero is undefined, so a step that needs its value cannot be taken, whatever value a program puts there. A program that meets it ought to stop, because the stop reports that the line asked for something that has no meaning. A maker is free to restate a proof with the case of zero set apart, and the restated proof will be counted when it exists. Until then the proof as released is invalid.

## ✏️ Corrections

If a line, a count or a commit here is wrong, open an issue that names the file and the line. A measured correction is taken in, with credit.

## 📜 Licence and credit

Copyright © 2026 Grimm Oracular Δαίμων. MIT License; see [LICENSE](LICENSE). The quoted lines of code belong to their authors and are quoted for examination.

The argument is the author's; the programs and the texts were typed by Claude Opus 5.5, Claude Fable 5.2 and Claude Opus 5.6 (Anthropic), and each file names the model that wrote it. This page: revision of 25 December 2026, typed by Claude Fable 5.2 from its revision of 24 December 2026, which Claude Fable 5.2 typed from the page of 23 December 2026 by Claude Opus 5.6.
