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

### 🖥️ Seven proofs, compiled on GitHub's own machines

From 24 to 26 December 2026 GitHub's machines compiled seven released proofs with Lean, each at the commit counted here and with the version of Lean that its makers name (runs 2, 3 and 4 of the workflow [`proof-term-trace`](.github/workflows/proof-term-trace.yml)). A Lean program then read the proof terms the checker had accepted. **The main theorems of all seven rest on terms that hold the rule.** For OpenAI's Navier–Stokes proof Lean printed the same figures as on 21 December 2026.

| Release | Lean's version; main theorems found | Declarations whose checked term holds `div_zero` or `inv_zero` | Of them, declarations that the main theorems rest on | Division lines that stand in a declaration of the column before |
|---|---|---|---|---|
| OpenAI, Navier–Stokes blow-up | 4.34.0-rc2; 2 of 2 | 51 | **45** | **7** of 7 |
| OpenAI, Euler blow-up | 4.34.0-rc2; 2 of 2 | 16 | **13** | **8** of 11 |
| OpenAI, the smooth Poincaré conjecture fails in dimension four | 4.34.1; 1 of 1 | 29 | **28** | **0** of 1 |
| Levent Alpöge and Tristan Buckmaster, Navier–Stokes blow-up without a force | 4.33.1; 19 of 19 | 131 | **131** | **10** of 14 |
| Levent Alpöge at Anthropic, an exotic four-sphere: the smooth Poincaré conjecture fails in dimension four | 4.33.1; 1 of 1 | 227 | **225** | **78** of 78 |
| Community repository of the Riemann proof, version of 16 December 2026 | 4.37.0-rc2; 5 of 5 | 18 | **18** | **5** of 5 |
| Community repository of the Riemann proof, version of 21 December 2026 | 4.38.0-rc2; 5 of 5 | 15 | **15** | **5** of 5 |

The last column counts the division lines of a release that stand in a declaration whose checked term holds one of the two rules and on which the main theorems rest. What Lean printed is in [`run-2-20261225`](lean-trace/recorded/by-githubs-machines/run-2-20261225), [`run-3-20261226`](lean-trace/recorded/by-githubs-machines/run-3-20261226), [`run-4-20261226`](lean-trace/recorded/by-githubs-machines/run-4-20261226). The program [`set_leans_record_beside_the_counted_division_lines-r2-20261226.py`](lean-trace/scripts/set_leans_record_beside_the_counted_division_lines-r2-20261226.py) copies the figures from that output and ties each division line to its declaration by name; [what it printed](lean-trace/reports/set_leans_record_beside_the_counted_division_lines-r2-report-20261226.txt), line by line, is kept beside it.

### 🔕 No warning says it, and in most places no line says it

Lean prints a warning for a variable that is never used. For a step that gives a division by zero the value zero it prints none. This table sets what Lean and its build tool printed while they compiled each proof beside what Lean's record of the finished proof holds:

| Release | Warnings printed | Of them about a division by zero | Declarations whose checked term holds `div_zero` or `inv_zero` | Of them, a line of the code names the rule | Of them, no line names it |
|---|---|---|---|---|---|
| OpenAI's Navier–Stokes proof | 0 | 0 | 51 | 7 | 44 |
| OpenAI's Euler proof | 0 | 0 | 16 | 11 | 5 |
| OpenAI's proof on the smooth Poincaré conjecture | 11 | 0 | 29 | 1 | 28 |
| The Navier–Stokes proof of Alpöge and Buckmaster | 2,261 | 0 | 131 | 11 | 120 |
| The Riemann proof, version of 16 December 2026 | 213 | 0 | 18 | 5 | 13 |
| The Riemann proof, version of 21 December 2026 | 22 | 0 | 15 | 5 | 10 |
| The exotic four-sphere of Levent Alpöge | 12,770 | 0 | 227 | 69 | 158 |
| **Together** | 15,277 | **0** | 487 | 109 | **378** |

Where no line names the rule, a tactic put it in by itself. The simplifier, the command `simp`, takes its rules from a list of its own, and `div_zero` and `inv_zero` stand on that list. The main theorems rest on 370 of those 378 declarations.

The small [test project](lean-trace/stand_in_project) shows it in one file. Five lines of [`Stand/A.lean`](lean-trace/stand_in_project/Stand/A.lean) state that a number divided by zero is zero, and Lean 4.34.0-rc2 passed all five without a warning. [The one warning it printed](lean-trace/stand_in_project/lake_build-stand-in-project-printed-by-lean-v4.34.0-rc2.txt) was for line 6, which lists the rule and does not use it.

Lean does flag an unfinished step: the word `sorry` prints a warning, and the list of what a proof assumes shows it again ([Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/), the Lean Language Reference). So a release can report zero sorrys and no errors and still divide by zero. The trace in this repository prints the list that is missing: which declarations hold the rule, and which main theorems rest on them.

The programs: [`count_what_lean_warned_of-r1-20261226.py`](lean-trace/scripts/count_what_lean_warned_of-r1-20261226.py) and [`count_the_steps_that_use_the_rule_without_naming_it-r1-20261226.py`](lean-trace/scripts/count_the_steps_that_use_the_rule_without_naming_it-r1-20261226.py), each with [what it printed](lean-trace/reports).

## 📊 The releases counted

*Division lines* are lines of released code that name `div_zero` or `inv_zero`. *On a certain chain* counts those that a main theorem reaches through names that Lean ties to one lemma each, by steps the checker has to carry out, ending where the rule is applied. A line that only offers the rule to a tactic is left out of that column, and Lean's own record settles it. Where Lean has compiled the release, the column gives Lean's figure as well: the division lines that stand in a declaration whose checked term holds the rule and on which the main theorems rest.

| Who | Release | Division lines | On a certain chain from a main theorem |
|---|---|---|---|
| OpenAI | Navier–Stokes blow-up, 8 September 2026 | 7 | all 7, by Lean's own record |
| OpenAI | Euler blow-up, the same repository | 11 | 0 in the source trace; 8 by Lean's own record |
| OpenAI | Birch and Swinnerton-Dyer rank conjecture, 19 December 2026 | 32 in the files its theorem imports | 3 |
| OpenAI | The smooth Poincaré conjecture fails in dimension four, first published on 4 December 2026 | 1 in the files its theorem imports | 0 in the source trace; 0 by Lean's own record |
| Levent Alpöge and Tristan Buckmaster, with Anthropic's models | Navier–Stokes blow-up without a force, 20 November 2026 | 14 | 6 in the source trace; 10 by Lean's own record |
| Levent Alpöge at Anthropic, with a version of Claude | An exotic four-sphere: the smooth Poincaré conjecture fails in dimension four, 7 December 2026 | 78 | 0 in the source trace, which follows names and is stopped at the main theorem; 78 by Lean's own record |
| Community repository of the Riemann proof | Version of 16 December 2026 | 5 | 0 in the source trace, and 1 line reached by certain links that offers the rule; 5 by Lean's own record |
| Community repository of the Riemann proof | Version of 21 December 2026 | 5 | 0 in the source trace, and 1 line reached by certain links that offers the rule; 5 by Lean's own record |
| Anthropic | Refutation of the Exponential Time Hypothesis | 7 | 3 |
| Levent Alpöge, an anonymous colleague and Anthropic's models; edition by Andrew Sutherland | The proofs of the 41 statements, 15 projects | 636, each distinct file counted once | 547, a line counted once in each project that uses it |
| Google DeepMind | AlphaProof Nexus results | 2 | 0 |
| Google DeepMind | Formal Papers and PaperLib, version of 11 December 2026 | 1,085 under any name space | a library, with no main theorem named |
| Google DeepMind | The same library, version of 25 December 2026 | 1,075 under any name space | the same |

For Google DeepMind's library two counts are kept apart. In its version of 11 December 2026, 1,085 lines of code hold one of the two names under any name space. The strict count, which leaves out a lemma of the library's own that carries the same name, a declaration, and a line where the text cannot say which rule is meant, gives 1,053. For the version of 25 December the two counts are 1,075 and 1,044. The program [`exact_name_counts_for_every_version-r1-20261210.py`](count/scripts/exact_name_counts_for_every_version-r1-20261210.py) states that sorting in its first lines.

Every release, every version and every kind of rule: [the reports of the count](count/reports) and [one table of lines for each release](count/lines-by-release). The program [`check_the_front_page_counts_against_the_tables-r3-20261226.py`](count/scripts/check_the_front_page_counts_against_the_tables-r3-20261226.py) counts the figures of this page's tables again from those files; [what it printed](count/reports/check_the_front_page_counts_against_the_tables-r3-report-20261226.txt) is kept beside it.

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

Fork this repository, open the *Actions* tab, choose *proof-term-trace* and press *Run workflow*. GitHub's machines first run the small test project and compare the result with the one kept here; then they fetch the releases on the list at the counted commits, compile them, and read their proof terms. The field *only* takes the names of the releases to read, separated by commas; left empty, it reads the whole list. What Lean prints is in the run's log, is kept as files of the run, and is written by the run itself into [`lean-trace/recorded/by-githubs-machines`](lean-trace/recorded), one folder for each run.

## 💬 What the makers of the checker answer, and what arithmetic says to it

The makers of Lean and Mathlib answer that this is a convention. Kevin Buzzard, of Imperial College London, writes on the page of his Xena Project that ["Lean's `/` symbol doesn't mean mathematical division"](https://xenaproject.wordpress.com/2020/07/05/division-by-zero-in-type-theory-a-faq/). Lean's own page, [Why is 1/0 = 0?](https://lean-lang.org/faq/), says that division is not defined when the divisor is zero, and that returning zero there is a convenient choice that stays compatible with standard mathematics. If the sign is not division, a theorem that Lean has checked is a theorem about that other operation, and the two come apart at each step that uses `div_zero`: the sign has a value there, and division has none. Arithmetic says: division by zero is undefined, so a step that needs its value cannot be taken, whatever value a program puts there. A program that meets it ought to stop, because the stop reports that the line asked for something that has no meaning. A maker is free to restate a proof with the case of zero set apart, and the restated proof will be counted when it exists. Until then the proof as released is invalid.

## ✏️ Corrections

If a line, a count or a commit here is wrong, open an issue that names the file and the line. A measured correction is taken in, with credit.

## 📜 Licence and credit

Copyright © 2026 Grimm Oracular Δαίμων. MIT License; see [LICENSE](LICENSE). The quoted lines of code belong to their authors and are quoted for examination.

The argument is the author's; the programs and the texts were typed by Claude Opus 5.5, Claude Fable 5.2 and Claude Opus 5.6 (Anthropic), and each file names the model that wrote it. This page: revision of 26 December 2026, typed by Claude Opus 5.6.
