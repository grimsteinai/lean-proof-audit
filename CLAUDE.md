# CLAUDE.md: how work is done in this repository

This file is read at the start of every Claude Code session on this repository. Each rule is a default with its reason beside it: where the letter of a rule would defeat its purpose, follow the purpose and say so in one line. A sentence that sounds like a prohibition holds under normal conditions, for the reason beside it. Where a case comes up that it did not foresee, do what serves the reason, say so in the pull request, and go on: a step left undone in silence because of the letter of a rule is the failure to avoid.

## What this repository is

The author and owner is **Grimm Oracular Δαίμων** (write the name exactly so). The licence is MIT.

The repository counts, in publicly released Lean proofs, the lines that call a rule which gives a value to an operation that cannot be done (a number divided by zero, the logarithm of zero, a sum with no total, an integral or a derivative that does not exist), and traces those lines to the releases' main theorems. It keeps three kinds of evidence apart:

1. `count/`: the count of names. Which lines write a rule, with file, line and code.
2. `source-trace/`: the trace through the source. The chain of names from a main theorem down to such a line.
3. `lean-trace/`: Lean's own record. The proof terms the checker accepted, read by Lean itself. This is the last word.

The papers that set these results out for readers are kept in a second repository of the same account. This one holds programs and what they printed.

## The rules of the work

1. **Every number comes from a program.** A figure on the front page or in a report is printed by a program in this repository. Name the program at the number and keep what it printed beside it, in the folder `reports` next to the program. Do no arithmetic in prose: arithmetic written out by a model has been wrong often enough that the author relies on the program.
2. **Count a release at a named commit.** Give the repository, the full commit and its date wherever a count stands, so that anyone can fetch the same text. Check a claim about a released text in that text, in the same session. Count a history of versions from a complete copy of the repository: a copy that was fetched in part can leave versions out without saying so.
3. **Say which kind of evidence a sentence rests on.** A sentence that a main theorem reaches a rule says whether it rests on the count of names, on the trace through the source, or on Lean's proof terms. Only the third shows a rule that a tactic applied without the proof naming it.
4. **Count every rule that gives a value where mathematics gives none,** not division alone. The list is `count/scripts/rules_to_find_and_count-r4-20261217.json`. Any value other than undefined counts, infinity the same as zero.
5. **State the verdict and stop.** A proof that calls such a rule is invalid as released, until it is corrected. Say what was released, what was counted and what the count shows. Add no list of what a count does not show: such a list has no end.
6. **Give the makers' answer beside the count,** with its source, in their own short words.
7. **Rest each sentence on the source, the arithmetic, the dictionary or the measurement.** Do not rest a sentence on the author's word, and name no theory of the author's here. A reader who wants to turn the count aside begins at the sentence that rests on one man.
8. **Plain words.** Each number says what it is a number of. Spell out a term of the trade where it first stands in a file. Each sentence names its subject, so that it can be understood when read alone.
9. **Exact values stay exact.** A fraction stays a fraction through the arithmetic (`fractions.Fraction`, `sympy`); a rounded decimal follows only after the sign ≈.
10. **Nothing private.** No e-mail address, no telephone number, no account name, no address of a private chat or file, and no quotation of what the author said in a session. The author appears in the byline, the licence and the credit line, and nowhere else.

## How a change is made

- **Work on a branch and open a pull request.** The author merges. Say in the pull request what changed, why, and which program printed each new figure.
- **Run the check before the pull request:** `python3 -I checks/check_before_a_pull_request-r1-20261224.py .` It must end with `TO LOOK AT: 0`. GitHub runs the same check on every pull request.
- **A session's commit names the author.** Give `git commit` the option `--author` with the author's alias and the no-reply address of his GitHub account, and read the author line with `git log` before the push. The session stays the committer. The first commit of this repository names the session in both places and stays as it is.
- **Keep the history.** Under normal conditions leave what is on GitHub as it stands: no force push, no rewriting of a commit, no deleting of a branch that holds unmerged work, because each of them takes away a record that cannot be got back. Where one of them is truly needed (a password or a private address inside a commit, say), stop, tell the author what it would take away and what it protects, and do it on the author's word. A file that is replaced stays in git's history.
- **Name a new program by what it does,** with its revision and date: `count_the_lines_that_name_a_rule-r1-20261224.py`. Its first lines say what it reads, how it is run, who wrote it and when. Its report takes the same name with `-report-` before the date.
- **Each file carries one line of provenance:** its date and the model that last worked on it.
- **Commit and push before a session ends.** A cloud session's machine is put away when idle, and files that were not pushed are lost with it.

## Running Lean

- **On GitHub's machines:** the workflow `.github/workflows/proof-term-trace.yml`. It starts by hand (Actions, proof-term-trace, Run workflow), and by itself when the repository is made public. Its field *only* takes the names of the releases to read, separated by commas; left empty, it reads the whole list. It tests the trace on the small project in `lean-trace/stand_in_project` first, then compiles each release in its list at the counted commit and reads its proof terms. It writes what Lean printed into `lean-trace/recorded/by-githubs-machines/`, one folder for each run.
- **In a cloud session:** Lean is not installed there. Install it with elan, and take each release's own version from its file `lean-toolchain`. Fetch Mathlib's ready-made compiled files with `lake exe cache get` before building; if that download is refused, the refusal names the host, and the author adds that host to the session's environment. One release at a time: a compiled release takes several gigabytes of the session's 30.
- **A new release to count** gets: its table in `count/lines-by-release/`, its report and summary in `source-trace/`, a row in the workflow's list, and, when Lean has run on it, its printed output in `lean-trace/recorded/`. Then the front page's table and the check of that table are brought up to date in the same pull request.

Copyright © 2026 Grimm Oracular Δαίμων. MIT License. Written by Claude Fable 5.2 (Anthropic), 24 December 2026, and brought up to date by Claude Opus 5.6 (Anthropic), 26 December 2026, under the author's direction.
