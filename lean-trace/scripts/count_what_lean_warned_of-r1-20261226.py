#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
count_what_lean_warned_of-r1-20261226.py

Reads what Lean printed while it compiled each released proof, counts its warnings by their kind, and looks for one that speaks of a division by
zero. Beside each count it sets the number of declarations of that proof whose checked term holds div_zero or inv_zero, from the kept traces.
It reads the small test project the same way: four of its lemmas divide by zero, and one lists the rule without using it.
Run:  python3 -I this.py <folder of the repository lean-proof-audit>
Written by Claude Opus 5.6 (claude-opus-5-6) via claude.ai, 26 December 2026 (Response 162). (c) 2026 Grimm Oracular Δαίμων. MIT License.
"""
import collections, glob, os, re, sys
R = sys.argv[1].rstrip('/') + '/lean-trace/'; G = R + 'recorded/by-githubs-machines/'
NAME = {'openai-navier-stokes': "OpenAI's Navier–Stokes proof", 'openai-euler': "OpenAI's Euler proof", 'openai-smooth-poincare': "OpenAI's proof on the smooth Poincaré conjecture",
        'alpoge-buckmaster-navier-stokes': 'the Navier–Stokes proof of Alpöge and Buckmaster', 'riemann-community-main': 'the Riemann proof, version of 16 December 2026',
        'riemann-community-main-of-21-december': 'the Riemann proof, version of 21 December 2026', 'alpoge-exotic-four-sphere': 'the exotic four-sphere of Levent Alpöge'}
# a name of the release's own that holds the word, such as segmentDenominator, is no word on a division by zero: the word has to stand by itself
ABOUT = re.compile(r'div_zero|inv_zero|divi[a-z]* by zero|divided by zero|zero (?:divisor|denominator)|(?<![A-Za-z_])denominators?(?![A-Za-z_])|(?<![A-Za-z_])junk|undefined (?:value|operation)|(?<![\d.])1 ?/ ?0(?![\d.])', re.I)
WHAT = {'linter.unusedVariables': ' (a variable that is never used)', 'linter.unusedSimpArgs': ' (a rule listed for the simplifier and left unused)', 'linter.unusedSectionVars': ' (an assumption carried along and not needed)',
        'linter.unusedTactic': ' (a step that does nothing)', 'linter.unreachableTactic': ' (a step that is never reached)', 'linter.unnecessarySimpa': ' (a longer command than needed)'}
def blocks(text):           # one warning is its line and what follows it, up to the next report line of the build
    cur = None
    for l in text.split('\n'):
        if l.startswith('warning:'):
            if cur: yield '\n'.join(cur)
            cur = [l]
        elif re.match(r'^(?:[✔⚠✖ℹ] \[|error:|info:|trace:|Build completed)', l):
            if cur: yield '\n'.join(cur)
            cur = None
        elif cur is not None: cur.append(l)
    if cur: yield '\n'.join(cur)
def kind(b):
    m = re.search(r'set_option (linter\.[A-Za-z0-9_.]+) false', b)
    if m: return m.group(1) + WHAT.get(m.group(1), '')
    if 'declaration uses' in b and 'sorry' in b: return 'sorry'
    if re.match(r"warning: [^:]+: repository '", b): return 'the build tool lake, on the state of a folder it fetched'
    if 'deprecated' in b: return 'a name that is out of date (deprecated)'
    first = re.sub(r'^warning: \S+?:\d+:\d+: ', '', b.split('\n')[0]); first = re.sub(r'`[^`]*`|\d+', '…', first)
    return 'other: ' + first[:70]
print('REPORT of count_what_lean_warned_of-r1-20261226.py')
rows, kinds = [], collections.Counter(); about_all = []
for key, name in NAME.items():
    logs = sorted(glob.glob(G + 'run-*/trace-%s/build-%s.log' % (key, key)))
    if not logs: print('  not in the record: ' + name); continue
    t = open(logs[-1], encoding='utf-8', errors='replace').read(); B = list(blocks(t)); assert len(B) == len(re.findall(r'^warning:', t, re.M)), (len(B), key)
    trace = open(sorted(glob.glob(G + 'run-*/trace-%s/trace-%s.txt' % (key, key)))[-1], encoding='utf-8').read()
    m = re.search(r'holding div_zero or inv_zero[^:]*: (\d+); of them the main theorems rest on: (\d+)', trace); about = [b for b in B if ABOUT.search(b)]
    v = re.search(r'PROOF-TERM TRACE\. (Lean \S+)', trace).group(1); done = re.search(r'Build completed successfully \((\d+) jobs\)', t)
    rows.append((name, v, len(B), len(about), int(m.group(1)), int(m.group(2)), done.group(0) if done else 'no closing line in the log')); kinds.update(kind(b) for b in B); about_all += [(name, b) for b in about]
print('\nWARNINGS | PROOF | LEAN | warnings that Lean printed | of them about a division by zero | declarations that hold div_zero or inv_zero | of them under the main theorems | last line of the build')
for r in rows: print('WARNINGS | ' + ' | '.join(str(x) for x in r))
T = lambda i: sum(r[i] for r in rows)
print('SUM | %d proofs | %d warnings | %d about a division by zero | %d declarations that hold the rule | %d of them under the main theorems' % (len(rows), T(2), T(3), T(4), T(5)))
print('\nWhat the warnings were about:')
for k, n in kinds.most_common(): print('  %5d  %s' % (n, k))
for n, b in about_all: print('  TO LOOK AT, %s: %s' % (n, b[:400]))
s = open(glob.glob(R + 'stand_in_project/lake_build*.txt')[0], encoding='utf-8').read(); A = open(R + 'stand_in_project/Stand/A.lean', encoding='utf-8').read().split('\n'); B = list(blocks(s))
print('\nThe small test project (%s): %d warning, about line %s of Stand/A.lean' % (re.search(r'lean-(v\S+?)\.txt', glob.glob(R + 'stand_in_project/lake_build*.txt')[0]).group(1), len(B), re.search(r'A\.lean:(\d+):', B[0]).group(1)))
print('  the line:    ' + A[int(re.search(r'A\.lean:(\d+):', B[0]).group(1)) - 1].strip()); print('  the warning: ' + ' '.join(B[0].split('\n')[:2]))
used = [(i, l.strip()) for i, l in enumerate(A, 1) if re.search(r'/ 0', l)]; print('  lines that state a division by zero and got no warning: %d' % len(used)); [print('    line %d: %s' % x) for x in used]
ok = T(3) == 0 and len(B) == 1 and 'unused' in B[0]
print('\n%s  Lean printed %d warnings while it compiled %d proofs, and none speaks of a division by zero' % ('PASS' if ok else 'LOOK', T(2), len(rows)))
