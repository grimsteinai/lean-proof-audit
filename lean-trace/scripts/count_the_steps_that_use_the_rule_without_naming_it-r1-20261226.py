#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
count_the_steps_that_use_the_rule_without_naming_it-r1-20261226.py

A tactic such as the simplifier can put a rule into a proof without the text of the proof naming it. For each released proof that Lean compiled,
this program takes every declaration whose checked term holds div_zero or inv_zero, looks at the place in the source where that declaration begins,
and sets it beside the places of the declarations that a counted line names. What is left are the steps in which no line names the rule.
Helpers that Lean splits off from a declaration are counted with it when they carry its place or its name.
Run:  python3 -I this.py <folder of the repository lean-proof-audit>
Written by Claude Opus 5.6 (claude-opus-5-6) via claude.ai, 26 December 2026 (Response 162). (c) 2026 Grimm Oracular Δαίμων. MIT License.
"""
import glob, os, re, sys
R = sys.argv[1].rstrip('/') + '/lean-trace/'; G = R + 'recorded/by-githubs-machines/'
rep = open(R + 'reports/set_leans_record_beside_the_counted_division_lines-r2-report-20261226.txt', encoding='utf-8').read()
NAME = {'openai-navier-stokes': "OpenAI's Navier–Stokes proof", 'openai-euler': "OpenAI's Euler proof", 'openai-smooth-poincare': "OpenAI's proof on the smooth Poincaré conjecture",
        'alpoge-buckmaster-navier-stokes': 'the Navier–Stokes proof of Alpöge and Buckmaster', 'riemann-community-main': 'the Riemann proof, version of 16 December 2026',
        'riemann-community-main-of-21-december': 'the Riemann proof, version of 21 December 2026', 'alpoge-exotic-four-sphere': 'the exotic four-sphere of Levent Alpöge'}
print('REPORT of count_the_steps_that_use_the_rule_without_naming_it-r1-20261226.py')
print('SILENT | PROOF | declarations whose checked term holds div_zero or inv_zero | of them, a line of the code names the rule | of them, no line names it | of these last, under the main theorems'); rows = []
for key, name in NAME.items():
    tr = sorted(glob.glob(G + 'run-*/trace-%s/trace-%s.txt' % (key, key)))
    if not tr: print('  not in the record: ' + name); continue
    t = open(tr[-1], encoding='utf-8').read(); i = t.index('EVERY DECLARATION OF THE RELEASE WHOSE TERM HOLDS A RULE'); hold = []
    for l in t[i:].split('\n')[1:]:
        p = [x.strip() for x in l.split(' | ')]
        if len(p) != 4 or p[0] not in ('yes', 'no'): continue
        if re.search(r'(?<![A-Za-z_])(?:div_zero|inv_zero)\b(?!\w)', re.sub(r'zero_div|\w+_(?:div|inv)_zero|(?:div|inv)_zero_\w+', '', p[3])):
            m = re.match(r'(\S+), line (\d+)$', p[2]); hold.append((p[1], (m.group(1), int(m.group(2))) if m else (p[2], 0), p[0] == 'yes'))
    want = int(re.search(r'holding div_zero or inv_zero[^:]*: (\d+)', t).group(1)); assert len(hold) == want, (key, len(hold), want)
    j = rep.index('RELEASE %s (' % key); sec = rep[j:rep.find('\nRELEASE ', j + 5) if rep.find('\nRELEASE ', j + 5) > 0 else rep.index('SUMMARY (')]
    named = {}
    for l in sec.split('\n'):
        m = re.match(r'\s+\S+\.lean:\d+ \| (\S+) \| .*\((?:the same name|[^;()]*); (\S+), line (\d+)\)', l)
        if m: named[m.group(1)] = (m.group(2), int(m.group(3)))
    places = set(named.values()); base = set(named)
    loud = [h for h in hold if h[1] in places or h[0] in base or any(h[0].startswith(b + '.') or h[0].startswith('_private.') and b.split('.')[-1] in h[0].split('.') for b in base)]
    quiet = [h for h in hold if h not in loud]; rows.append((name, len(hold), len(loud), len(quiet), sum(h[2] for h in quiet)))
    print('SILENT | ' + ' | '.join(str(x) for x in rows[-1]))
S = [sum(r[k] for r in rows) for k in range(1, 5)]
print('SUM | %d proofs | %d declarations hold the rule | %d with a line that names it | %d without one | %d of these under the main theorems' % ((len(rows),) + tuple(S)))
print('\n%s  in every proof the two parts add up to the whole' % ('PASS' if all(r[1] == r[2] + r[3] for r in rows) else 'FAIL'))
