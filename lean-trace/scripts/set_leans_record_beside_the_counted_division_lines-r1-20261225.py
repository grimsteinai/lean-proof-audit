#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
set_leans_record_beside_the_counted_division_lines-r1-20261225.py

Sets Lean's own record beside the count, for each release that GitHub's machines compiled with Lean.

What it reads (all of it kept in this repository):
  - what Lean's proof-term trace printed for each release in one run of the workflow proof-term-trace:
    lean-trace/recorded/by-githubs-machines/<run folder>/trace-<release>/trace-<release>.txt
    (third kind of evidence: the proof terms that Lean's checker accepted, read by Lean itself);
  - the division lines of the same release and the declaration that holds each of them, from the report of the
    trace through the source: source-trace/reports/trace_through_the_source-<release>-r9-report-20261221.txt
    (a division line is a line of released code that names div_zero or inv_zero; the report gives the file, the
    line and the full name of the declaration around it).

What it prints, for each release: Lean's version; how many main theorems were asked for and found; how many
declarations hold div_zero or inv_zero in their checked term, and on how many of those the main theorems rest
(both figures are copied from what Lean printed); then each division line with what Lean's record says of the
declaration that holds it; then how many of the division lines stand in a declaration whose checked term holds
div_zero or inv_zero and on which the main theorems rest.

A division line and a row of Lean's list are tied by the declaration's full name: the same name, or a helper that
Lean makes for that declaration (its name is the declaration's name, a dot, and a part that begins with an underscore
or with the word match).

Usage: python3 -I lean-trace/scripts/set_leans_record_beside_the_counted_division_lines-r1-20261225.py [run folder] [folder of the repository]
       (the run folder defaults to lean-trace/recorded/by-githubs-machines/run-2-20261225)

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 25 December 2026, under the author's direction.
"""
import os, re, sys

RUN = sys.argv[1] if len(sys.argv) > 1 else 'lean-trace/recorded/by-githubs-machines/run-2-20261225'
ROOT = os.path.abspath(sys.argv[2] if len(sys.argv) > 2 else '.')
RELEASES = [('openai-navier-stokes', "OpenAI, Navier-Stokes blow-up"),
            ('openai-euler', "OpenAI, Euler blow-up"),
            ('alpoge-buckmaster-navier-stokes', "Levent Alpöge and Tristan Buckmaster, Navier-Stokes blow-up without a force"),
            ('riemann-community-main', "Community repository of the Riemann proof")]
DIVISION = ('div_zero', 'inv_zero')

def one(pattern, text, what):
    m = re.search(pattern, text, re.M)
    if not m: sys.exit('STOP: not found in what Lean printed: ' + what)
    return m

def helper_of(lean_name, declaration):
    if lean_name == declaration: return 'the same name'
    if lean_name.startswith(declaration + '.'):
        rest = lean_name[len(declaration) + 1:]
        if rest.startswith('_') or rest.startswith('match'): return 'a helper Lean made for it (' + rest + ')'
    return None

print('LEAN\'S OWN RECORD BESIDE THE COUNTED DIVISION LINES')
print('run folder: ' + RUN)
about = os.path.join(ROOT, RUN, 'ABOUT-THIS-RUN.txt')
if os.path.exists(about):
    for line in open(about, encoding='utf-8').read().strip().split('\n')[:6]: print('   ' + line)
print()
totals = []
for key, label in RELEASES:
    trace = os.path.join(ROOT, RUN, 'trace-' + key, 'trace-' + key + '.txt')
    report = os.path.join(ROOT, 'source-trace', 'reports', 'trace_through_the_source-%s-r9-report-20261221.txt' % key)
    t = open(trace, encoding='utf-8').read()
    if 'END OF THE PROOF-TERM TRACE' not in t: sys.exit('STOP: the trace output is not complete: ' + trace)
    version = one(r'^PROOF-TERM TRACE\. Lean (\S+)', t, 'the version').group(1)
    asked, found = one(r'^main theorems asked for: (\d+); found in what Lean loaded: (\d+)', t, 'the main theorems').groups()
    holding, rest_on = one(r'holding div_zero or inv_zero[^:]*: (\d+); of them the main theorems rest on: (\d+)', t, 'the division figures').groups()
    rows = []   # (yes or no, name, module, line, [rules])
    for m in re.finditer(r'^\s+(yes|no)\s+\| (\S+) \| (\S+), line (\S+) \| \[([^\]]*)\]\s*$', t, re.M):
        rows.append((m.group(1), m.group(2), m.group(3), m.group(4), [r.strip() for r in m.group(5).split(',')]))
    lines = []  # (file:line, declaration, rules)
    for m in re.finditer(r'^\s*class \S+ \| \S+\s*\| ([^|]+?) \| (\S+\.lean:\d+) \| (\S+)\s*$', open(report, encoding='utf-8').read(), re.M):
        rules = m.group(1).split()
        if any(r in DIVISION for r in rules): lines.append((m.group(2), m.group(3), rules))
    print('RELEASE %s (%s)' % (key, label))
    print('   Lean\'s version: %s; main theorems asked for: %s; found in what Lean loaded: %s' % (version, asked, found))
    print('   declarations whose checked term holds div_zero or inv_zero: %s; of them the main theorems rest on: %s' % (holding, rest_on))
    print('   rows in Lean\'s list of declarations whose term holds a rule: %d' % len(rows))
    print('   division lines of the count, from the trace through the source: %d' % len(lines))
    yes = no = absent = 0
    for where, declaration, rules in sorted(lines):
        hits = [(r, helper_of(r[1], declaration)) for r in rows]
        hits = [(r, how) for r, how in hits if how and any(x in DIVISION for x in r[4])]
        if any(r[0] == 'yes' for r, how in hits):
            yes += 1; r, how = [h for h in hits if h[0][0] == 'yes'][0]
            says = 'its checked term holds [%s]; the main theorems rest on it: yes (%s; %s, line %s)' % (', '.join(r[4]), how, r[2], r[3])
        elif hits:
            no += 1; r, how = hits[0]
            says = 'its checked term holds [%s]; the main theorems rest on it: no (%s; %s, line %s)' % (', '.join(r[4]), how, r[2], r[3])
        else:
            absent += 1; says = 'Lean\'s list names no declaration of that name with div_zero or inv_zero in its term'
        print('      %s | %s | %s' % (where, declaration, says))
    print('   OF THE %d DIVISION LINES: in a declaration whose checked term holds div_zero or inv_zero and on which the main theorems rest: %d;' % (len(lines), yes))
    print('      in such a declaration on which the main theorems do not rest: %d; in a declaration that Lean\'s list does not name with the rule: %d' % (no, absent))
    print()
    totals.append((key, version, asked, found, holding, rest_on, len(lines), yes, no, absent))
print('SUMMARY (release | Lean | main theorems found of asked | declarations holding the rule | of them the main theorems rest on | division lines | of them in such a declaration that the main theorems rest on)')
for key, version, asked, found, holding, rest_on, n, yes, no, absent in totals:
    print('   %s | %s | %s of %s | %s | %s | %d | %d' % (key, version, found, asked, holding, rest_on, n, yes))
print('RELEASES READ: %d' % len(totals))
