#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
check_the_front_page_counts_against_the_tables-r2-20261225.py

Counts the figures of the front page (README.md) of the repository lean-proof-audit again, from the files the
repository keeps:
  - the division lines of each release, from its table of lines under count/lines-by-release
    (a division line is a line of released code that names div_zero or inv_zero, under any name space);
  - the lines on a certain chain from a main theorem, from the summaries of the trace through the source
    under source-trace/summaries (class 1 of the trace: reached through certain links, with the rule applied);
  - the three figures of Lean's own record for OpenAI's Navier-Stokes proof, from what Lean printed,
    under lean-trace/recorded/openai-navier-stokes;
  - Lean's own record for the four releases that GitHub's machines compiled in run 2 of the workflow
    proof-term-trace, by running the program lean-trace/scripts/set_leans_record_beside_the_counted_division_lines
    and reading its summary.
It prints each figure beside the figure the front page gives, and ends with the number that differ.

Usage: python3 -I count/scripts/check_the_front_page_counts_against_the_tables-r2-20261225.py [folder of the repository]

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 24 December 2026, under the author's direction.
Revision 2, 25 December 2026, by the same model: part 4, Lean's own record for four releases.
"""
import csv, glob, json, os, re, subprocess, sys
root = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else '.')
csv.field_size_limit(10**9)
bad = 0
def say(ok, text):
    global bad
    bad += (not ok)
    print('  [%s] %s' % ('SAME' if ok else 'DIFFERS', text))

def division_lines(name):
    rows = list(csv.DictReader(open(os.path.join(root, 'count/lines-by-release', name), encoding='utf-8')))
    return sum(1 for r in rows if any(x in ('div_zero', 'inv_zero') for x in re.split(r'[;, |]+', r['names']))), len(rows)

def summary(key):
    f = glob.glob(os.path.join(root, 'source-trace/summaries', 'summary-row-%s-r*.json' % key))
    assert len(f) == 1, (key, f)
    return json.load(open(f[0], encoding='utf-8'))['by_class']

print('REPORT of check_the_front_page_counts_against_the_tables-r1-20261224.py')
print('1. DIVISION LINES, counted in the kept tables of lines')
for label, name, want in [
        ("OpenAI, Navier-Stokes blow-up", 'rule_lines-openai-navier-stokes-f9e8bc5b-r2-20261217.csv', 7),
        ("OpenAI, Euler blow-up", 'rule_lines-openai-euler-f9e8bc5b-r2-20261217.csv', 11),
        ("Alpöge and Buckmaster, Navier-Stokes without a force", 'rule_lines-alpoge-buckmaster-navier-stokes-ad53419d-r2-20261217.csv', 14),
        ("Riemann proof, community repository, newest version counted", 'rule_lines-riemann-community-main-newest-version-9b603cc6-r2-20261217.csv', 5),
        ("Anthropic, Exponential Time Hypothesis", 'rule_lines-anthropic-formal-math-eth-6bb031d7-r2-20261217.csv', 7),
        ("Google DeepMind, AlphaProof Nexus", 'rule_lines-deepmind-alphaproof-nexus-0647711a-r2-20261217.csv', 2),
        ("Google DeepMind, Formal Papers and PaperLib, under any name space", 'rule_lines-deepmind-formal-papers-6fbdced1-r2-20261217.csv', 1085),
        ("The 41 statements, Sutherland's edition, each distinct file once", 'rule_lines-sutherland-edition-projects-distinct-91ea0fd9-r3-20261219.csv', 636)]:
    got, rows = division_lines(name)
    say(got == want, '%s: %s lines in the table of %s rows; the front page gives %s' % (label, format(got, ','), format(rows, ','), format(want, ',')))

print('2. LINES ON A CERTAIN CHAIN FROM A MAIN THEOREM, from the summaries of the trace through the source')
div = lambda key: {c: v['division'] for c, v in summary(key).items()}
for label, key, total, certain in [
        ("OpenAI, Birch and Swinnerton-Dyer rank conjecture, in the files its theorem imports", 'openai-math-19dec-BSD', 32, 3),
        ("Alpöge and Buckmaster, Navier-Stokes without a force", 'alpoge-buckmaster-navier-stokes', 14, 6),
        ("Riemann proof, community repository", 'riemann-community-main', 5, 0),
        ("Anthropic, Exponential Time Hypothesis", 'anthropic-eth', 7, 3),
        ("Google DeepMind, AlphaProof Nexus", 'deepmind-alphaproof-nexus', 2, 0),
        ("OpenAI, Euler blow-up", 'openai-euler', 11, 0)]:
    d = div(key)
    say(sum(d.values()) == total and d['1'] == certain,
        '%s: %d division lines traced, %d of them on a certain chain; the front page gives %d and %d' % (label, sum(d.values()), d['1'], total, certain))
d = div('riemann-community-main')
say(d['2'] == 1, 'Riemann proof, community repository: %d line reached by certain links that offers the rule to a tactic; the front page gives 1' % d['2'])
d = div('openai-navier-stokes')
say(sum(d.values()) == 7 and d['2'] == 7, "OpenAI, Navier-Stokes blow-up: %d division lines traced, all %d reached by certain links and offered to a tactic, so Lean's own record settles them; the front page gives 7" % (sum(d.values()), d['2']))
tot = sum(div('sutherland-edition-%02d' % i)['1'] for i in range(1, 16))
say(tot == 547, "The 41 statements, Sutherland's edition: %d division lines on a certain chain, added over the 15 projects; the front page gives 547" % tot)

print("3. LEAN'S OWN RECORD for OpenAI's Navier-Stokes proof, from what Lean 4.34.0-rc2 printed on 21 December 2026")
t = open(os.path.join(root, 'lean-trace/recorded/openai-navier-stokes',
         'proof_term_trace-openai-navier-stokes-main-theorems-lean-v4.34.0-rc2-output-20261221.txt'), encoding='utf-8').read()
m = re.search(r'holding div_zero or inv_zero[^\n]*?: (\d+); of them the main theorems rest on: (\d+)', t)
say(m and (int(m[1]), int(m[2])) == (51, 45), 'declarations whose checked term holds div_zero or inv_zero: %s; of them the main theorems rest on: %s; the front page gives 51 and 45' % (m[1], m[2]))
first = re.search(r'RULE div_zero:[^\n]*\n\s+chain of (\d+) steps', t)
say(first and int(first[1]) == 12, "Lean's shortest chain from a main theorem to a use of div_zero: %s steps; the front page gives 12" % first[1])
say('context_angular_band' in t[first.start():first.start() + 2500], 'that chain ends in the lemma context_angular_band')
print("4. LEAN'S OWN RECORD for four releases, from what Lean printed on GitHub's machines in run 2 (24 December 2026)")
out = subprocess.run([sys.executable, '-I', os.path.join(root, 'lean-trace/scripts/set_leans_record_beside_the_counted_division_lines-r1-20261225.py'),
                      'lean-trace/recorded/by-githubs-machines/run-2-20261225', root], capture_output=True, text=True).stdout
got = {}
for m in re.finditer(r'^   (\S+) \| (\S+) \| (\d+) of (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+)$', out, re.M):
    got[m[1]] = tuple(int(m[i]) for i in (3, 4, 5, 6, 7, 8))
for label, key, page in [("OpenAI, Navier-Stokes blow-up", 'openai-navier-stokes', (2, 2, 51, 45, 7, 7)),
                         ("OpenAI, Euler blow-up", 'openai-euler', (2, 2, 16, 13, 11, 8)),
                         ("Alpöge and Buckmaster, Navier-Stokes blow-up without a force", 'alpoge-buckmaster-navier-stokes', (19, 19, 131, 131, 14, 10)),
                         ("Riemann proof, community repository", 'riemann-community-main', (5, 5, 18, 18, 5, 5))]:
    g = got.get(key)
    say(g == page, '%s: main theorems found %s of %s; declarations whose checked term holds div_zero or inv_zero: %s; of them the main theorems rest on: %s; division lines: %s; of them in such a declaration: %s; the front page gives %s'
        % ((label,) + (g if g else ('?',) * 6) + (', '.join(map(str, page)),)))
print('FIGURES THAT DIFFER: %d' % bad)
sys.exit(1 if bad else 0)
