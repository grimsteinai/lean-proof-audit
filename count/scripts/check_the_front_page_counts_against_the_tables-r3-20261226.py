#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
check_the_front_page_counts_against_the_tables-r3-20261226.py

Reads the figures out of the tables of the front page (README.md) of the repository lean-proof-audit and counts each of them again from
the files the repository keeps:
  1. the division lines of each release, from its table of lines under count/lines-by-release (a division line is a line of released code
     that names div_zero or inv_zero, under any name space);
  2. the lines on a certain chain from a main theorem, from the summaries of the trace through the source (class 1 of the trace);
  3. the three figures of Lean's own record for OpenAI's Navier-Stokes proof of 21 December 2026, from what Lean printed;
  4. the table of Lean's own record of the proofs that GitHub's machines compiled, from what Lean printed in every run kept here, through
     the program lean-trace/scripts/set_leans_record_beside_the_counted_division_lines-r2-20261226.py;
  5. the strict counts that the page gives for Google DeepMind's library, from the reports of the strict count.
Revision 2 held the page's figures in its own text; this revision reads them from the page, so that a wrong figure on the page is found.
Usage: python3 -I count/scripts/check_the_front_page_counts_against_the_tables-r3-20261226.py [folder of the repository]
Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Revision 1 and 2 by Claude Fable 5.2, 24 and 25 December 2026; revision 3 by Claude Opus 5.6 (claude-opus-5-6) via claude.ai, 26 December 2026.
"""
import csv, glob, json, os, re, subprocess, sys
root = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else '.'); csv.field_size_limit(10 ** 9); bad = done = 0
page = open(os.path.join(root, 'README.md'), encoding='utf-8').read(); num = lambda s: int(s.replace(',', ''))
def say(ok, text):
    global bad, done
    bad += (not ok); done += 1; print('  [%s] %s' % ('SAME' if ok else 'DIFFERS', text))
def table_after(heading):
    s = page[page.index(heading):]; rows = []
    for l in s.split('\n')[1:]:
        if l.startswith('|'): rows.append([c.strip() for c in l.strip().strip('|').split('|')])
        elif rows: break
    return rows[2:]
def division_lines(name):
    rows = list(csv.DictReader(open(os.path.join(root, 'count/lines-by-release', name), encoding='utf-8')))
    return sum(1 for r in rows if any(x in ('div_zero', 'inv_zero') for x in re.split(r'[;, |]+', r['names']))), len(rows)
def classes(key):
    g = glob.glob(os.path.join(root, 'source-trace/summaries', 'summary-row-%s-r*.json' % key)); assert len(g) == 1, (key, g)
    return {c: v['division'] for c, v in json.load(open(g[0], encoding='utf-8'))['by_class'].items()}
print('REPORT of check_the_front_page_counts_against_the_tables-r3-20261226.py')
# the releases of the page: (words of the page's second column, table of lines, key of the trace)
MAP = [('Navier–Stokes blow-up, 8 September', 'rule_lines-openai-navier-stokes-f9e8bc5b-r2-20261217.csv', 'openai-navier-stokes'), ('Euler blow-up', 'rule_lines-openai-euler-f9e8bc5b-r2-20261217.csv', 'openai-euler'),
       ('Birch and Swinnerton-Dyer', None, 'openai-math-19dec-BSD'), ('first published on 4 December 2026', 'rule_lines-openai-smooth-poincare-25d68c07-r3-20261226.csv', 'openai-smooth-poincare'),
       ('without a force', 'rule_lines-alpoge-buckmaster-navier-stokes-ad53419d-r2-20261217.csv', 'alpoge-buckmaster-navier-stokes'), ('exotic four-sphere', 'rule_lines-alpoge-exotic-four-sphere-5845c7a2-r3-20261226.csv', 'alpoge-exotic-four-sphere'),
       ('Version of 16 December', 'rule_lines-riemann-community-main-newest-version-9b603cc6-r2-20261217.csv', 'riemann-community-main'), ('Version of 21 December', 'rule_lines-riemann-community-main-of-21-december-cd181234-r3-20261226.csv', 'riemann-community-main-of-21-december'),
       ('Exponential Time', 'rule_lines-anthropic-formal-math-eth-6bb031d7-r2-20261217.csv', 'anthropic-eth'), ('41 statements', 'rule_lines-sutherland-edition-projects-distinct-91ea0fd9-r3-20261219.csv', None),
       ('AlphaProof Nexus', 'rule_lines-deepmind-alphaproof-nexus-0647711a-r2-20261217.csv', 'deepmind-alphaproof-nexus'), ('version of 11 December', 'rule_lines-deepmind-formal-papers-6fbdced1-r2-20261217.csv', None), ('version of 25 December', 'rule_lines-deepmind-formal-papers-a83cc06f-r3-20261226.csv', None)]
T = table_after('## 📊 The releases counted'); used = set()
OWN = {'openai-smooth-poincare': 4}      # lines of the release's own lemmas that carry the name div_zero; the page counts the rule alone
print('1. DIVISION LINES and 2. LINES ON A CERTAIN CHAIN, each figure read from the page and counted again')
for who, what, lines, chain in T:
    m = [x for x in MAP if x[0].lower() in what.lower()]; assert len(m) == 1, (what, m); _, name, key = m[0]; used.add(m[0]); want = num(re.match(r'[\d,]+', lines)[0])
    if name:
        got, rows = division_lines(name); got -= OWN.get(key, 0); say(got == want, '%s, %s: %s division lines in the table of %s rows%s; the page gives %s' % (who, what, format(got, ','), format(rows, ','), ' (the lines of its own lemmas named div_zero left out: %d)' % OWN[key] if key in OWN else '', format(want, ',')))
    if key:
        d = classes(key); w = re.match(r'(all )?([\d,]+)', chain)
        if w[1]: say(d['2'] == num(w[2]), '%s, %s: %d lines reached by certain links and offered to a tactic, settled by Lean\'s own record; the page gives %s' % (who, what, d['2'], w[2]))
        else: say(d['1'] == num(w[2]), '%s, %s: %d on a certain chain; the page gives %s' % (who, what, d['1'], w[2]))
        o = re.search(r'and (\d+) line reached by certain links that offers', chain)
        if o: say(d['2'] == int(o[1]), '%s, %s: %d line that offers the rule; the page gives %s' % (who, what, d['2'], o[1]))
        if key == 'openai-math-19dec-BSD': say(sum(d.values()) == want, '%s, %s: %d division lines traced; the page gives %d' % (who, what, sum(d.values()), want))
say(len(used) == len(MAP) == len(T), 'every row of the page was read: %d rows, %d known releases' % (len(T), len(MAP)))
tot = sum(classes('sutherland-edition-%02d' % i)['1'] for i in range(1, 16)); w = [c for a, b, l, c in T if '41 statements' in b][0]
say(tot == num(re.match(r'[\d,]+', w)[0]), "the 41 statements, Sutherland's edition: %d division lines on a certain chain, added over the 15 projects; the page gives %s" % (tot, re.match(r'[\d,]+', w)[0]))
print("3. LEAN'S OWN RECORD for OpenAI's Navier-Stokes proof, from what Lean 4.34.0-rc2 printed on 21 December 2026")
t = open(os.path.join(root, 'lean-trace/recorded/openai-navier-stokes/proof_term_trace-openai-navier-stokes-main-theorems-lean-v4.34.0-rc2-output-20261221.txt'), encoding='utf-8').read()
m = re.search(r'holding div_zero or inv_zero[^\n]*?: (\d+); of them the main theorems rest on: (\d+)', t); own = table_after("## 🧠 Does the result rest on them?")
say([m[1], m[2]] == [own[0][1], own[1][1].strip('*')], 'declarations holding a rule %s, of them the main theorems rest on %s; the page gives %s and %s' % (m[1], m[2], own[0][1], own[1][1].strip('*')))
first = re.search(r'RULE div_zero:[^\n]*\n\s+chain of (\d+) steps', t); w = re.search(r'down to a use of `div_zero` is (\d+) steps long', page)
say(first[1] == w[1] and 'context_angular_band' in t[first.start():first.start() + 2500], "Lean's shortest chain: %s steps, ending in the lemma context_angular_band; the page gives %s" % (first[1], w[1]))
print("4. LEAN'S OWN RECORD of the proofs that GitHub's machines compiled")
out = subprocess.run([sys.executable, '-I', 'lean-trace/scripts/set_leans_record_beside_the_counted_division_lines-r2-20261226.py', '.'], cwd=root, capture_output=True, text=True).stdout; got = {}
for l in out[out.index('SUMMARY ('):].split('\n'):
    p = [x.strip() for x in l.split('|')]
    if len(p) == 7 and p[3].isdigit(): got[p[0]] = p
KEY = [('Navier–Stokes blow-up without', 'alpoge-buckmaster-navier-stokes'), ('Navier–Stokes blow-up', 'openai-navier-stokes'), ('Euler', 'openai-euler'), ('exotic four-sphere', 'alpoge-exotic-four-sphere'), ('smooth Poincaré', 'openai-smooth-poincare'),
       ('16 December', 'riemann-community-main'), ('21 December', 'riemann-community-main-of-21-december')]
i = page.index("compiled on GitHub's own machines"); T4 = table_after(page[i - 40:i + 30].split('\n')[-1]) if False else table_after(re.search(r"### 🖥️ .* proofs, compiled on GitHub's own machines", page)[0])
for name, ver, hold, rest, lines in T4:
    k = next(v for a, v in KEY if a in name); g = got.pop(k); a, b = re.match(r'\*\*(\d+)\*\* of (\d+)', lines).groups()
    say([g[1] + '; ' + g[2], g[3], g[4], g[6], g[5]] == [ver, hold, rest.strip('*'), a, b], '%s: Lean %s; %s; holding a rule %s, resting %s, lines %s of %s; the page gives %s, %s, %s, %s of %s' % (name, g[1], g[2], g[3], g[4], g[6], g[5], ver, hold, rest.strip('*'), a, b))
say(not got, 'no compiled proof is missing from the page: %s' % (', '.join(got) or 'none missing'))
print("5. STRICT COUNTS of Google DeepMind's library")
s = open(os.path.join(root, 'count/reports/exact-name-counts-r1-report-20261226.txt'), encoding='utf-8').read(); w = re.search(r'For the version of 25 December the two counts are ([\d,]+) and ([\d,]+)', page)
say(re.search(r'\b%s\b' % num(w[2]), s.replace(',', '')) is not None, 'the strict count of the version of 25 December, %s, stands in the report of the strict count' % w[2])
print('FIGURES COMPARED: %d; FIGURES THAT DIFFER: %d' % (done, bad)); sys.exit(1 if bad else 0)
