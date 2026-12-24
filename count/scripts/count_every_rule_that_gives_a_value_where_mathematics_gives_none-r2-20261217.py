#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
count_every_rule_that_gives_a_value_where_mathematics_gives_none-r2-20261217.py

REVISION 2 (17 December 2026, Response 124): the same code as revision 1; only the names of its output
files carry r2. It was run on the list of 74 rules, rules_to_find_and_count-r4-20261217.json, which adds
to the 64 rules of revision 3 the ten names of Google DeepMind's list of junk-value lemmas in
scripts/KernelCheck.lean of its repository formal-papers (commit 6fbdced1, lines 142 to 174) that the
64 did not hold, and the third evaluator of norm_num that gives a value at zero (isInt_emod_zero).

WHAT IT DOES
  For each release of a Lean proof in a list of jobs, it counts the lines of Lean code that write,
  by name, each rule of a list: rules of the library Mathlib and of Lean's core library that give
  a value to an operation that mathematics leaves without one (a number divided by zero, the
  logarithm of zero, a function at its pole, the derivative where there is none, and the others
  in the list). It also counts the lines that call a tactic which can apply such a rule without
  the proof naming it:
     the simplifier with its whole rule set (simp, simpa, simp_all, simp_arith, field_simp and
        norm_num, each without the word "only"; the same pattern as the count of 7 December 2026),
     norm_num in any form (its evaluators carry the inverse of zero and the whole-number division
        by zero, Mathlib/Tactic/NormNum/Inv.lean and DivMod.lean),
     the ring normalizer (ring, ring_nf, ring1, linear_combination; Mathlib/Tactic/Ring/Common.lean
        carries the inverse of zero for it),
     grind (Lean's own decision procedure, which normalizes field expressions).

  A line that names a rule twice counts once for that rule. Comments are left out with the comment
  reader of the count script of 7 December 2026 (lines_of, run unchanged). A name counts under any
  name space put in front of it (Real.log_zero and log_zero both count as log_zero), as in the
  earlier counts.

HOW IT KEEPS MEMORY LOW
  It reads one repository version at a time, file by file, out of the packed git copy with one
  "git cat-file --batch" process, and keeps only running totals. Several jobs that share one
  version (folders of one repository) are filled in the same pass. Nothing of a repository is run.

CHECKS
  Where a stored result of an earlier script holds the same version and folder, the columns that
  both scripts count are compared (AGREE or DIFFER).

USAGE
  python3 -I this.py <count script of 7 December> <rules.json> <jobs.json> <output folder> [<stored check .json> ...]

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Typed by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 124).
"""
import csv
import datetime
import importlib.util
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter, OrderedDict

S83, RULES, JOBS, OUTDIR = sys.argv[1:5]
CHECKS = sys.argv[5:]
spec = importlib.util.spec_from_file_location('count7', S83)
c7 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c7)

rules = json.load(open(RULES, encoding='utf-8'))
NAMES = [r['name'] for r in rules]
KIND = {r['name']: r['kind'] for r in rules}
IN31 = {r['name']: r.get('in_31', False) for r in rules}
ALT = '|'.join(re.escape(n) for n in sorted(NAMES, key=len, reverse=True))
TOKEN = re.compile(r"(?<![\w'])((?:[A-Za-z_][\w']*\.)*)(" + ALT + r")(?![\w'])")
ANYNAME = re.compile(ALT)
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|local|public)\s+)*"
                  r"(?:theorem|lemma|def|abbrev)\s+((?:[A-Za-z_][\w']*\.)*)(" + ALT + r")(?![\w'])")
SIMP_WHOLE = c7.SIMP  # the pattern of 7 December 2026: simp, simpa, simp_all, simp_arith, field_simp, norm_num, not followed by "only"
NORM_NUM = re.compile(r"(?<![\w'.])norm_num1?(?![\w'])")
RING = re.compile(r"(?<![\w'.])(?:ring|ring_nf|ring1|linear_combination)(?![\w'!?])")
GRIND = re.compile(r"(?<![\w'.])grind(?![\w'])")
TACTICS = OrderedDict([('simplifier_whole_rule_set', SIMP_WHOLE), ('norm_num_any_form', NORM_NUM), ('ring_normalizer', RING), ('grind', GRIND)])

jobs = json.load(open(JOBS, encoding='utf-8'))
os.makedirs(OUTDIR, exist_ok=True)
L = []


def P(s=''):
    L.append(s)
    print(s, flush=True)


def git(gd, *args):
    return subprocess.run(['git', '--git-dir=' + gd] + list(args), capture_output=True, text=True).stdout


def in_scope(path, scope):
    return scope == '' or path == scope or path.startswith(scope.rstrip('/') + '/')


P('LINES OF LEAN CODE THAT WRITE A RULE WHICH GIVES A VALUE WHERE MATHEMATICS GIVES NONE, AND LINES THAT CALL A TACTIC WHICH CAN APPLY ONE UNNAMED')
P('Script: count_every_rule_that_gives_a_value_where_mathematics_gives_none-r2-20261217.py; run %s UTC'
  % datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M'))
P('Rules: %d names from %s; kind A: every use gives a value where mathematics gives none (%d names); '
  'kind B: the rule also covers inputs where mathematics gives the same value, so a line may use either case (%d names)'
  % (len(NAMES), os.path.basename(RULES), sum(1 for n in NAMES if KIND[n] == 'A'), sum(1 for n in NAMES if KIND[n] == 'B')))
P('Comment reader: lines_of from %s, run unchanged' % os.path.basename(S83))

# group the jobs by repository version
groups = OrderedDict()
for j in jobs:
    commit = git(j['git_dir'], 'rev-parse', j['ref'] + '^{commit}').strip()
    j['commit'] = commit
    j['date_utc'] = git(j['git_dir'], 'log', '-1', '--format=%cI', commit).strip()
    groups.setdefault((j['git_dir'], commit), []).append(j)

RESULTS = []
for (gd, commit), gjobs in groups.items():
    t0 = time.time()
    scopes = sorted(set(j['scope'] for j in gjobs))
    whole = '' in scopes
    listing = subprocess.run(['git', '--git-dir=' + gd, 'ls-tree', '-r', '-z', '--name-only', commit] + ([] if whole else ['--'] + scopes),
                             capture_output=True).stdout.decode('utf-8', 'replace').split('\0')
    paths = [p for p in listing if p.endswith('.lean')]
    totals = {j['key']: Counter() for j in gjobs}
    decls = {j['key']: [] for j in gjobs}
    csvs = {}
    writers = {}
    for j in gjobs:
        csvs[j['key']] = open(os.path.join(OUTDIR, 'rule_lines-%s-%s-r2-20261217.csv' % (j['key'], commit[:8])), 'x', newline='', encoding='utf-8')
        writers[j['key']] = csv.writer(csvs[j['key']])
        writers[j['key']].writerow(['path', 'line', 'names', 'kinds', 'text'])
    proc = subprocess.Popen(['git', '--git-dir=' + gd, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for path in paths:
        proc.stdin.write(('%s:%s\n' % (commit, path)).encode('utf-8'))
        proc.stdin.flush()
        header = proc.stdout.readline().decode('utf-8', 'replace').split()
        if len(header) < 3 or header[1] != 'blob':
            continue
        size = int(header[2])
        data = proc.stdout.read(size)
        proc.stdout.read(1)
        text = data.decode('utf-8', 'replace')
        mine = [j for j in gjobs if in_scope(path, j['scope'])]
        if not mine:
            continue
        c = Counter(files=1)
        has_name = bool(ANYNAME.search(text))
        rows = []
        for k, line, code in c7.lines_of(text):
            c['lines'] += 1
            if not code.strip():
                continue
            c['code_lines'] += 1
            for col, rx in TACTICS.items():
                if rx.search(code):
                    c[col] += 1
            if has_name and ANYNAME.search(code):
                found = set(t.group(2) for t in TOKEN.finditer(code))
                if not found:
                    continue
                for n in found:
                    c['name:' + n] += 1
                kinds = set(KIND[n] for n in found)
                c['lines_naming_a_rule_of_kind_A'] += 'A' in kinds
                c['lines_naming_a_rule_of_kind_B_only'] += kinds == {'B'}
                c['lines_naming_any_rule'] += 1
                c['lines_naming_one_of_the_31_of_7_december'] += any(IN31[n] for n in found)
                c['lines_naming_div_zero_or_inv_zero'] += bool(found & {'div_zero', 'inv_zero'})
                m = DECL.match(code)
                if m:
                    c['lemmas_stated_under_one_of_the_names'] += 1
                rows.append((path, k, ' '.join(sorted(found)), ''.join(sorted(kinds)), code.strip()[:300], m))
        for j in mine:
            totals[j['key']].update(c)
            for path_, k, names, kinds, txt, m in rows:
                writers[j['key']].writerow([path_, k, names, kinds, txt])
                if m and len(decls[j['key']]) < 60:
                    decls[j['key']].append('%s:%d: %s' % (path_, k, txt[:200]))
    proc.stdin.close()
    proc.wait()
    for f in csvs.values():
        f.close()
    secs = round(time.time() - t0)
    for j in gjobs:
        t = totals[j['key']]
        res = OrderedDict(key=j['key'], label=j['label'], web=j.get('web', ''), git_dir=gd, commit=commit, date_utc=j['date_utc'],
                          scope=j['scope'], seconds_for_the_version=secs,
                          lean_files=t['files'], lines=t['lines'], code_lines=t['code_lines'],
                          lines_naming_any_rule=t['lines_naming_any_rule'],
                          lines_naming_a_rule_of_kind_A=t['lines_naming_a_rule_of_kind_A'],
                          lines_naming_a_rule_of_kind_B_only=t['lines_naming_a_rule_of_kind_B_only'],
                          lines_naming_one_of_the_31_of_7_december=t['lines_naming_one_of_the_31_of_7_december'],
                          lines_naming_div_zero_or_inv_zero=t['lines_naming_div_zero_or_inv_zero'],
                          lemmas_stated_under_one_of_the_names=t['lemmas_stated_under_one_of_the_names'],
                          tactics=OrderedDict((col, t[col]) for col in TACTICS),
                          names=OrderedDict((n, t['name:' + n]) for n in NAMES),
                          declarations_listed=decls[j['key']])
        RESULTS.append(res)
        P('')
        P(j['label'])
        P('   repository: %s ; version: commit %s of %s ; folder: %s' % (j.get('web', ''), commit[:8], j['date_utc'], j['scope'] or '(the whole repository)'))
        P('   Lean files: {:,} ; lines: {:,} ; lines of code: {:,} ; seconds for this version: {}'.format(t['files'], t['lines'], t['code_lines'], secs))
        P('   BY NAME. Lines of code that name at least one rule of the list: {:,}; of them naming a rule of kind A: {:,}; naming only rules of kind B: {:,}'
          .format(t['lines_naming_any_rule'], t['lines_naming_a_rule_of_kind_A'], t['lines_naming_a_rule_of_kind_B_only']))
        P('      for comparison with the count of 7 December 2026: lines naming one of its 31 rules {:,}; lines naming div_zero or inv_zero {:,}'
          .format(t['lines_naming_one_of_the_31_of_7_december'], t['lines_naming_div_zero_or_inv_zero']))
        named = [(n, t['name:' + n]) for n in NAMES if t['name:' + n]]
        P('      each rule named, lines of code: ' + ('; '.join('%s %s (%s)' % (n, '{:,}'.format(v), KIND[n]) for n, v in named) if named else 'none'))
        P('   WITHOUT A NAME. Lines of code that call: the simplifier with its whole rule set {:,}; norm_num in any form {:,}; the ring normalizer {:,}; grind {:,}'
          .format(*[t[col] for col in TACTICS]))
        if t['lemmas_stated_under_one_of_the_names']:
            P('   The release states lemmas of its own under one of the names, on %d lines (first ones):' % t['lemmas_stated_under_one_of_the_names'])
            for d in decls[j['key']][:8]:
                P('      ' + d)

# checks against stored results
P('')
P('CHECKS AGAINST STORED RESULTS OF EARLIER SCRIPTS')
nchk = ndiff = 0
for path in CHECKS:
    stored = json.load(open(path, encoding='utf-8'))
    for job in stored.get('jobs', []):
        for v in job.get('versions', [job]):
            commit = v.get('commit', '')
            for r in RESULTS:
                if not commit or not r['commit'].startswith(commit[:8]) or r['scope'] != job.get('folder', job.get('scope', r['scope'])):
                    continue
                pairs = [('lean_files', r['lean_files']), ('log_zero_any_name_space', r['names'].get('log_zero')),
                         ('integral_undef', r['names'].get('integral_undef')), ('tsum_eq_zero_of_not_summable', r['names'].get('tsum_eq_zero_of_not_summable')),
                         ('deriv_zero_of_not_differentiableAt', r['names'].get('deriv_zero_of_not_differentiableAt')),
                         ('fderiv_zero_of_not_differentiableAt', r['names'].get('fderiv_zero_of_not_differentiableAt')),
                         ('division_any_name_space', r['lines_naming_div_zero_or_inv_zero'])]
                for col, mine in pairs:
                    if col in v and mine is not None:
                        nchk += 1
                        ok = v[col] == mine
                        ndiff += not ok
                        P('   %s %s, %s: stored %s, this run %s (%s)' % ('AGREE ' if ok else 'DIFFER', r['key'], col, v[col], mine, os.path.basename(path)))
P('checks made: %d; differ: %d' % (nchk, ndiff))
json.dump(dict(script='count_every_rule_that_gives_a_value_where_mathematics_gives_none-r2-20261217.py', rules=rules, jobs=RESULTS),
          open(os.path.join(OUTDIR, 'count_every_rule_that_gives_a_value_where_mathematics_gives_none-r2-results-20261217.json'), 'x', encoding='utf-8'),
          ensure_ascii=False, indent=1)
open(os.path.join(OUTDIR, 'count_every_rule_that_gives_a_value_where_mathematics_gives_none-r2-report-20261217.txt'), 'x', encoding='utf-8').write('\n'.join(L) + '\n')
