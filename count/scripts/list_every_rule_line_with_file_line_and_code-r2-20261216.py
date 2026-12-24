#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
list_every_rule_line_with_file_line_and_code-r2-20261216.py

WHAT IT DOES
  For one version of each release of a Lean 4 proof it writes a list of EVERY line of Lean code that
  writes, by name, a rule that gives a value to an operation that cannot be done:

      a number divided by zero      div_zero, inv_zero        (the library states a / 0 = 0 and 0^-1 = 0)
      the logarithm of zero         Real.log_zero, log_zero   (the library states log 0 = 0)
      an integral that does not exist   integral_undef        (the library states the integral = 0)
      a sum with no total           tsum_eq_zero_of_not_summable   (the library states the sum = 0)
      a derivative that does not exist  deriv_zero_of_not_differentiableAt, fderiv_zero_of_not_differentiableAt  (= 0)

  For each line it gives: the file, the line number, the text of the line, the name as the line
  writes it, the kind (the sorting of the scripts of 9 and 10 December 2026), whether the line is in
  the count, the declaration (theorem, lemma, definition) the line stands in, and how the line
  brings the rule in (a rewrite, the simplifier with the rule in its list, a term).

HOW IT STAYS THE SAME COUNT
  The patterns, the reader that leaves comments out, the sorting of every division line into its
  kind and the function that counts one version are NOT written again here. They are taken, as they
  stand, from two earlier scripts:
      the count script of 7 December 2026 (comment reader, git reader), and
      exact_name_counts_for_every_version-r1-20261210.py (patterns, parse, kind_of, count_version),
  whose function definitions this script reads out of that file and runs unchanged.
  Three checks are made for every job:
      1. the lines listed here add up to what count_version gives for the same version;
      2. where a stored result of 10 or 13 December 2026 holds the same version and folder, all
         sixteen columns are compared with it (AGREE or DIFFER);
      3. every line number listed is read back out of the file, and the text has to hold the name.

HOW IT READS
  Every Lean file of the version is read straight out of a packed git copy with "git cat-file";
  no file is checked out and nothing of a repository is run.

USAGE
  python3 -I this.py <count script of 7 December> <script of 10 December> <folder for the output>
      <jobs.json>  <stored results .json> ...
  jobs.json: a list of {key, label, git_dir, ref, scope, web} (web: the repository's address on GitHub).

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, under his direction, 14 December 2026 (Response 109).
Copied as revision 2 on 16 December 2026 by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, with its own name and the date in the names of its output files changed, and nothing else.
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
from collections import Counter

S83, S97, OUTDIR, JOBS_JSON = sys.argv[1:5]
STORED = sys.argv[5:]
spec = importlib.util.spec_from_file_location('count7', S83)
c7 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c7)

# --- the definitions of the script of 10 December, run unchanged (from its patterns down to count_version)
src = open(S97, encoding='utf-8').read()
a = src.index('# --- the division rules')
b = src.index('\nt0 = time.time()')
NS = {'c7': c7, 're': re, 'Counter': Counter, 'subprocess': subprocess, 'time': time}
exec(compile(src[a:b], S97, 'exec'), NS)
TOKEN, TOKEN5, DECL5, FIVE, CLASS, COLUMNS = NS['TOKEN'], NS['TOKEN5'], NS['DECL5'], NS['FIVE'], NS['CLASS'], NS['COLUMNS']
WORDS, LIB, SAME_KIND, INFINITY = NS['WORDS'], NS['LIB'], NS['SAME_KIND'], NS['INFINITY']
parse, kind_of, count_version = NS['parse'], NS['kind_of'], NS['count_version']

HEAD = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|local|public|unsafe|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|example|structure|class|inductive)\b\s*([^\s:({\[⦃]*)")
REWRITE = re.compile(r"(?<![\w'.])(rw|rwa|rewrite|nth_rewrite|nth_rw|simp_rw|erw)(?![\w'])")
SIMP_ONLY = re.compile(r"(?<![\w'.])(simp|simpa|simp_all|dsimp)\s*(?:\(config[^)]*\)\s*)?only(?![\w'])")
SIMP = re.compile(r"(?<![\w'.])(simp|simpa|simp_all|field_simp|norm_num|aesop|positivity|ring_nf|push_cast)(?![\w'])")
TERM = re.compile(r"(?<![\w'.])(exact|apply|refine|refine'|have|show|calc|convert|linarith|nlinarith|constructor|use)(?![\w'])|:=")
LOG = []


def P(s=''):
    LOG.append(s)
    print(s, flush=True)


def how_of(code, back):
    """How the line brings the rule in. back: the earlier lines of code of the same declaration, newest first."""
    for n, text in [(0, code)] + back:
        if REWRITE.search(text):
            w = 'rewrite'
        elif SIMP_ONLY.search(text):
            w = 'simplifier, only the listed rules'
        elif SIMP.search(text):
            w = 'simplifier, with the rule in its list'
        elif TERM.search(text):
            w = 'term'
        else:
            continue
        return w if n == 0 else w + ' (the step begins %d line%s above)' % (n, '' if n == 1 else 's')
    return 'other'


def run(gitdir, *args):
    return subprocess.run(['git', '--git-dir', gitdir] + list(args), check=True, capture_output=True).stdout


def read_job(job):
    gitdir, ref, scope = job['git_dir'], job['ref'], job['scope']
    commit = run(gitdir, 'rev-parse', ref + '^{commit}').decode().strip()
    date = run(gitdir, 'log', '-1', '--format=%cI', commit).decode().strip()
    when = datetime.datetime.fromisoformat(date).astimezone(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    files = []
    args = ['ls-tree', '-r', '-z', commit] + ([scope] if scope else [])
    for rec in run(gitdir, *args).split(b'\0'):
        if rec:
            meta, path = rec.split(b'\t', 1)
            if path.endswith(b'.lean'):
                files.append((path.decode('utf-8', 'replace'), meta.split()[2].decode()))
    cat = subprocess.Popen(['git', '--git-dir', gitdir, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=1 << 20)
    data_of = {}
    for oid in sorted(set(o for _, o in files)):
        cat.stdin.write(oid.encode() + b'\n')
        cat.stdin.flush()
        head = cat.stdout.readline().split()
        data = cat.stdout.read(int(head[2]))
        cat.stdout.read(1)
        if any(w in data for w in WORDS):
            data_of[oid] = data
    cat.stdin.close()
    cat.wait()
    kept = {oid: parse(data) for oid, data in data_of.items()}
    blobs = Counter(o for _, o in files if o in kept)
    counts = count_version(blobs, kept)
    counts['lean_files'] = len(files)
    # the same table of names that count_version builds, to sort each line into its kind
    shadow = {'div_zero': {'ENNReal'}, 'inv_zero': {'ENNReal'}}
    for oid in blobs:
        rows, opened, declared, _, _, _ = kept[oid]
        for k, ns, name in declared:
            if ns:
                shadow[name].add(ns)
        for k, qual, name, is_decl, dotted in rows:
            if not is_decl and qual and qual not in LIB and qual not in SAME_KIND and qual not in INFINITY:
                shadow[name].add(qual.rstrip('.'))
    out = []
    for path, oid in sorted(files):
        if oid not in kept:
            continue
        rows, opened, declared, exact, total, ndecl = kept[oid]
        declared_here = set(n for _, _, n in declared)
        text = data_of[oid].decode('utf-8', 'replace')
        div = {}
        for row in rows:
            d = div.setdefault(row[0], {'kinds': set(), 'names': []})
            d['kinds'].add(kind_of(row, opened, declared_here, shadow))
            nm = ('.' if row[4] else '') + row[1] + row[2]
            if nm not in d['names']:
                d['names'].append(nm)
        cur, back = ('', '', 0), []
        for k, line, code in c7.lines_of(text):
            m = HEAD.match(code)
            if m:
                cur, back = (m.group(1), m.group(2), k), []
            five = {}
            if any(x in code for x in FIVE):
                for t in TOKEN5.finditer(code):
                    dotted = t.start() > 0 and code[t.start() - 1] == '.'
                    five.setdefault(t.group(2), [])
                    nm = ('.' if dotted else '') + t.group(1) + t.group(2)
                    if nm not in five[t.group(2)]:
                        five[t.group(2)].append(nm)
            if k in div or five:
                base = dict(path=path, line=k, text=line.strip()[:600], declaration_kind=cur[0], declaration=cur[1], declaration_line=cur[2],
                            how=how_of(code, [(n + 1, t) for n, t in enumerate(back[:12])]))
                if k in div:
                    kinds = div[k]['kinds']
                    out.append(dict(base, group='division', names=' '.join(div[k]['names']), kind=', '.join(sorted(kinds)),
                                    counted='yes' if kinds & CLASS else 'no'))
                is_decl5 = bool(DECL5.match(code))
                for rule, names in five.items():
                    out.append(dict(base, group=rule, names=' '.join(names), kind='the release states a lemma of its own under this name' if is_decl5 else 'use',
                                    counted='yes', exact_real_log_zero='yes' if (rule == 'log_zero' and 'Real.log_zero' in names) else ''))
            if code.strip():
                back.insert(0, code)
                del back[14:]
    # --- check 1: the lines listed add up to count_version
    mine = Counter()
    for r in out:
        if r['group'] == 'division':
            mine['division_any_name_space'] += 1
            mine['division_strict'] += r['counted'] == 'yes'
            for kd in r['kind'].split(', '):
                mine['division_' + kd.replace(' ', '_')] += 1
        else:
            col = 'log_zero_any_name_space' if r['group'] == 'log_zero' else r['group']
            mine[col] += 1
            mine['real_log_zero'] += r.get('exact_real_log_zero') == 'yes'
            mine['lemmas_stated_under_one_of_the_five_names'] += r['kind'] != 'use'
    cols = [c for c in COLUMNS if c != 'lean_files']
    # a line that states a lemma under two of the five names is one declaration line in the earlier count
    differ = [c for c in cols if mine[c] != counts[c] and c != 'lemmas_stated_under_one_of_the_five_names']
    # --- check 3: every listed line number is read back out of the file
    lines_of_blob = {}
    bad_lines = 0
    for r in out:
        oid = dict(files)[r['path']]
        if oid not in lines_of_blob:
            lines_of_blob[oid] = data_of[oid].decode('utf-8', 'replace').split('\n')
        raw = lines_of_blob[oid][r['line'] - 1]
        base_names = ['div_zero', 'inv_zero'] if r['group'] == 'division' else [r['group']]
        if not any(n in raw for n in base_names):
            bad_lines += 1
    return dict(commit=commit, date_utc=when, lean_files=len(files), files_with_a_name=len(blobs), counts={c: counts[c] for c in COLUMNS}, rows=out,
                listing_differs_from_count_version=differ, lines_not_read_back=bad_lines)


t0 = time.time()
jobs = json.load(open(JOBS_JSON, encoding='utf-8'))
stored = {}
for f in STORED:
    d = json.load(open(f, encoding='utf-8'))
    for j in d['jobs']:
        for v in j['versions']:
            stored.setdefault((v['commit'], j['scope']), (v, os.path.basename(f)))
P('EVERY LINE OF LEAN CODE THAT WRITES, BY NAME, A RULE FOR AN OPERATION THAT CANNOT BE DONE: FILE, LINE NUMBER AND TEXT')
P('Script: list_every_rule_line_with_file_line_and_code-r2-20261216.py; run %s UTC' % datetime.datetime.utcnow().strftime('%Y-%m-%d %H:%M'))
P('Definitions run unchanged from: %s' % os.path.basename(S97))
P('')
ALL, bad = [], 0
os.makedirs(OUTDIR, exist_ok=True)
FIELDS = ['release', 'repository', 'commit', 'folder', 'path', 'line', 'group', 'names', 'kind', 'counted', 'declaration_kind', 'declaration', 'declaration_line', 'how', 'link', 'text']
for job in jobs:
    t1 = time.time()
    res = read_job(job)
    rows = res.pop('rows')
    for r in rows:
        r['link'] = '%s/blob/%s/%s#L%d' % (job['web'], res['commit'], r['path'], r['line'])
    P('%s' % job['label'])
    P('   repository: %s ; version: commit %s of %s ; folder: %s' % (job['web'], res['commit'][:8], res['date_utc'], job['scope'] or '(the whole repository)'))
    P('   Lean files: %s ; files that hold one of the names: %s ; lines listed: %s ; seconds: %d' % (c7.fmt(res['lean_files']), c7.fmt(res['files_with_a_name']), c7.fmt(len(rows)), time.time() - t1))
    c = res['counts']
    P('   division: any name space %s, in the count (strict) %s | Real.log_zero %s | integral_undef %s | tsum_eq_zero_of_not_summable %s | deriv %s | fderiv %s'
      % (c7.fmt(c['division_any_name_space']), c7.fmt(c['division_strict']), c7.fmt(c['real_log_zero']), c7.fmt(c['integral_undef']), c7.fmt(c['tsum_eq_zero_of_not_summable']),
         c7.fmt(c['deriv_zero_of_not_differentiableAt']), c7.fmt(c['fderiv_zero_of_not_differentiableAt'])))
    ok1 = not res['listing_differs_from_count_version']
    ok3 = res['lines_not_read_back'] == 0
    P('   CHECK 1 %s: the lines listed add up to what count_version gives%s' % ('PASS' if ok1 else 'FAIL', '' if ok1 else ' (columns that differ: %s)' % ', '.join(res['listing_differs_from_count_version'])))
    key = (res['commit'], job['scope'])
    if key in stored:
        v, fname = stored[key]
        diff = [col for col in COLUMNS if v[col] != c[col]]
        ok2 = not diff
        P('   CHECK 2 %s: all sixteen columns compared with the stored result in %s%s' % ('AGREE' if ok2 else 'DIFFER', fname, '' if ok2 else ' (columns: %s)' % ', '.join(diff)))
        res['stored_result'] = fname
    else:
        ok2 = True
        P('   CHECK 2 not made: no stored result holds this version and folder (a version counted here for the first time)')
        res['stored_result'] = ''
    P('   CHECK 3 %s: every listed line number read back out of the file holds the name' % ('PASS' if ok3 else 'FAIL (%d lines)' % res['lines_not_read_back']))
    bad += (not ok1) + (not ok2) + (not ok3)
    csv_name = 'rule_lines-%s-%s-r1-20261216.csv' % (job['key'], res['commit'][:8])
    with open(os.path.join(OUTDIR, csv_name), 'x', encoding='utf-8', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(FIELDS)
        for r in rows:
            w.writerow([job['key'], job['web'], res['commit'], job['scope'], r['path'], r['line'], r['group'], r['names'], r['kind'], r['counted'],
                        r['declaration_kind'], r['declaration'], r['declaration_line'], r['how'], r['link'], r['text']])
    P('   written: %s (%s rows)' % (csv_name, c7.fmt(len(rows))))
    P('')
    ALL.append(dict(key=job['key'], label=job['label'], web=job['web'], scope=job['scope'], csv=csv_name, rows=rows, **res))
P('%d jobs; checks that failed or differ: %d' % (len(jobs), bad))
P('Written in %d seconds; text was read and nothing of a repository was run.' % (time.time() - t0))
with open(os.path.join(OUTDIR, 'rule_lines_every_release-r2-20261216.json'), 'x', encoding='utf-8') as fh:
    json.dump({'script': 'list_every_rule_line_with_file_line_and_code-r2-20261216.py', 'jobs': ALL, 'checks_failed': bad}, fh, ensure_ascii=False, indent=1)
with open(os.path.join(OUTDIR, 'list_every_rule_line_with_file_line_and_code-r2-report-20261216.txt'), 'x', encoding='utf-8') as fh:
    fh.write('\n'.join(LOG) + '\n')
sys.exit(1 if bad else 0)
