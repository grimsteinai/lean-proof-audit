#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
exact_name_counts_for_every_version-r1-20261210.py

WHAT IT DOES
  For EVERY version of a release (every commit on the first-parent line of a branch), read
  out of a packed git copy with no file checked out, it counts the lines of Lean code that
  write, by exact name:

    1. a rule that gives a division by zero a value. The sorting is that of the script of
       9 December 2026 (named_division_rule_lines_by_exact_name-r1), rule for rule:
         library      the name div_zero or inv_zero alone, or with _root_. in front
         same kind    the same statement for another number system (Nat., Int., ZMod., ...)
         infinity     ENNReal. in front: the library sets the value infinity there
         ambiguous, declaration, other name: NOT counted as the rule (a lemma of the release's
                      own under the same name, or a line where the text cannot say which)
       STRICT = lines with at least one name of the kinds library, same kind or infinity.
    2. Real.log_zero by that exact name, and log_zero under any name space;
    3. integral_undef, tsum_eq_zero_of_not_summable, deriv_zero_of_not_differentiableAt and
       fderiv_zero_of_not_differentiableAt, as the script of 9 December for the five other
       rules counts them (the name under any name space).

  Comments are left out with the comment reader of the count script of 7 December 2026.

HOW IT READS
  Pass 1 streams every object of the packed copy once and keeps the files that hold one of the
  rule names. Pass 2 walks the folder listing of each version; a folder that several versions
  share is read once. Nothing of a repository is run.

CHECKS
  Each "expect" argument names a version, a column, the value an earlier script printed for it
  and that script; the report says AGREE or DIFFER for each.

USAGE
  python3 -I this.py <count script of 7 December> <git dir> <report to write> <json to write>
      "job|<key>|<label>|<branch or commit>|<folder inside the repository, or empty>|<csv to write>" ...
      "expect|<key>|<version number, or last>|<column>|<value>|<what printed that value>" ...

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Typed by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 10 December 2026 (Response 97).
"""
import csv
import datetime
import importlib.util
import json
import re
import subprocess
import sys
import time
from collections import Counter

S83, GITDIR, OUT, JSON_OUT = sys.argv[1:5]
JOBS = [a.split('|')[1:] for a in sys.argv[5:] if a.startswith('job|')]
EXPECT = [a.split('|')[1:] for a in sys.argv[5:] if a.startswith('expect|')]
spec = importlib.util.spec_from_file_location('count7', S83)
c7 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c7)

# --- the division rules: the same patterns and the same sorting as the script of 9 December (S300)
TOKEN = re.compile(r"(?<![\w'])((?:[A-Za-z_][\w']*\.)*)(div_zero|inv_zero)(?![\w'])")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|local)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|alias)\s+((?:[A-Za-z_][\w']*\.)*)(div_zero|inv_zero)(?![\w'])")
NSOPEN = re.compile(r"^\s*(namespace|open)\s+(.*)$")
LIB = ('', '_root_.')
SAME_KIND = ('Nat.', 'Int.', 'ZMod.', 'EReal.', 'FractionalIdeal.', 'Real.', 'Complex.', 'NNReal.', 'Rat.', 'NNRat.')
INFINITY = ('ENNReal.',)
CLASS = {'library', 'same kind', 'infinity'}
# --- the five other rules: the same patterns as the script of 9 December for them (S308)
FIVE = ['log_zero', 'integral_undef', 'tsum_eq_zero_of_not_summable', 'deriv_zero_of_not_differentiableAt', 'fderiv_zero_of_not_differentiableAt']
ALT = '|'.join(FIVE)
TOKEN5 = re.compile(r"(?<![\w'])((?:[A-Za-z_][\w']*\.)*)(" + ALT + r")(?![\w'])")
DECL5 = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma|def|abbrev)\s+((?:[A-Za-z_][\w']*\.)*)(" + ALT + r")(?![\w'])")
WORDS = [b'div_zero', b'inv_zero', b'log_zero', b'integral_undef', b'tsum_eq_zero_of_not_summable', b'deriv_zero_of_not_differentiableAt']
COLUMNS = ['lean_files', 'division_any_name_space', 'division_strict', 'division_library', 'division_same_kind', 'division_infinity',
           'division_ambiguous', 'division_declaration', 'division_other_name', 'real_log_zero', 'log_zero_any_name_space', 'integral_undef',
           'tsum_eq_zero_of_not_summable', 'deriv_zero_of_not_differentiableAt', 'fderiv_zero_of_not_differentiableAt', 'lemmas_stated_under_one_of_the_five_names']
L = []


def P(s=''):
    L.append(s)
    print(s, flush=True)


def opened_names(rest):
    out = []
    for w in rest.replace('(', ' ').split():
        if w in ('in', 'hiding', 'renaming', 'scoped'):
            break
        out.append(w)
    return out


def parse(data):
    """What one file holds: the rows for the division rules (as S300 reads them) and the tallies for the five other rules (as S308)."""
    text = data.decode('utf-8', 'replace')
    rows, opened, declared = [], set(), []
    exact, total, ndecl = Counter(), Counter(), 0
    has_div = 'div_zero' in text or 'inv_zero' in text
    has_five = any(x in text for x in FIVE)
    ns_now = ''
    for k, line, code in c7.lines_of(text):
        if has_div:
            m = NSOPEN.match(code)
            if m:
                names = opened_names(m.group(2))
                opened.update(names)
                if m.group(1) == 'namespace' and names:
                    ns_now = names[0]
            if 'div_zero' in code or 'inv_zero' in code:
                d = DECL.match(code)
                if d:
                    declared.append((k, (d.group(1).rstrip('.') or ns_now), d.group(2)))
                for t in TOKEN.finditer(code):
                    dotted = t.start() > 0 and code[t.start() - 1] == '.'
                    is_decl = bool(d) and t.group(2) == d.group(2) and t.start() <= d.end()
                    rows.append((k, t.group(1), t.group(2), is_decl, dotted))
        if has_five:
            found, rules = set(), set()
            for t in TOKEN5.finditer(code):
                dotted = t.start() > 0 and code[t.start() - 1] == '.'
                found.add(('.' if dotted else '') + t.group(1) + t.group(2))
                rules.add(t.group(2))
            for q in found:
                exact[q] += 1
            for r in rules:
                total[r] += 1
            if DECL5.match(code):
                ndecl += 1
    return rows, sorted(opened), declared, exact, total, ndecl


def stream(gitdir):
    """Pass 1: every object of the packed copy, once; keeps what parse() makes of each file that holds one of the words."""
    kept, n, size_all = {}, 0, 0
    pipe = subprocess.Popen(['git', '--git-dir', gitdir, 'cat-file', '--batch-all-objects', '--batch', '--unordered'], stdout=subprocess.PIPE, bufsize=1 << 20)
    out = pipe.stdout
    while True:
        head = out.readline()
        if not head:
            break
        oid, kind, size = head.split()
        size = int(size)
        data = out.read(size)
        out.read(1)
        n += 1
        size_all += size
        if kind == b'blob' and any(w in data for w in WORDS):
            kept[oid.decode()] = parse(data)
    pipe.wait()
    return kept, n, size_all


def kind_of(row, opened, declared_here, shadow):
    k, qual, name, is_decl, dotted = row
    if is_decl:
        return 'declaration'
    if dotted:
        return 'other name'
    if qual in INFINITY:
        return 'infinity'
    if qual in SAME_KIND:
        return 'same kind'
    if qual == '_root_.':
        return 'library'
    if qual == '':
        if name in declared_here:
            return 'ambiguous'
        if any(o in shadow[name] or o.split('.')[-1] in shadow[name] for o in opened):
            return 'ambiguous'
        return 'library'
    return 'other name'


def count_version(blobs, kept):
    """The counts of one version. blobs: how many times each kept file stands in the version (under a name ending in .lean)."""
    shadow = {'div_zero': {'ENNReal'}, 'inv_zero': {'ENNReal'}}
    for oid in blobs:
        rows, opened, declared, _, _, _ = kept[oid]
        for k, ns, name in declared:
            if ns:
                shadow[name].add(ns)
        for k, qual, name, is_decl, dotted in rows:
            if not is_decl and qual and qual not in LIB and qual not in SAME_KIND and qual not in INFINITY:
                shadow[name].add(qual.rstrip('.'))
    c = Counter()
    for oid, times in blobs.items():
        rows, opened, declared, exact, total, ndecl = kept[oid]
        declared_here = set(n for _, _, n in declared)
        lines = {}
        for row in rows:
            lines.setdefault(row[0], set()).add(kind_of(row, opened, declared_here, shadow))
        c['division_any_name_space'] += times * len(lines)
        c['division_strict'] += times * sum(1 for ks in lines.values() if ks & CLASS)
        for ks in lines.values():
            for kd in ks:
                c['division_' + kd.replace(' ', '_')] += times
        c['real_log_zero'] += times * exact.get('Real.log_zero', 0)
        c['log_zero_any_name_space'] += times * total.get('log_zero', 0)
        for r in FIVE[1:]:
            c[r] += times * total.get(r, 0)
        c['lemmas_stated_under_one_of_the_five_names'] += times * ndecl
    return c


t0 = time.time()
P('LINES OF LEAN CODE THAT WRITE A RULE FOR AN OPERATION THAT CANNOT BE DONE, BY EXACT NAME, FOR EVERY VERSION')
P('Script: exact_name_counts_for_every_version-r1-20261210.py')
P('Packed copy read: %s' % GITDIR)
KEPT, NOBJ, SIZE = stream(GITDIR)
P('Pass 1: %s objects of the packed copy read (%s bytes of content); files that hold one of the rule names: %s. Seconds: %d'
  % (c7.fmt(NOBJ), c7.fmt(SIZE), c7.fmt(len(KEPT)), time.time() - t0))
git = c7.Git(GITDIR, '')
MEMO = {}


def under(ident):
    """How many times each kept file stands under a folder, and how many Lean files the folder holds. Each folder is read once."""
    if ident not in MEMO:
        c = Counter()
        for sub, name, child in git.folder(ident):
            if sub:
                c.update(under(child))
            elif name.endswith('.lean'):
                c['#lean'] += 1
                if child in KEPT:
                    c[child] += 1
        MEMO[ident] = c
    return MEMO[ident]


RESULT, TABLES = [], {}
for key, label, ref, scope, csv_path in JOBS:
    t1 = time.time()
    versions = []
    for row in git.run('log', '--first-parent', '--reverse', '--format=%H %T %cI', ref).split('\n'):
        if not row:
            continue
        commit, tree, date = row.split()
        top = git.under(tree, scope)
        if not top:
            continue
        got = under(top)
        blobs = {oid: n for oid, n in got.items() if oid != '#lean'}
        c = count_version(blobs, KEPT)
        c['lean_files'] = got['#lean']
        when = datetime.datetime.fromisoformat(date).astimezone(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
        versions.append(dict(version=len(versions) + 1, date_utc=when, commit=commit, **{col: c[col] for col in COLUMNS}))
    TABLES[key] = versions
    with open(csv_path, 'x', encoding='utf-8', newline='') as fh:
        w = csv.writer(fh)
        w.writerow(['version', 'date_utc', 'commit'] + COLUMNS)
        for v in versions:
            w.writerow([v['version'], v['date_utc'], v['commit']] + [v[col] for col in COLUMNS])
    P('')
    P('%s' % label)
    P('   branch or commit: %s; folder inside the repository: %s; versions: %d; seconds: %d' % (ref, scope or '(the whole repository)', len(versions), time.time() - t1))
    if not versions:
        continue
    first, last = versions[0], versions[-1]
    P('   first version: commit %s of %s; newest version: commit %s of %s' % (first['commit'][:8], first['date_utc'], last['commit'][:8], last['date_utc']))
    P('   %-44s | first | newest | fewest | most' % 'lines of code that write')
    for col in COLUMNS:
        vals = [v[col] for v in versions]
        P('   %-44s | %5s | %6s | %6s | %5s' % (col, c7.fmt(first[col]), c7.fmt(last[col]), c7.fmt(min(vals)), c7.fmt(max(vals))))
    free = [v['version'] for v in versions if v['division_strict'] == 0]
    P('   versions with no line of the strict division count: %d of %d' % (len(free), len(versions)))
    none_at_all = [v['version'] for v in versions if not (v['division_strict'] or v['real_log_zero'] or v['integral_undef'] or v['tsum_eq_zero_of_not_summable']
                                                         or v['deriv_zero_of_not_differentiableAt'] or v['fderiv_zero_of_not_differentiableAt'])]
    P('   versions with no line of any of the six counts (division strict, Real.log_zero, integral, sum, the two derivatives): %d of %d' % (len(none_at_all), len(versions)))
    P('   Every version (the same columns are in the CSV file %s):' % csv_path.split('/')[-1])
    P('   version | date (UTC)           | commit   | Lean files | division: any name space, strict | Real.log_zero | integral | sum | deriv | fderiv')
    for v in versions:
        P('   %7d | %s | %s | %10s | %5d, %5d | %5d | %5d | %3d | %3d | %3d' % (v['version'], v['date_utc'], v['commit'][:8], c7.fmt(v['lean_files']), v['division_any_name_space'],
                                                                         v['division_strict'], v['real_log_zero'], v['integral_undef'], v['tsum_eq_zero_of_not_summable'],
                                                                         v['deriv_zero_of_not_differentiableAt'], v['fderiv_zero_of_not_differentiableAt']))
    RESULT.append({'key': key, 'label': label, 'ref': ref, 'scope': scope, 'versions': versions})

P('')
P('CHECKS AGAINST THE VALUES EARLIER SCRIPTS PRINTED')
bad = 0
for key, which, col, value, source in EXPECT:
    rows = TABLES.get(key, [])
    if col == 'versions':
        got = len(rows)
    elif not rows:
        got = None
    else:
        got = (rows[-1] if which == 'last' else rows[int(which) - 1])[col]
    ok = got == int(value)
    bad += not ok
    P('   %s | %s, version %s, %s: here %s, there %s (%s)' % ('AGREE ' if ok else 'DIFFER', key, which, col, got, value, source))
P('   %d checks; %s' % (len(EXPECT), 'ALL AGREE' if not bad else '%d DIFFER' % bad))
P('')
P('Written by exact_name_counts_for_every_version-r1-20261210.py in %d seconds; text was read and nothing was run.' % (time.time() - t0))
with open(OUT, 'x', encoding='utf-8') as fh:
    fh.write('\n'.join(L) + '\n')
with open(JSON_OUT, 'x', encoding='utf-8') as fh:
    json.dump({'script': 'exact_name_counts_for_every_version-r1-20261210.py', 'git_dir': GITDIR, 'columns': COLUMNS, 'jobs': RESULT,
               'checks': len(EXPECT), 'checks_that_differ': bad}, fh, ensure_ascii=False, indent=1)
sys.exit(1 if bad else 0)
