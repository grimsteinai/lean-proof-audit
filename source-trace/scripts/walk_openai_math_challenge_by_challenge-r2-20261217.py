#!/usr/bin/env python3
"""
walk_openai_math_challenge_by_challenge-r2-20261217.py

OpenAI's repository named math, version of 14 December 2026 (commit d8a83e95), walked by name one challenge at a time.
The walk of the whole Lean folder at once (212,302 files) was stopped by the session's memory limit at 3.8 gigabytes. A
proof can name only what its own file imports, directly or through other files, so each challenge is walked over the files
its solution module imports: the script reads the import lines of every Lean file of the folder lean/, takes for each of
the 458 challenge files the solution module it names (the key "solution_module") and the theorems it lists
("theorem_names"), and for each challenge whose imported files hold at least one counted line, runs revision 7 of the walk
over those files, from those theorems, to those lines. It then puts the walks together: for each counted line, whether at
least one challenge reaches it, along ties that are sure or only through a tie that is not sure; for each challenge, what it
reaches.
Usage: python3 -I this.py
Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 122), for Grimm Oracular Δαίμων.
Revision 2 (Response 123): runs revision 8 of the walk, whose pattern sees declarations written with spaces before them.
"""
import collections, json, os, re, subprocess, sys, threading, time

W = '/home/claude/work/'
GIT = W + 'r91/download/openai_math/.git'
COMMIT = 'd8a83e95'
R117 = W + 'r117/out/lean/rule_lines/rule_lines_every_release-r2-20261216.json'
WALK = W + 'r123/scripts/which_rule_lines_the_main_theorems_reach_by_name-r8-20261217.py'
OUT = W + 'r123/out/lean_reach/openai-math-challenge-by-challenge-r8/'
TMP = W + 'r123/build/openai_math_challenge_by_challenge/'
SUMMARY = W + 'r123/out/lean_reach/walk_openai_math_challenge_by_challenge-r2-summary-20261217.json'
REPORT = W + 'r123/out/lean_reach/walk_openai_math_challenge_by_challenge-r2-report-20261217.txt'
for p in (OUT, SUMMARY, REPORT):
    if os.path.exists(p):
        sys.exit('STOP: already stands: ' + p)
os.makedirs(OUT); os.makedirs(TMP, exist_ok=True)
t0 = time.time()
git = lambda *a: subprocess.run(['git', '--git-dir', GIT] + list(a), check=True, capture_output=True).stdout
job = [j for j in json.load(open(R117, encoding='utf-8'))['jobs'] if j['key'] == 'openai-math-whole'][0]
rows = [r for r in job['rows'] if r['counted'] == 'yes']
listing = git('ls-tree', '-r', COMMIT, '--', 'lean').decode('utf-8', 'replace').split('\n')
blob = {}
for l in listing:
    if '\t' in l:
        meta, path = l.split('\t', 1)
        if path.endswith('.lean'):
            blob[path] = meta.split()[2]
files = sorted(blob)
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")


def header_imports(text):
    mods, depth = [], 0
    for line in text.split('\n'):
        s = line.strip()
        if depth:
            depth = max(0, depth + s.count('/-') - s.count('-/'))
            continue
        if not s or s.startswith('--'):
            continue
        if s.startswith('/-'):
            depth = max(0, s.count('/-') - s.count('-/'))
            continue
        if s in ('module', 'prelude') or s.startswith('module '):
            continue
        m = IMPORT.match(s)
        if m:
            for tok in m.group(1).split():
                if tok.startswith('--'):
                    break
                mods.append(tok.replace('«', '').replace('»', ''))
            continue
        break
    return mods


p = subprocess.Popen(['git', '--git-dir', GIT, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
def feed():
    for f in files:
        p.stdin.write((blob[f] + '\n').encode())
    p.stdin.close()
threading.Thread(target=feed, daemon=True).start()
imports = {}
for f in files:
    head = p.stdout.readline().split()
    data = p.stdout.read(int(head[2])); p.stdout.read(1)
    imports[f] = header_imports(data[:262144].decode('utf-8', 'replace'))
p.wait()
fileset = set(files)
path_of = lambda mod: ('lean/' + mod.replace('.', '/') + '.lean') if ('lean/' + mod.replace('.', '/') + '.lean') in fileset else None
edges = {f: [x for x in (path_of(m) for m in imports[f]) if x] for f in files}


def closure(start):
    seen, todo = {start}, [start]
    while todo:
        for x in edges.get(todo.pop(), []):
            if x not in seen:
                seen.add(x); todo.append(x)
    return seen


rows_by_file = collections.defaultdict(list)
for r in rows:
    rows_by_file[r['path']].append(r)
chals = sorted(f for f in git('ls-tree', '-r', '--name-only', COMMIT, '--', 'lean/ComparatorChallenges').decode().split('\n') if f.endswith('.json'))
plan = []
for c in chals:
    d = json.loads(git('show', '%s:%s' % (COMMIT, c)))
    sol = path_of(d.get('solution_module', '') or '')
    if not sol:
        continue
    cl = closure(sol)
    inrows = [r for f in cl for r in rows_by_file.get(f, [])]
    if inrows:
        plan.append((c.split('/')[-1][:-5], sol, sorted(cl), d.get('theorem_names', []), inrows))
print('challenges: %d; with counted lines in the files their solution module imports: %d; seconds so far: %.0f' % (len(chals), len(plan), time.time() - t0), flush=True)
per, line_best = [], {}
RANK = {'sure': 0, 'unsure': 1, 'no': 2}
for n, (name, sol, cl, mains, inrows) in enumerate(plan, 1):
    lst = TMP + name + '.files.txt'
    open(lst, 'w', encoding='utf-8').write('\n'.join(cl) + '\n')
    rj = TMP + name + '.rules.json'
    json.dump({'jobs': [dict(key='openai-math-whole', label="OpenAI's repository named math, challenge %s, the files its solution module imports" % name, rows=inrows)]}, open(rj, 'w', encoding='utf-8'))
    rep, res = OUT + '%s-r8-report-20261217.txt' % name, OUT + '%s-r8-results-20261217.json' % name
    t = time.time()
    r = subprocess.run([sys.executable, '-I', WALK, GIT, COMMIT, '@' + lst, rj, 'openai-math-whole', rep, res] + mains, capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(res):
        per.append(dict(challenge=name, solution=sol, files=len(cl), ok=False, error=(r.stderr or '')[-300:]))
        print('%3d/%d %s: FAILED' % (n, len(plan), name), flush=True)
        continue
    d = json.load(open(res, encoding='utf-8'))
    L = d['lines']
    sure = sum(x['reached'] and not x['ambiguous'] for x in L)
    unsure = sum(x['reached'] and x['ambiguous'] for x in L)
    per.append(dict(challenge=name, solution=sol, files=len(cl), mains=len(mains), lines=len(L), sure=sure, unsure=unsure, not_reached=len(L) - sure - unsure, ok=True, seconds=round(time.time() - t)))
    for x in L:
        k = (x['path'], x['line'])
        v = 'sure' if x['reached'] and not x['ambiguous'] else ('unsure' if x['reached'] else 'no')
        if k not in line_best or RANK[v] < RANK[line_best[k][0]]:
            line_best[k] = (v, x['group'])
    print('%3d/%d %s: files %d, lines %d, sure %d, not sure %d, not reached %d, %d s' % (n, len(plan), name, len(cl), len(L), sure, unsure, len(L) - sure - unsure, time.time() - t), flush=True)
allrows = {(r['path'], r['line']): r['group'] for r in rows}
tally = collections.Counter(v for v, g in line_best.values())
outside = [k for k in allrows if k not in line_best]
bygroup = collections.defaultdict(collections.Counter)
for k, g in allrows.items():
    bygroup[g][line_best[k][0] if k in line_best else 'in no challenge\'s imported files'] += 1
ok = [x for x in per if x['ok']]
summary = dict(commit=COMMIT, challenges=len(chals), walked=len(plan), walked_ok=len(ok), counted=len(rows),
               lines_reached_sure=tally['sure'], lines_reached_only_unsure=tally['unsure'], lines_not_reached_in_any=tally['no'],
               lines_in_no_imported_files=len(outside), challenges_reaching_sure=sum(1 for x in ok if x['sure']),
               challenges_reaching_any=sum(1 for x in ok if x['sure'] or x['unsure']), by_group={g: dict(c) for g, c in bygroup.items()}, per_challenge=per,
               seconds=round(time.time() - t0))
json.dump(summary, open(SUMMARY, 'x', encoding='utf-8'), indent=1)
lines = ['OPENAI\'S REPOSITORY NAMED math, WALKED BY NAME ONE CHALLENGE AT A TIME   [walk_openai_math_challenge_by_challenge-r2-20261217.py]',
         'commit %s; challenge files %d; walked (their imported files hold a counted line) %d, of which ran to the end %d' % (COMMIT, len(chals), len(plan), len(ok)),
         'counted lines %d: reached by at least one challenge along ties that are sure %d; reached only through a tie that is not sure %d; in imported files but not reached by name %d; in no challenge\'s imported files %d'
         % (len(rows), tally['sure'], tally['unsure'], tally['no'], len(outside)),
         'challenges whose theorems reach at least one counted line along ties that are sure: %d; along any tie: %d' % (summary['challenges_reaching_sure'], summary['challenges_reaching_any']),
         'by kind: ' + '; '.join('%s: %s' % (g, ', '.join('%s %d' % kv for kv in sorted(c.items()))) for g, c in sorted(bygroup.items())),
         '', 'each challenge walked (files read, counted lines in them, reached along sure ties, only through a tie that is not sure, not reached):']
for x in per:
    lines.append('  %s  %s' % (x['challenge'], ('files %d, lines %d, sure %d, not sure %d, not reached %d' % (x['files'], x['lines'], x['sure'], x['unsure'], x['not_reached'])) if x['ok'] else 'FAILED'))
lines.append('seconds: %d' % summary['seconds'])
open(REPORT, 'x', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines[:6]))
print('DONE')
