#!/usr/bin/env python3
"""
which_rule_lines_the_largest_releases_reach_through_imports-r1-20261217.py

For the three releases too large to walk by name in this session (OpenAI's repository named math, whose Lean folder holds
212,302 Lean files; the first release of the Riemann proof in the community repository, 174,793 files; Google DeepMind's
Formal Papers, 43,527 files), this script walks the files each release imports, which is a smaller graph than the graph of
every declaration. It reads the import lines at the head of every Lean file of the release at the counted version, builds
the graph of which file imports which, and walks it from the release's own starting files:

  - OpenAI's repository named math: the solution module that each of its 458 challenge files names (the key
    "solution_module" in lean/ComparatorChallenges/*.json), one walk for each challenge;
  - the Riemann proof's first release: src/Main.lean, the file that states the theorem riemannHypothesis;
  - Formal Papers: PaperLib.lean, the library's top file. The repository's file formalization.yaml describes PaperLib as an
    open-ended library of reusable mathematical infrastructure rather than the formalization of a single fixed source, so
    the library has no one main theorem, and its top file is where a user of the library starts.

For each counted line (the lists of 14 and 16 December 2026), it reports whether the line stands in a file that the
starting file imports, directly or through other files. A file that is imported is a file whose declarations the
checker loads before it checks the starting file; whether a given lemma in it is used by the main theorem is the question
of the walk by name, which is not made here. The report says which of the two each figure is.

Usage: python3 -I this.py
Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 122), under the direction of
Grimm Oracular Δαίμων, who asked that the releases marked "not walked" in the notice of 16 December 2026 be walked.
"""
import collections, json, re, subprocess, sys, threading, time

W = '/home/claude/work/'
OUT = W + 'r122/out/lean_reach/'
R109 = W + 'r109/out/rule_lines/rule_lines_every_release-r1-20261214.json'
R117 = W + 'r117/out/lean/rule_lines/rule_lines_every_release-r2-20261216.json'
JOBS = [
    dict(key='openai-math-whole', rules=R117, git=W + 'r91/download/openai_math/.git', root='lean',
         starts='challenges', label="OpenAI's repository named math, the whole Lean folder"),
    dict(key='riemann-first-release-first-version', rules=R109,
         git=W + 'r83/build/final_run/lean_proofs_download/leanprover_community_riemann_hypothesis_git', root='src',
         starts=['src/Main.lean'], label='the Riemann proof in the community repository, its first release'),
    dict(key='deepmind-formal-papers', rules=R109, git=W + 'r106/download/google-deepmind_formal-papers.git', root='',
         starts=['PaperLib.lean'], label="Google DeepMind's Formal Papers, the library PaperLib"),
]
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")


def git(g, *a):
    return subprocess.run(['git', '--git-dir', g] + list(a), check=True, capture_output=True).stdout


def header_imports(text):
    """The modules named by the import lines at the head of one Lean file (comments and blank lines skipped)."""
    mods, depth, i, n = [], 0, 0, len(text)
    for line in text.split('\n'):
        s = line.strip()
        if depth:
            depth += s.count('/-') - s.count('-/')
            if depth < 0:
                depth = 0
            continue
        if not s or s.startswith('--'):
            continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/')
            if depth < 0:
                depth = 0
            continue
        if s in ('module', 'prelude') or s.startswith('module ') :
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


def read_imports(g, commit, files):
    """Stream every file's blob through one git cat-file process and keep only its import lines."""
    listing = git(g, 'ls-tree', '-r', commit).decode('utf-8', 'replace').split('\n')
    blob = {}
    for l in listing:
        if '\t' in l:
            meta, path = l.split('\t', 1)
            blob[path] = meta.split()[2]
    p = subprocess.Popen(['git', '--git-dir', g, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def feed():
        for f in files:
            p.stdin.write((blob[f] + '\n').encode())
        p.stdin.close()
    threading.Thread(target=feed, daemon=True).start()
    imports, size = {}, 0
    for f in files:
        head = p.stdout.readline().split()
        ln = int(head[2])
        data = p.stdout.read(ln)
        p.stdout.read(1)
        size += ln
        imports[f] = header_imports(data[:262144].decode('utf-8', 'replace'))
    p.wait()
    return imports, size


summary = []
for job in JOBS:
    t0 = time.time()
    rules = [j for j in json.load(open(job['rules'], encoding='utf-8'))['jobs'] if j['key'] == job['key']][0]
    commit = rules['commit']
    rows = [r for r in rules['rows'] if r['counted'] == 'yes']
    names = git(job['git'], 'ls-tree', '-r', '--name-only', commit).decode('utf-8', 'replace').split('\n')
    files = [f for f in names if f.endswith('.lean') and (not job['root'] or f.startswith(job['root'] + '/'))]
    imports, size = read_imports(job['git'], commit, files)
    fileset = set(files)
    pre = (job['root'] + '/') if job['root'] else ''
    def path_of(mod):
        f = pre + mod.replace('.', '/') + '.lean'
        return f if f in fileset else None
    edges = {f: [x for x in (path_of(m) for m in imports[f]) if x] for f in files}
    outside = collections.Counter(m.split('.')[0] for f in files for m in imports[f] if not path_of(m))
    def closure(starts):
        seen, todo = set(starts), list(starts)
        while todo:
            for x in edges.get(todo.pop(), []):
                if x not in seen:
                    seen.add(x); todo.append(x)
        return seen
    rep = []
    w = rep.append
    w("WHICH RULE LINES THE LARGEST RELEASES REACH THROUGH THEIR IMPORTS   [which_rule_lines_the_largest_releases_reach_through_imports-r1-20261217.py]")
    w('release: %s; commit %s; Lean files read: %d (%d bytes of Lean)' % (job['label'], commit[:8], len(files), size))
    w('import lines that name a file of the release: %d; import lines that name a module from outside the release, by its first part: %s'
      % (sum(len(v) for v in edges.values()), ', '.join('%s %d' % kv for kv in outside.most_common(6))))
    row = dict(key=job['key'], commit=commit[:8], files=len(files), bytes=size, counted=len(rows))
    if job['starts'] == 'challenges':
        chal = sorted(f for f in names if f.startswith('lean/ComparatorChallenges/') and f.endswith('.json'))
        per, union, missing = [], set(), []
        rowfiles = collections.defaultdict(list)
        for r in rows:
            rowfiles[r['path']].append(r)
        for c in chal:
            d = json.loads(git(job['git'], 'show', '%s:%s' % (commit, c)))
            sol = path_of(d.get('solution_module', '') or '')
            if not sol:
                missing.append(c); per.append((c, None, 0, [])); continue
            cl = closure([sol])
            union |= cl
            hit = [r for f in cl for r in rowfiles.get(f, [])]
            per.append((c, sol, len(cl), hit))
        reached = [x for x in per if x[3]]
        u = [r for r in rows if r['path'] in union]
        w('challenge files: %d; with a solution module found among the release files: %d' % (len(chal), len(chal) - len(missing)))
        w('challenges whose solution module imports, directly or through other files, at least one file with a counted line: %d of %d' % (len(reached), len(chal)))
        w('counted lines that stand in a file imported by at least one solution module: %d of %d (%s)'
          % (len(u), len(rows), ', '.join('%s %d' % kv for kv in collections.Counter(r['group'] for r in u).most_common())))
        w('')
        w('each challenge, with the counted lines in the files its solution module imports (division / log_zero / integral / sum / derivative):')
        for c, sol, n, hit in per:
            g = collections.Counter(r['group'] for r in hit)
            dv = g['fderiv_zero_of_not_differentiableAt'] + g['deriv_zero_of_not_differentiableAt']
            w('  %s  solution %s  files imported %d  lines %d (%d / %d / %d / %d / %d)' % (c.split('/')[-1], sol or 'not found', n, len(hit),
              g['division'], g['log_zero'], g['integral_undef'], g['tsum_eq_zero_of_not_summable'], dv))
        row.update(challenges=len(chal), challenges_reaching=len(reached), lines_in_imported_files=len(u),
                   groups_in_imported_files=dict(collections.Counter(r['group'] for r in u)),
                   named=[dict(challenge=c.split('/')[-1], solution=sol, lines=len(hit),
                               groups=dict(collections.Counter(r['group'] for r in hit))) for c, sol, n, hit in per])
    else:
        st = [s for s in job['starts'] if s in fileset]
        cl = closure(st)
        u = [r for r in rows if r['path'] in cl]
        g = collections.Counter(r['group'] for r in u)
        w('starting file: %s (found: %s); files it imports, directly or through other files, itself included: %d of %d'
          % (', '.join(job['starts']), 'yes' if st else 'no', len(cl), len(files)))
        w('counted lines that stand in those files: %d of %d (%s)' % (len(u), len(rows), ', '.join('%s %d' % kv for kv in g.most_common())))
        notin = [r for r in rows if r['path'] not in cl]
        for r in notin[:40]:
            w('  not in an imported file: %s, line %d (%s)' % (r['path'], r['line'], r['group']))
        row.update(starting=job['starts'], imported_files=len(cl), lines_in_imported_files=len(u),
                   groups_in_imported_files=dict(g), groups_counted=dict(collections.Counter(r['group'] for r in rows)))
    row['seconds'] = round(time.time() - t0)
    w('seconds: %d' % row['seconds'])
    open(OUT + 'which_rule_lines_%s_reaches_through_imports-r1-report-20261217.txt' % job['key'], 'x', encoding='utf-8').write('\n'.join(rep) + '\n')
    print(json.dumps({k: v for k, v in row.items() if k != 'named'}), flush=True)
    summary.append(row)
json.dump(summary, open(OUT + 'which_rule_lines_the_largest_releases_reach_through_imports-r1-results-20261217.json', 'x', encoding='utf-8'), indent=1)
print('DONE')
