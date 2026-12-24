#!/usr/bin/env python3
"""
run_the_trace_on_every_release-r1-20261221.py

Runs trace_main_theorems_to_the_rule_lines_through_the_source-r9-20261221.py on the releases of the register, one after
the other. For each release it takes the main theorems from the release's own files (the comparator files that name the
theorems its makers give the checking tool; for Andrew Sutherland's edition, the theorems written in its files
Statements/...Proved....lean; for a release with neither, its end results), reads only the files that the main
theorems' files import (followed through the import lines, inside the release), and hands the trace the list of the
library's declaration names that Lean v4.34.0-rc2 printed for Mathlib at commit 85e3a25e on 21 December 2026.
Usage: python3 -I this.py <job key> [<job key> ...]      (no key: lists the jobs)
Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 21 December 2026 (Response 151), under the direction of
Grimm Oracular Δαίμων, who asked that the way from each main theorem to the rule lines be traced and confirmed.
"""
import json, os, re, subprocess, sys, time

W = '/home/claude/work/'
TRACE = W + 'r151/scripts/trace_main_theorems_to_the_rule_lines_through_the_source-r9-20261221.py'
OUT = W + 'r151/out/trace/'
SCOPES = W + 'r151/build/scopes/'
LIB = W + 'r151/build/library_declaration_names-from-lean-v4.34.0-rc2-with-mathlib-85e3a25e-20261221.txt'
C2 = W + 'r124/out/count_r2/rule_lines-%s-%s-r2-20261217.csv'
C3 = W + 'r150/out/count_r3/rule_lines-%s-%s-r3-20261219.csv'
NSE = W + 'r83/build/final_run/lean_proofs_download/openai_NavierStokesAndEuler_git'
RH = W + 'r83/build/final_run/lean_proofs_download/leanprover_community_riemann_hypothesis_git'
AB = W + 'r83/build/final_run/lean_proofs_download/tristanbuckmaster_navier_stokes_git'
OAI = W + 'r91/download/openai_math/.git'
ANT = W + 'r106/download/anthropics_formal-math.git'
SUT = W + 'r150/untrusted/alpoge-anon-claude.git'
COV = W + 'r150/untrusted/code-verification-all-versions.git'
AB_NAMES = None
git = lambda g, *a: subprocess.run(['git', '--git-dir', g] + list(a), check=True, capture_output=True).stdout.decode('utf-8', 'replace')

# key, label, git copy, commit, folder, where the main theorems come from, the count's file of rule lines
JOBS = [
    ('openai-navier-stokes', "OpenAI, Navier-Stokes (repository NavierStokesAndEuler, folder NavierStokes)", NSE, 'f9e8bc5b38b6e212696e8a30e3e91517af887bbd', '', ['ComparatorChallenges/NavierStokes.json'], C2 % ('openai-navier-stokes', 'f9e8bc5b')),
    ('openai-euler', "OpenAI, Euler (repository NavierStokesAndEuler, folder Euler)", NSE, 'f9e8bc5b38b6e212696e8a30e3e91517af887bbd', '', ['ComparatorChallenges/Euler.json'], C2 % ('openai-euler', 'f9e8bc5b')),
    ('riemann-community-main', "The Riemann proof, community repository, main branch", RH, '9b603cc6', '', ['comparator.json'], C2 % ('riemann-community-main-newest-version', '9b603cc6')),
    ('alpoge-buckmaster-navier-stokes', "Alpoge and Buckmaster, Navier-Stokes", AB, 'ad53419d', 'lean', ['lean/comparator.json', 'lean/comparator-cell-layer.json', 'lean/comparator-certificate.json', 'lean/comparator-fractional-cell-system.json', 'lean/comparator-fractional-certificate.json', 'lean/comparator-fractional.json'], C2 % ('alpoge-buckmaster-navier-stokes', 'ad53419d')),
    ('openai-math-beal-fermat', "OpenAI, math repository: Beal and Fermat", OAI, 'd8a83e95', 'lean', ['lean/ComparatorChallenges/Beal.json', 'lean/ComparatorChallenges/FermatLastTheorem.json'], C2 % ('openai-math-whole', 'd8a83e95')),
    ('openai-math-extended-riemann', "OpenAI, math repository: extended Riemann hypothesis", OAI, 'd8a83e95', 'lean', ['lean/ComparatorChallenges/ExtendedRiemannHypothesis.json'], C2 % ('openai-math-whole', 'd8a83e95')),
    ('openai-ten-proofs', "OpenAI, ten-proofs", W + 'r106/download/openai_ten-proofs.git', '94bc0feb', '', 'ComparatorChallenges/', C2 % ('openai-ten-proofs', '94bc0feb')),
    ('yang-mills-openai-submission', "Yang-Mills, the submission of 28 October 2026", W + 'r106/download/yang_mills_OpenAI-YM-20261028.git', '3456e5e7', '', ['comparator.json'], C2 % ('yang-mills-openai-submission', '3456e5e7')),
    ('anthropic-zeta23', "Anthropic, formal-math: zeta23", ANT, '6bb031d7', 'zeta23', ['zeta23/comparator.json', 'zeta23/comparator-xiprime.json'], C2 % ('anthropic-formal-math-zeta23', '6bb031d7')),
    ('anthropic-eth', "Anthropic, formal-math: eth", ANT, '6bb031d7', 'eth', ['eth/comparator.json'], C2 % ('anthropic-formal-math-eth', '6bb031d7')),
    ('anthropic-vp-vnp', "Anthropic, formal-math: vp-vnp", ANT, '6bb031d7', 'vp-vnp', ['vp-vnp/comparator.json'], C2 % ('anthropic-formal-math-vp-vnp', '6bb031d7')),
    ('anthropic-3sum-apsp', "Anthropic, formal-math: 3sum-apsp", ANT, '6bb031d7', '3sum-apsp', ['3sum-apsp/comparator-endstatement.json', '3sum-apsp/comparator-paperstatements.json'], C2 % ('anthropic-formal-math-3sum-apsp', '6bb031d7')),
    ('anthropic-lattices', "Anthropic, formal-math: lattices", ANT, '6bb031d7', 'lattices', ['lattices/comparator-machine.json', 'lattices/comparator-paper1.json', 'lattices/comparator-papers2to4.json'], C2 % ('anthropic-formal-math-lattices', '6bb031d7')),
    ('anthropic-isp-hilbert-spaces', "Anthropic, formal-math: isp-hilbert-spaces", ANT, '6bb031d7', 'isp-hilbert-spaces', ['isp-hilbert-spaces/comparator.json'], C2 % ('anthropic-formal-math-isp-hilbert-spaces', '6bb031d7')),
    ('deepmind-alphaproof-nexus', "Google DeepMind, AlphaProof Nexus results", W + 'r106/download/google-deepmind_alphaproof-nexus-results.git', '0647711a', '', '--roots', C2 % ('deepmind-alphaproof-nexus', '0647711a')),
    ('deepmind-alphaproof-code', "Google DeepMind, AlphaProof Code (repository code-verification), newest version", COV, 'd0650dd3', '', ['comparator/computational.json', 'comparator/symbolic.json'], C3 % ('deepmind-code-verification-d0650dd3', 'd0650dd3')),
]
for nn in ['%02d' % k for k in range(1, 16)]:
    JOBS.append(('sutherland-edition-' + nn, "Alpoge, Anonymous and Claude, Andrew Sutherland's readable edition, project " + nn, SUT, '91ea0fd9', 'PROJECT:' + nn,
                 r"/Statements/[^/]*Proved[^/]*\.lean$", C3 % ('sutherland-edition-' + nn, '91ea0fd9')))
BSDCSV = W + 'r151/build/rule_lines-openai-math-14-december-whole-folder-plus-the-seven-folders-of-19-december-r1-20261221.csv'
for nm, title in [('BSD', 'the Birch and Swinnerton-Dyer rank conjecture over Q'), ('FunctionFieldBSD', 'Birch and Swinnerton-Dyer over function fields'),
                  ('ShaAV', 'finiteness of Tate-Shafarevich groups of abelian varieties'), ('ShaFiniteness', 'finiteness of Tate-Shafarevich groups of elliptic curves'),
                  ('TateDivisorsSurface', 'the Tate conjecture for divisors')]:
    JOBS.append(('openai-math-19dec-' + nm, "OpenAI, math repository, release of 19 December 2026: " + title, OAI, '25d68c071b4859f800ddbe07a3d51f37830104d2', 'lean',
                 ['lean/ComparatorChallenges/%s.json' % nm], BSDCSV))
JOBS.append(('riemann-first-release-first-version', "The Riemann proof, first release, first version", RH, '40e56bab', '', 'NAME:riemannHypothesis', C2 % ('riemann-first-release-first-version', '40e56bab')))

IMPORT = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([^\s]+)", re.M)


def closure(g, commit, folder, start_files, key):
    """The files of the release that the start files import, followed through the import lines. A module name is tied to
    the file whose path ends in the module's path; of several such files, the one nearest to the importing file."""
    listing = [p for p in git(g, 'ls-tree', '-r', '--name-only', commit, *(['--', folder] if folder else [])).split('\n') if p.endswith('.lean')]
    by_tail = {}
    for p in listing:
        parts = p[:-5].split('/')
        for k in range(len(parts)):
            by_tail.setdefault('/'.join(parts[k:]), []).append(p)
    proc = subprocess.Popen(['git', '--git-dir', g, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def text(p):
        proc.stdin.write(('%s:%s\n' % (commit, p)).encode())
        proc.stdin.flush()
        size = int(proc.stdout.readline().split()[2])
        data = proc.stdout.read(size)
        proc.stdout.read(1)
        return data.decode('utf-8', 'replace')

    def common(a, b):
        n = 0
        for x, y in zip(a.split('/'), b.split('/')):
            if x != y:
                break
            n += 1
        return n
    seen, stack, unknown = set(), list(start_files), 0
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        head = text(p)[:200000]
        for m in IMPORT.findall(head):
            cand = by_tail.get(m.replace('.', '/').replace('«', '').replace('»', ''))
            if not cand:
                unknown += 1
                continue
            best = max(cand, key=lambda c: (common(c, p), -len(c)))
            if best not in seen:
                stack.append(best)
    proc.stdin.close()
    os.makedirs(SCOPES, exist_ok=True)
    path = SCOPES + key + '.txt'
    open(path, 'w', encoding='utf-8').write('\n'.join(sorted(seen)) + '\n')
    return path, len(seen), len(listing), by_tail


KEYS = sys.argv[1:]
if not KEYS:
    for j in JOBS:
        print(j[0])
    sys.exit(0)
os.makedirs(OUT, exist_ok=True)
summary = []
for key, label, g, commit, folder, src, rulecsv in [j for j in JOBS if j[0] in KEYS]:
    t = time.time()
    if folder.startswith('PROJECT:'):
        top = [x for x in git(g, 'ls-tree', '--name-only', commit, 'projects/').split('\n') if x.startswith('projects/' + folder[8:] + '-')]
        folder = top[0]
    listing = [p for p in git(g, 'ls-tree', '-r', '--name-only', commit, *(['--', folder] if folder else [])).split('\n') if p.endswith('.lean')]
    mains, start = [], None
    if src == '--roots':
        mains, scope = ['--roots'], (folder or '.')
    elif src == 'NAMES':
        res8 = json.load(open(W + 'r123/out/lean_reach/which_rule_lines_alpoge-buckmaster-navier-stokes_reaches-r8-results-20261217.json', encoding='utf-8'))
        mains, scope = list(res8.get('mains') or res8.get('main_theorems')), folder
    elif isinstance(src, str) and src.startswith('NAME:'):
        mains, scope = [src[5:]], (folder or '.')
    elif isinstance(src, str) and src.endswith('$'):
        rx = re.compile(src)
        start = [p for p in listing if rx.search(p)]
        mains = ['--mains-in', src]
    else:
        paths = src if isinstance(src, list) else [p for p in git(g, 'ls-tree', '-r', '--name-only', commit, '--', src).split('\n') if p.endswith('.json')]
        mods = []
        for p in paths:
            d = json.loads(git(g, 'show', '%s:%s' % (commit, p)))
            for n in d.get('theorem_names', []):
                if n not in mains:
                    mains.append(n)
            if d.get('solution_module'):
                mods.append(d['solution_module'])
        tails = {}
        for p in listing:
            parts = p[:-5].split('/')
            for k in range(len(parts)):
                tails.setdefault('/'.join(parts[k:]), []).append(p)
        start = []
        for m in mods:
            c = tails.get(m.replace('.', '/'))
            if c:
                start.append(min(c, key=len))
        if not start:
            start = None
    if start:
        scope_file, n_in, n_all, _ = closure(g, commit, folder, start, key)
        scope, scope_note = '@' + scope_file, '%d of the %d Lean files of the folder %s, the ones the main theorems\' files import' % (n_in, n_all, folder or '(the whole repository)')
    else:
        scope_note = 'every Lean file of the folder %s (%d)' % (scope, len(listing))
    rep = OUT + 'trace_through_the_source-%s-r9-report-20261221.txt' % key
    res = OUT + 'trace_through_the_source-%s-r9-results-20261221.json' % key
    for f in (rep, res):
        if os.path.exists(f):
            os.remove(f)
    print('tracing', key, 'commit', commit[:8], scope_note, 'mains', len(mains) if mains[0][:2] != '--' else mains, flush=True)
    env = dict(os.environ, TRACE_LIBNAMES=LIB)
    r = subprocess.run([sys.executable, '-I', TRACE, g, commit, scope, rulecsv, label, rep, res] + mains, capture_output=True, text=True, env=env)
    ok = r.returncode == 0 and os.path.exists(res)
    row = dict(key=key, label=label, commit=commit[:8], scope=scope_note, seconds=round(time.time() - t), ok=ok)
    if ok:
        d = json.load(open(res, encoding='utf-8'))
        row.update(files=d['files'], lines=d['lines'], declarations=d['declarations'], mains_found=d['mains_found'], mains_missing=len(d['mains_missing']),
                   rule_lines=d['rule_lines'], by_class=d['by_class'], class_2a=d['class_2a'],
                   certain_chains=[dict(rule=c['rule'], kindA=c['kindA'], links=len(c['links']), path=c['path'], line=c['line'], form=c['form']) for c in d['chains']])
    else:
        row.update(error=(r.stderr or r.stdout)[-600:])
    summary.append(row)
    print(json.dumps({k: v for k, v in row.items() if k not in ('certain_chains', 'label')})[:900], flush=True)
    json.dump(row, open(OUT + 'summary-row-%s-r9-20261221.json' % key, 'w', encoding='utf-8'), indent=1)
print('DONE', len(summary), 'traces;', sum(1 for x in summary if x['ok']), 'ran to the end', flush=True)
