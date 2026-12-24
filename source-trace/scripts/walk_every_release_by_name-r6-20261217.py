#!/usr/bin/env python3
"""
walk_every_release_by_name-r6-20261217.py

Runs which_rule_lines_the_main_theorems_reach_by_name-r8-20261217.py on every release that the notice of 16 December
2026 marked "not walked" and that this session can read in one walk, one after the other. For each release it takes the
main theorems from the release's own comparator files (the lists of theorem names its makers give the checking tool),
read out of the git copy at the counted version; a release with no such list is walked from its end results (--roots).
It writes each walk's report and results, and one summary table.
Usage: python3 -I this.py
Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 122), under the direction of
Grimm Oracular Δαίμων, who asked that the releases marked "not walked" be walked.
Revision 3, the same day: runs revision 4 of the walk (the same results, made in seconds where revision 3 took minutes),
adds the three releases walked on 16 December 2026 for their division lines alone, and walks ten-proofs next to last.
Revision 4, the same day: runs revision 6 of the walk (the surest tie kept, the same report on every run), and adds the
three largest releases, walked by name with the walk's reading of one file at a time: the first release of the Riemann
proof from riemannHypothesis, Formal Papers from its end results, and OpenAI's whole Lean folder from the theorems of
all its challenge files.
Revision 5, the same day: runs only the jobs whose keys are given on the command line, so that two of the largest releases
can be walked at once on the session's two processor cores; each run writes its own summary, named with its keys.
Usage: python3 -I this.py <job key> [<job key> ...]
Revision 6 (Response 123): runs revision 8 of the walk, whose pattern sees declarations written with spaces before them.
"""
import json, os, subprocess, sys, time

W = '/home/claude/work/'
WALK = W + 'r123/scripts/which_rule_lines_the_main_theorems_reach_by_name-r8-20261217.py'
OUT = W + 'r123/out/lean_reach/'
R109 = W + 'r109/out/rule_lines/rule_lines_every_release-r1-20261214.json'
R117 = W + 'r117/out/lean/rule_lines/rule_lines_every_release-r2-20261216.json'
NSE = W + 'r83/build/final_run/lean_proofs_download/openai_NavierStokesAndEuler_git'
ANT = W + 'r106/download/anthropics_formal-math.git'
JOBS = [
    ('openai-euler', R109, NSE, ['ComparatorChallenges/Euler.json']),
    ('anthropic-formal-math-zeta23', R109, ANT, ['zeta23/comparator.json', 'zeta23/comparator-xiprime.json']),
    ('anthropic-formal-math-eth', R109, ANT, ['eth/comparator.json']),
    ('anthropic-formal-math-vp-vnp', R109, ANT, ['vp-vnp/comparator.json']),
    ('anthropic-formal-math-3sum-apsp', R109, ANT, ['3sum-apsp/comparator-endstatement.json', '3sum-apsp/comparator-paperstatements.json']),
    ('deepmind-alphaproof-nexus', R109, W + 'r106/download/google-deepmind_alphaproof-nexus-results.git', '--roots'),
    ('openai-math-beal', R117, W + 'r91/download/openai_math/.git', ['lean/ComparatorChallenges/Beal.json', 'lean/ComparatorChallenges/FermatLastTheorem.json']),
    ('openai-math-extended-riemann', R109, W + 'r91/download/openai_math/.git', ['lean/ComparatorChallenges/ExtendedRiemannHypothesis.json']),
    ('anthropic-formal-math-lattices', R109, ANT, ['lattices/comparator-machine.json', 'lattices/comparator-paper1.json', 'lattices/comparator-papers2to4.json']),
    ('openai-ten-proofs', R109, W + 'r106/download/openai_ten-proofs.git', 'ComparatorChallenges/'),
    ('yang-mills-openai-submission', R109, W + 'r106/download/yang_mills_OpenAI-YM-20261028.git', ['comparator.json']),
    ('openai-navier-stokes', R109, NSE, ['ComparatorChallenges/NavierStokes.json']),
    ('riemann-community-main-newest-version', R117, W + 'r83/build/final_run/lean_proofs_download/leanprover_community_riemann_hypothesis_git', ['comparator.json']),
    ('alpoge-buckmaster-navier-stokes', R109, W + 'r83/build/final_run/lean_proofs_download/tristanbuckmaster_navier_stokes_git', ['Breakdown.breakdown_on_space', 'Breakdown.breakdown_on_torus', 'Breakdown.breakdown_on_space_of_weak', 'Breakdown.CellLayerSystem.breakdownOnSpace_of_cell_system_condition', 'Breakdown.CellLayerSystem.breakdownOnTorus_of_cell_system_condition', 'Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition', 'Breakdown.certificate_orbit', 'Breakdown.ModeWeights.multiplier_density', 'Breakdown.ModeWeights.mode_azimuthal_gain', 'Breakdown.ModeWeights.stretch_mean_bound', 'Breakdown.ModeWeights.multiplierInequality_of_density', 'Breakdown.PieceWeights.piece_multiplier_density', 'Breakdown.PieceWeights.multiplierInequality_of_pieceDensity', 'Breakdown.extended_certificate_orbit', 'Breakdown.CoerciveWeak.extendedCoerciveClause_of_pieceData', 'Breakdown.CellCert.CellSystem.fractional_breakdown_of_cell_system', 'Breakdown.SteadyCert.fracCertificate_profile', 'Breakdown.fractional_breakdown_on_space', 'Breakdown.fractional_breakdown_on_torus']),
    ('riemann-first-release-first-version', R109, W + 'r83/build/final_run/lean_proofs_download/leanprover_community_riemann_hypothesis_git', ['riemannHypothesis']),
    ('deepmind-formal-papers', R109, W + 'r106/download/google-deepmind_formal-papers.git', '--roots'),
    ('openai-math-whole', R117, W + 'r91/download/openai_math/.git', 'lean/ComparatorChallenges/'),
]
git = lambda g, *a: subprocess.run(['git', '--git-dir', g] + list(a), check=True, capture_output=True).stdout.decode('utf-8', 'replace')
summary = []
KEYS = sys.argv[1:]
for key, rules, g, src in [j for j in JOBS if j[0] in KEYS]:
    job = [j for j in json.load(open(rules, encoding='utf-8'))['jobs'] if j['key'] == key][0]
    commit, scope = job['commit'], job['scope'] or '.'
    if src == '--roots':
        mains = ['--roots']
    elif src and isinstance(src, list) and not src[0].endswith('.json'):
        mains = src                       # the theorem names themselves, from an earlier walk of the same release
    else:
        paths = src if isinstance(src, list) else [p for p in git(g, 'ls-tree', '-r', '--name-only', commit, '--', src).split('\n') if p.endswith('.json')]
        mains = []
        for p in paths:
            for n in json.loads(git(g, 'show', '%s:%s' % (commit, p))).get('theorem_names', []):
                if n not in mains:
                    mains.append(n)
    rep, res = OUT + 'which_rule_lines_%s_reaches-r8-report-20261217.txt' % key, OUT + 'which_rule_lines_%s_reaches-r8-results-20261217.json' % key
    t = time.time()
    print('walking', key, 'commit', commit[:8], 'folder', scope, 'mains', len(mains), flush=True)
    r = subprocess.run([sys.executable, '-I', WALK, g, commit, scope, rules, key, rep, res] + mains, capture_output=True, text=True)
    ok = r.returncode == 0 and os.path.exists(res)
    row = dict(key=key, commit=commit[:8], scope=scope, mains=len(mains), seconds=round(time.time() - t), ok=ok)
    if ok:
        d = json.load(open(res, encoding='utf-8'))
        row.update(files=d['files'], declarations=d['declarations'], lines=len(d['lines']),
                   sure=sum(x['reached'] and not x['ambiguous'] for x in d['lines']),
                   unsure=sum(x['reached'] and x['ambiguous'] for x in d['lines']),
                   not_reached=sum(not x['reached'] for x in d['lines']))
    else:
        row.update(error=(r.stderr or r.stdout)[-400:])
    summary.append(row)
    print(json.dumps(row), flush=True)
    json.dump(summary, open(OUT + 'walk_every_release_by_name-r6-summary-%s-20261217.json' % (KEYS[0] if len(KEYS) == 1 else '%d-releases' % len(KEYS)), 'w', encoding='utf-8'), indent=1)
print('DONE', len(summary), 'walks;', sum(1 for x in summary if x['ok']), 'ran to the end', flush=True)
