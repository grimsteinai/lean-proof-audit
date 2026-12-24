#!/usr/bin/env python3
"""count_declarations_the_walk_saw_and_missed-r1-20261217.py
Checks a bias in the walk by name of 16 and 17 December 2026 (revisions 2 to 7 of
which_rule_lines_the_main_theorems_reach_by_name): its pattern for the start of a declaration requires the keyword at the
very start of the line, so a declaration written with spaces before it (" theorem foo ...") or with the modifier public,
meta, scoped or local is not seen. For every release walked, this script reads every Lean file at the version walked and
counts the lines the old pattern takes for the start of a declaration and the lines the corrected pattern takes, after the
comments are blanked out as the walk blanks them.
Usage: python3 -I this.py
Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 123). MIT License, (c) 2026 Grimm Oracular Δαίμων."""
import json, re, subprocess, sys, threading
W = '/home/claude/work/'
sys.path.insert(0, W + 'r123/scripts')
OLD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s:({\[⦃]+)?", re.M)
NEW = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|meta|scoped|local)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s:({\[⦃]+)?", re.M)


def strip_comments(s):
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith('--', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif s.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2
        elif depth:
            out.append('\n' if s[i] == '\n' else ' '); i += 1
        else:
            out.append(s[i]); i += 1
    return ''.join(out)


R109 = W + 'r109/out/rule_lines/rule_lines_every_release-r1-20261214.json'
R117 = W + 'r117/out/lean/rule_lines/rule_lines_every_release-r2-20261216.json'
JOBS = [('openai-navier-stokes', W + 'r83/build/final_run/lean_proofs_download/openai_NavierStokesAndEuler_git', 'f9e8bc5b', 'NavierStokes'),
        ('openai-euler', W + 'r83/build/final_run/lean_proofs_download/openai_NavierStokesAndEuler_git', 'f9e8bc5b', 'Euler'),
        ('yang-mills-openai-submission', W + 'r106/download/yang_mills_OpenAI-YM-20261028.git', '3456e5e7', '.'),
        ('openai-ten-proofs', W + 'r106/download/openai_ten-proofs.git', '94bc0feb', '.'),
        ('openai-math-beal', W + 'r91/download/openai_math/.git', 'd8a83e95', 'lean/OAI/NumberTheory/Beal'),
        ('openai-math-extended-riemann', W + 'r91/download/openai_math/.git', '0a7d702b', 'lean/OAI/NumberTheory/ExtendedRiemannHypothesis'),
        ('anthropic-formal-math (all five folders)', W + 'r106/download/anthropics_formal-math.git', '6bb031d7', '.'),
        ('alpoge-buckmaster-navier-stokes', W + 'r83/build/final_run/lean_proofs_download/tristanbuckmaster_navier_stokes_git', 'ad53419d', '.'),
        ('deepmind-alphaproof-nexus', W + 'r106/download/google-deepmind_alphaproof-nexus-results.git', '0647711a', '.'),
        ('riemann-community-main-newest-version', W + 'r83/build/final_run/lean_proofs_download/leanprover_community_riemann_hypothesis_git', '9b603cc6', '.'),
        ('riemann-first-release-first-version', W + 'r83/build/final_run/lean_proofs_download/leanprover_community_riemann_hypothesis_git', '40e56bab', '.'),
        ('openai-math-whole (lean/OAI)', W + 'r91/download/openai_math/.git', 'd8a83e95', 'lean/OAI')]
only = sys.argv[1:]
print('REPORT of count_declarations_the_walk_saw_and_missed-r1-20261217.py')
print('release | Lean files | declaration starts the old pattern sees | the corrected pattern sees | missed by the old pattern | files where the old pattern sees none but the corrected one sees some')
for key, g, commit, scope in JOBS:
    if only and key.split(' ')[0] not in only:
        continue
    try:
        ls = subprocess.run(['git', '--git-dir', g, 'ls-tree', '-r', commit, '--', scope], capture_output=True, check=True).stdout.decode('utf-8', 'replace').split('\n')
    except Exception as e:
        print('%s | could not list: %s' % (key, str(e)[:80])); continue
    blobs = [(l.split('\t', 1)[1], l.split()[2]) for l in ls if '\t' in l and l.endswith('.lean')]
    p = subprocess.Popen(['git', '--git-dir', g, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def feed():
        for _, b in blobs:
            p.stdin.write((b + '\n').encode())
        p.stdin.close()
    threading.Thread(target=feed, daemon=True).start()
    o = n = only_new_files = 0
    for path, b in blobs:
        head = p.stdout.readline().split(); data = p.stdout.read(int(head[2])); p.stdout.read(1)
        s = strip_comments(data.decode('utf-8', 'replace'))
        a, c = len(OLD.findall(s)), len(NEW.findall(s))
        o += a; n += c
        if a == 0 and c > 0:
            only_new_files += 1
    p.wait()
    print('%s | %d | %d | %d | %d | %d' % (key, len(blobs), o, n, n - o, only_new_files), flush=True)
