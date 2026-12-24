#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
search_the_releases_for_what_their_makers_write_about_junk_values-r1-20261217.py

For each repository version counted on 17 December 2026 (the list in
repositories_and_versions_searched-r1-20261217.json), it runs git grep, one version at a time, with one
thread and at low priority, for the words junk, totalization (or totalisation), division by zero,
divide by zero and divided by zero, case ignored, in two passes:
   pass 1: every text file outside the Lean proofs (read-me files, notes, rules for contributors and
           agents, scripts, patches, preprints);
   pass 2: the Lean files (.lean), where a hit is a comment, a string or a name.
It writes every hit, with file and line, to one text file, and a count per version and pass to a
report. Nothing of a repository is run.

Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 124), for
Grimm Oracular Δαίμων. MIT License.
"""
import json, os, subprocess, sys
LIST, OUT_HITS, OUT_REPORT = sys.argv[1:4]
PAT = r'junk|totali[sz]ation|division by zero|divide by zero|divided by zero'
repos = json.load(open(LIST, encoding='utf-8'))
hits = open(OUT_HITS, 'x', encoding='utf-8')
rep = []
def P(s=''):
    rep.append(s); print(s, flush=True)
P('WHAT THE MAKERS OF EACH RELEASE WRITE ABOUT JUNK VALUES AND DIVISION BY ZERO, BY GIT GREP')
P('Script: search_the_releases_for_what_their_makers_write_about_junk_values-r1-20261217.py')
P('Pattern (case ignored): ' + PAT)
for r in repos:
    for name, spec in (('outside the Lean files', [':!*.lean']), ('in the Lean files', ['*.lean'])):
        res = subprocess.run(['nice', '-n', '10', 'git', '--git-dir=' + r['git_dir'], 'grep', '--threads', '1', '-I', '-n', '-i', '-E', PAT, r['commit'], '--'] + spec,
                             capture_output=True, text=True)
        lines = [x[len(r['commit']) + 1:] for x in res.stdout.split('\n') if x]
        files = len({x.split(':', 1)[0] for x in lines})
        P('%s at %s, %s: %d lines in %d files' % (r['web'], r['commit'][:8], name, len(lines), files))
        hits.write('== %s at %s, %s: %d lines in %d files\n' % (r['web'], r['commit'][:8], name, len(lines), files))
        for x in lines:
            hits.write(x[:600] + '\n')
        hits.flush()
hits.close()
open(OUT_REPORT, 'x', encoding='utf-8').write('\n'.join(rep) + '\n')
