#!/usr/bin/env python3
"""aggregate_the_challenge_walks_by_counted_rule-r2-20261217.py
Puts together the walks of OpenAI's repository named math, challenge by challenge, one counted rule at a time, as the
register counts them (a line of code that writes two of the rules is counted once for each, so the 640 counted rules stand
on 630 lines). For each of the 640: whether at least one challenge reaches it along ties that are sure, or only through a
tie that is not sure; or, if no walk reached it, whether it stands in a challenge's imported files (and whether a walk found
a declaration around it) or in none. The runner's own summary counted lines of code, 630, and put two kinds under one label.
Revision 2 (Response 123): reads the walks of revision 8 of the walk script, challenge by challenge.
Usage: python3 -I this.py
Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 122). MIT License, (c) 2026 Grimm Oracular Δαίμων."""
import collections, glob, json, os, sys
W = '/home/claude/work/'
T = W + 'r123/build/openai_math_challenge_by_challenge/'
O = W + 'r123/out/lean_reach/openai-math-challenge-by-challenge-r8/'
OUT = W + 'r123/out/lean_reach/aggregate_the_challenge_walks_by_counted_rule-r2-results-20261217.json'
job = [j for j in json.load(open(W + 'r117/out/lean/rule_lines/rule_lines_every_release-r2-20261216.json', encoding='utf-8'))['jobs'] if j['key'] == 'openai-math-whole'][0]
rows = [(r['path'], r['line'], r['group']) for r in job['rows'] if r['counted'] == 'yes']
best, inclos, inres = {}, set(), set()
RANK = {'sure': 0, 'unsure': 1, 'no': 2}
for rj in sorted(glob.glob(T + '*.rules.json')):
    name = os.path.basename(rj)[:-len('.rules.json')]
    for r in json.load(open(rj, encoding='utf-8'))['jobs'][0]['rows']:
        inclos.add((r['path'], r['line'], r['group']))
    for x in json.load(open(O + '%s-r8-results-20261217.json' % name, encoding='utf-8'))['lines']:
        k = (x['path'], x['line'], x['group'])
        inres.add(k)
        v = 'sure' if x['reached'] and not x['ambiguous'] else ('unsure' if x['reached'] else 'no')
        if k not in best or RANK[v] < RANK[best[k]]:
            best[k] = v
status = {}
for k in rows:
    status[k] = best[k] if k in best else ('no declaration found around the line' if k in inclos else "in no challenge's imported files")
t = collections.Counter(status.values())
g = collections.defaultdict(collections.Counter)
for k, v in status.items():
    g[k[2]][v] += 1
res = dict(counted=len(rows), lines_of_code=len(set((p, l) for p, l, _ in rows)), in_imported_files=sum(1 for k in rows if k in inclos),
           sure=t['sure'], unsure=t['unsure'], not_reached=t['no'], no_declaration_found=t['no declaration found around the line'],
           in_no_imported_files=t["in no challenge's imported files"], by_group={k: dict(v) for k, v in g.items()})
if sum(t.values()) != len(rows) or len(set(rows)) != len(rows):
    sys.exit('STOP: the tally does not add up')
json.dump(res, open(OUT, 'x', encoding='utf-8'), indent=1)
print('REPORT of aggregate_the_challenge_walks_by_counted_rule-r2-20261217.py')
print('counted rules %d on %d lines of code; in at least one challenge\'s imported files %d' % (res['counted'], res['lines_of_code'], res['in_imported_files']))
print('reached by at least one challenge along ties that are sure %d; only through a tie that is not sure %d; in imported files, not reached by name %d; in imported files, no declaration found around the line %d; in no challenge\'s imported files %d'
      % (res['sure'], res['unsure'], res['not_reached'], res['no_declaration_found'], res['in_no_imported_files']))
for k, v in sorted(g.items()):
    print('  %s: %s' % (k, ', '.join('%s %d' % kv for kv in sorted(v.items()))))
