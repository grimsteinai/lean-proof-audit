#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
count_google_deepminds_junk_annotations-r1-20261217.py

Google DeepMind's repository formal-papers keeps, in its folder annotations/, one JSON-lines file beside each Lean
module of its library PaperLib (annotations/README.md). The format is the companion format of
mathlib-initiative/literature-links (v1.0.2, Apache-2.0), whose schema (scripts/third_party/literature_links/schema/
companion.schema.json, line 106) has a field named "junk": a list of texts for one declaration. This script reads
every annotation file at one commit out of the packed git copy (git ls-tree and one git cat-file --batch process; nothing
is run), parses each line as JSON, and counts the declarations that carry a "junk" field and the texts in those
fields; it sorts the texts by the operation they name, with plain word patterns (a text can fall under more than one),
and prints the first examples of each. Every count is printed with the patterns that made it.
Usage: python3 -I this.py <git dir> <commit> <report> <results.json>
Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 124), for Grimm Oracular
Δαίμων. MIT License.
"""
import collections, json, re, subprocess, sys
GIT, COMMIT, REPORT, RESULTS = sys.argv[1:5]
ls = subprocess.run(['git', '--git-dir=' + GIT, 'ls-tree', '-r', COMMIT, '--', 'annotations/'], capture_output=True, text=True).stdout.split('\n')
blobs = [(l.split()[2], l.split('\t', 1)[1]) for l in ls if l.strip() and l.split()[1] == 'blob' and l.endswith('.jsonl')]
GROUPS = collections.OrderedDict([
    ('division by zero', r'/\s*0\b|division by zero|divid\w* by zero|div_zero|inv_zero|⁻¹ *= *0|inverse of (?:zero|0)|\bx ?/ ?0'),
    ('logarithm at zero or below', r'\blog\b.*\b0\b|log 0|log_zero|logarithm'),
    ('subtraction of counting numbers cut off at zero', r'truncat\w* subtraction|Nat\.sub|ℕ subtraction|natural(?:-number)? subtraction|tsub|monus'),
    ('size of an infinite set given as zero', r'ncard|encard|Nat\.card|card\b.*infinite|infinite.*\b0\b'),
    ('bounds of sets that have none', r'sSup|sInf|iSup|iInf|supremum|infimum|bddAbove|BddAbove|unbounded'),
    ('derivatives that do not exist', r'deriv|differentiab'),
    ('integrals that do not exist', r'integra'),
    ('sums that do not converge', r'tsum|summab|∑\'|series'),
    ('square roots of negative numbers', r'sqrt|√'),
    ('degree, rank or dimension of zero', r'natDegree|degree|finrank|rank'),
])
decls = texts = 0
files_with = set()
per = collections.Counter()
examples = collections.defaultdict(list)
proc = subprocess.Popen(['git', '--git-dir=' + GIT, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
all_texts = []
for sha, path in blobs:
    proc.stdin.write((sha + '\n').encode()); proc.stdin.flush()
    head = proc.stdout.readline().split()
    size = int(head[2]); data = proc.stdout.read(size); proc.stdout.read(1)
    for line in data.decode('utf-8', 'replace').split('\n'):
        if '"junk"' not in line:
            continue
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        stack = [obj]
        while stack:
            o = stack.pop()
            if isinstance(o, dict):
                if 'junk' in o and isinstance(o['junk'], list):
                    decls += 1; files_with.add(path)
                    decl = (o.get('location') or {}).get('declaration', '')
                    for t in o['junk']:
                        texts += 1
                        all_texts.append((path, decl, t))
                        for g, pat in GROUPS.items():
                            if re.search(pat, t, re.I):
                                per[g] += 1
                                if len(examples[g]) < 3:
                                    examples[g].append((path, decl, t))
                stack.extend(o.values())
            elif isinstance(o, list):
                stack.extend(o)
proc.stdin.close(); proc.wait()
L = []
P = lambda s='': L.append(s) or print(s)
P("GOOGLE DEEPMIND'S ANNOTATIONS OF JUNK VALUES IN ITS LIBRARY PaperLib (repository formal-papers)")
P('Script: count_google_deepminds_junk_annotations-r1-20261217.py; commit ' + COMMIT)
P('annotation files read: {:,}; files with at least one "junk" field: {:,}; declarations that carry a "junk" field: {:,}; texts in those fields: {:,}'.format(len(blobs), len(files_with), decls, texts))
P('')
P('Texts by the operation they name (a text can fall under more than one; the pattern stands after each name):')
for g, pat in GROUPS.items():
    P('   {:<52} {:>6,}   pattern: {}'.format(g, per[g], pat))
P('')
for g in GROUPS:
    for path, decl, t in examples[g]:
        P('   [%s] %s :: %s :: %s' % (g, path, decl, t[:220]))
open(REPORT, 'x', encoding='utf-8').write('\n'.join(L) + '\n')
json.dump(dict(commit=COMMIT, files=len(blobs), files_with_junk=len(files_with), declarations=decls, texts=texts, groups=dict(per),
               all=[dict(path=p, declaration=d, text=t) for p, d, t in all_texts]), open(RESULTS, 'x', encoding='utf-8'), ensure_ascii=False, indent=0)
