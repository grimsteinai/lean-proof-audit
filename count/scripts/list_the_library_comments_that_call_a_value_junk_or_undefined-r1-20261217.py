#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
list_the_library_comments_that_call_a_value_junk_or_undefined-r1-20261217.py

WHAT IT DOES
  Searches the text of the library Mathlib, at one revision, for the places where the library's
  own comments say that a value is a "junk" value, or that something is "undefined" while the
  library gives it a value ("mathematically ... undefined", "undefined, but", "ascribes", "junk").
  For each place it prints the file, the line, the comment's line, and the first declaration
  (theorem, lemma, def, instance) that follows the comment within 25 lines, which is usually the
  rule the comment is about. It then lists the declarations by name, once each.

  It reads the library out of a packed git copy with "git grep" and "git show"; nothing is run.

USAGE
  python3 -I this.py <mathlib git dir> <commit> <report.txt> <results.json>

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Typed by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 124).
"""
import json
import re
import subprocess
import sys
from collections import OrderedDict

GIT, COMMIT, OUT, JOUT = sys.argv[1:5]
PATTERN = r"junk|mathematically .{0,40}undefined|undefined, but|ascribes this|is undefined[ ,.]"
L = []


def P(s=''):
    L.append(s)
    print(s, flush=True)


def git(*args):
    return subprocess.run(['git', '--git-dir=' + GIT] + list(args), capture_output=True, text=True).stdout


hits = [h.split(':', 3) for h in git('grep', '-n', '-i', '-E', PATTERN, COMMIT, '--', 'Mathlib').strip().split('\n') if h.strip()]
files = {}
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|local|public)\s+)*(theorem|lemma|def|abbrev|instance|irreducible_def)\s+([^\s:({\[⦃]+)")
rows = []
for _, path, k, text in hits:
    k = int(k)
    if path not in files:
        files[path] = git('show', COMMIT + ':' + path).split('\n')
    lines = files[path]
    decl = ''
    for j in range(k - 1, min(len(lines), k + 25)):
        m = DECL.match(lines[j])
        if m:
            decl = '%s %s (line %d)' % (m.group(1), m.group(2), j + 1)
            break
    rows.append(OrderedDict(path=path, line=k, comment=text.strip()[:240], next_declaration=decl))

P("THE LIBRARY'S OWN COMMENTS THAT CALL A VALUE JUNK OR UNDEFINED")
P('Script: list_the_library_comments_that_call_a_value_junk_or_undefined-r1-20261217.py; library: Mathlib, revision %s of %s'
  % (COMMIT[:8], git('log', '-1', '--format=%ci', COMMIT).strip()))
P('search pattern (case ignored): %s' % PATTERN)
P('lines found: %d, in %d files' % (len(rows), len(set(r['path'] for r in rows))))
P('')
for r in rows:
    P('%s, line %d: %s' % (r['path'], r['line'], r['comment']))
    if r['next_declaration']:
        P('      next declaration: %s' % r['next_declaration'])
names = OrderedDict()
for r in rows:
    if r['next_declaration']:
        names.setdefault(r['next_declaration'].split(' (line')[0], r['path'])
P('')
P('declarations that follow such a comment, once each: %d' % len(names))
for n, p in names.items():
    P('   %s   (%s)' % (n, p))
json.dump(dict(script='list_the_library_comments_that_call_a_value_junk_or_undefined-r1-20261217.py', commit=COMMIT, pattern=PATTERN,
               rows=rows, declarations=list(names)), open(JOUT, 'x', encoding='utf-8'), ensure_ascii=False, indent=1)
open(OUT, 'x', encoding='utf-8').write('\n'.join(L) + '\n')
