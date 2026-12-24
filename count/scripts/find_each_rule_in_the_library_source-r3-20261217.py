#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
find_each_rule_in_the_library_source-r3-20261217.py

WHAT IT DOES
  For each rule name given in a JSON list, it finds where the library Mathlib states the rule, at
  one revision of the library, read out of a packed git copy with "git grep" and "git show"
  (nothing of the library is run). For every statement found it prints:
     the full name (the name space worked out from the "namespace" and "end" lines above it),
     the file and the line number,
     whether the rule carries the mark @[simp], which hands it to the simplifier (the mark on the
        lines just above the statement, on its own line, or in an "attribute [simp] <name>" line
        anywhere in the library),
     the statement itself, from its first line up to ":=" (at most eight lines).
  A name that is stated nowhere in the library is reported as that, so that the count script
  does not search for a name that does not exist.

  Revision 2 also finds a rule that the library states without the words "theorem" or "lemma":
  a rule made by the mark @[to_additive] from the line below it (tsum_eq_zero_of_not_summable is
  made that way from tprod_eq_one_of_not_multipliable), and a rule stated with "alias". It also
  reads the rules of Lean's own core library (the checker's library, below Mathlib) out of the
  files given with --core, at one tagged version of Lean.

  Revision 3 reads the simplifier mark of a rule made by "alias" or "@[to_additive]" from that
  line and the line above it only: revision 2 also read the line below, and so gave the alias
  tsub_eq_zero_of_le the mark @[simp] of the next rule in the file (tsub_self).

USAGE
  python3 -I this.py <mathlib git dir> <commit> <rules.json> <report.txt> <results.json>
      [--core <lean4 git dir> <tag> <file,file,...>]

  rules.json is a list of {"name": base name, "group": ..., "says": plain words, "kind": "A" or "B"}.

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Typed by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 17 December 2026 (Response 124).
"""
import json
import re
import subprocess
import sys

GIT, COMMIT, RULES, OUT, JOUT = sys.argv[1:6]
CORE = sys.argv[sys.argv.index('--core') + 1:sys.argv.index('--core') + 4] if '--core' in sys.argv else None
rules = json.load(open(RULES, encoding='utf-8'))
L = []


def P(s=''):
    L.append(s)
    print(s, flush=True)


def git(*args):
    return subprocess.run(['git', '--git-dir=' + GIT] + list(args), capture_output=True, text=True).stdout


FILE_CACHE = {}


def lines_of_file(path):
    if path not in FILE_CACHE:
        FILE_CACHE[path] = git('show', COMMIT + ':' + path).split('\n')
    return FILE_CACHE[path]


def namespace_at(lines, k):
    """The name space in force at line k (1-based), from namespace / section / end lines above it."""
    stack = []
    for line in lines[:k - 1]:
        m = re.match(r'^\s*namespace\s+([\w.\'ℝℂℕℤℚ]+)', line)
        if m:
            for part in m.group(1).split('.'):
                stack.append(('ns', part))
            continue
        m = re.match(r'^\s*(?:noncomputable\s+)?section\b\s*([\w.\']*)', line)
        if m:
            stack.append(('sec', m.group(1)))
            continue
        m = re.match(r'^\s*end\b\s*([\w.\'ℝℂℕℤℚ]*)', line)
        if m:
            name = m.group(1)
            if name and '.' in name:
                for _ in name.split('.'):
                    if stack:
                        stack.pop()
            elif stack:
                stack.pop()
    return '.'.join(p for kind, p in stack if kind == 'ns')


DECL_HEAD = r"^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|noncomputable|nonrec|public|scoped)[[:space:]]+)*(theorem|lemma)[[:space:]]+([[:alnum:]_.'ℝℂ]+\.)?"
results = []
P('WHERE THE LIBRARY STATES EACH RULE, AND WHETHER THE SIMPLIFIER CARRIES IT')
P('Script: find_each_rule_in_the_library_source-r3-20261217.py; library: Mathlib, revision %s of %s'
  % (COMMIT[:8], git('log', '-1', '--format=%ci', COMMIT).strip()))
P('read out of the packed copy %s with git grep and git show; nothing of the library was run' % GIT.split('/')[-1])
for r in rules:
    name = r['name']
    pattern = DECL_HEAD + name + "([^[:alnum:]_'ℝℂ]|$)"
    out = git('grep', '-n', '-E', pattern, COMMIT, '--', 'Mathlib')
    found = []
    for hit in out.strip().split('\n'):
        if not hit.strip():
            continue
        _, path, k, text = hit.split(':', 3)
        k = int(k)
        lines = lines_of_file(path)
        m = re.search(r"(theorem|lemma)\s+([\w.'ℝℂ]+)", text)
        written = m.group(2) if m else name
        if written.split('.')[-1] != name:
            continue
        ns = namespace_at(lines, k)
        full = written if written.startswith('_root_.') else ((ns + '.' + written) if ns else written)
        full = full.replace('_root_.', '')
        # attributes: this line and the lines just above that start with @[ or are part of a docstring end
        attrs = []
        j = k - 2
        while j >= 0 and (lines[j].strip().startswith('@[') or lines[j].strip().endswith(']') and lines[j].strip().startswith('@')):
            attrs.append(lines[j].strip())
            j -= 1
        attrs.append(text.strip())
        simp = any(re.search(r'@\[[^\]]*\bsimp\b', a) for a in attrs)
        stmt = []
        for line in lines[k - 1:k + 7]:
            stmt.append(line.rstrip())
            if ':=' in line or line.strip().endswith(':= by') or ' where' in line:
                break
        statement = ' '.join(s.strip() for s in stmt)
        statement = statement.split(':=')[0].strip()
        found.append(dict(full_name=full, path=path, line=k, simp_mark=simp, statement=statement))
    # a rule made by @[to_additive NAME] above another rule, or by @[to_additive] when the name is the additive twin
    made = git('grep', '-n', '-E', r"(to_additive[^]]*[[:space:]]" + name + r"([^[:alnum:]_']|$)|^[[:space:]]*alias[[:space:]].*[^[:alnum:]_'.]" + name + r"([^[:alnum:]_']|$))", COMMIT, '--', 'Mathlib')
    for hit in made.strip().split('\n'):
        if not hit.strip():
            continue
        _, path, k, text = hit.split(':', 3)
        k = int(k)
        lines = lines_of_file(path)
        ns = namespace_at(lines, k)
        stmt = ' '.join(x.strip() for x in lines[k - 1:k + 2])
        own = ' '.join(x.strip() for x in lines[max(0, k - 2):k])  # the line itself and the line above it, never the lines below
        found.append(dict(full_name=((ns + '.') if ns else '') + name, path=path, line=k, simp_mark=bool(re.search(r'@\[[^\]]*\bsimp\b', own)),
                          statement='made by: ' + stmt.split(':=')[0].strip()))
    for twin in r.get('made_from', []):
        hits = git('grep', '-n', '-E', DECL_HEAD + twin + "([^[:alnum:]_'ℝℂ]|$)", COMMIT, '--', 'Mathlib')
        for hit in hits.strip().split('\n'):
            if not hit.strip():
                continue
            _, path, k, text = hit.split(':', 3)
            k = int(k)
            lines = lines_of_file(path)
            above = lines[k - 2].strip() if k >= 2 else ''
            if above.startswith('@[') and 'to_additive' in above:
                ns = namespace_at(lines, k)
                found.append(dict(full_name=((ns + '.') if ns else '') + name, path=path, line=k, simp_mark=bool(re.search(r'\bsimp\b', above)),
                                  statement='made by the mark %s on the line above: %s' % (above, text.strip().split(':=')[0])))
    # attribute [simp] lines anywhere
    later = git('grep', '-n', '-E', r"^[[:space:]]*attribute[[:space:]]*\[[^]]*simp[^]]*\][[:space:]]+.*" + name + r"([^[:alnum:]_']|$)", COMMIT, '--', 'Mathlib')
    later = [h.split(':', 3) for h in later.strip().split('\n') if h.strip()]
    results.append(dict(r, found=found, attribute_simp_lines=[dict(path=h[1], line=int(h[2]), text=h[3].strip()) for h in later]))
    P('')
    P('%s   [%s; kind %s]  %s' % (name, r['group'], r['kind'], r['says']))
    if not found:
        P('   stated nowhere in the library at this revision under this name')
    for f in found:
        P('   %s   %s, line %d   simplifier mark: %s' % (f['full_name'], f['path'], f['line'], 'yes' if f['simp_mark'] else 'no'))
        P('      %s' % f['statement'][:400])
    for h in later:
        P('   also handed to the simplifier by: %s, line %s: %s' % (h[1], h[2], h[3].strip()[:200]))
CORE_RESULTS = []
if CORE:
    CGIT, TAG, FILES = CORE[0], CORE[1], CORE[2].split(',')
    P('')
    P("LEAN'S OWN CORE LIBRARY, version %s, read out of the packed copy %s with git show" % (TAG, CGIT.split('/')[-1]))
    want = [r['name'] for r in rules]
    for f in FILES:
        text = subprocess.run(['git', '--git-dir=' + CGIT, 'show', TAG + ':' + f], capture_output=True, text=True).stdout.split('\n')
        for k, line in enumerate(text, 1):
            m = re.match(r"^\s*(@\[[^\]]*\]\s*)*((?:protected|private|nonrec)\s+)*(theorem|lemma)\s+([\w.']+)", line)
            if m and m.group(4).split('.')[-1] in want:
                ns = namespace_at(text, k)
                full = ((ns + '.') if ns else '') + m.group(4)
                simp = bool(re.search(r'@\[[^\]]*\bsimp\b', line)) or (k >= 2 and bool(re.search(r'@\[[^\]]*\bsimp\b', text[k - 2])))
                CORE_RESULTS.append(dict(full_name=full, path=f, line=k, simp_mark=simp, statement=line.strip().split(':=')[0]))
                P('   %s   %s, line %d   simplifier mark: %s' % (full, f, k, 'yes' if simp else 'no'))
                P('      %s' % line.strip().split(':=')[0][:300])
json.dump(dict(core=dict(tag=CORE[1], results=CORE_RESULTS) if CORE else None, script='find_each_rule_in_the_library_source-r3-20261217.py', library_commit=COMMIT, rules=results),
          open(JOUT, 'x', encoding='utf-8'), ensure_ascii=False, indent=1)
P('')
P('names searched: %d; stated at least once: %d; stated nowhere: %d' % (len(results), sum(1 for r in results if r['found']),
                                                                       sum(1 for r in results if not r['found'])))
P('statements found: %d; of them marked for the simplifier: %d' % (sum(len(r['found']) for r in results),
                                                                  sum(1 for r in results for f in r['found'] if f['simp_mark'])))
open(OUT, 'x', encoding='utf-8').write('\n'.join(L) + '\n')
