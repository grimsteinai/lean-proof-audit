#!/usr/bin/env python3
"""
which_rule_lines_the_main_theorems_reach_by_name-r8-20261217.py

What it does
  For one release of a Lean 4 proof, it asks: does the proof of the release's main theorem reach,
  through the names that its proofs write, the lines that write a division-by-zero rule by name?
  It reads every Lean file of the folder at the counted version straight out of the packed git copy
  (nothing is run), and:
  1. finds every declaration (theorem, lemma, def, abbrev, instance, structure, class, inductive),
     with its full name (the namespaces it stands in, followed through `namespace` and `end`), its
     file and its lines;
  2. finds, for each declaration, the declared names its text writes (comments left out). A bare
     name is tied to the declarations of that name; where several declarations share the short name,
     the tie goes to those in the declaration's own namespace or in the namespaces the file opens,
     and where it is still several, the edge is marked ambiguous. A name written after a dot (as in
     h.foo) is tied the same way and marked as dot notation;
  3. walks from each main theorem along those names, breadth first, and gives, for each counted line
     that writes div_zero or inv_zero, the shortest chain of declarations from a main theorem to the
     declaration that holds the line, or says that no chain by name was found.
  What it leaves out: Lean also calls lemmas by attributes (the simplifier's set, instances) without
  writing their names, so a line that no chain reaches by name may still be used; and a short name
  shared by several declarations can give a chain that Lean would not take, which is why such edges
  are marked.

Usage  python3 -I this.py <git dir> <commit> <folder> <rule-lines .json> <job key> <report .txt> <results .json> <main theorem> [<main theorem> ...]

Written by Claude Opus 5.5 (claude-opus-5-5) via claude.ai, 16 December 2026, under the direction of
Grimm Oracular Δαίμων. Revision 2, the same day: the walk is made twice, once along every tie and once
along the sure ties only (an exact or qualified name, a short name that only one declaration has, or a
short name found in the declaration's own namespace or an opened one); a chain of sure ties is the
stronger evidence, and the report gives both. Revision 3, 17 December 2026 (Response 122), by the same model: the walk goes
to every counted line of the release, whichever rule it writes (division by zero, the logarithm of zero, an integral, a sum
or a derivative that does not exist), and the report counts each kind of rule apart; the main theorem may be given as
--roots, which takes every theorem and lemma that no other declaration of the release names (the release's end results),
for a release that publishes no list of its main theorems. Copyright (c) 2026 Grimm Oracular Δαίμων. MIT License.
Revision 4 (17 December 2026, Response 122, Claude Opus 5.5): each file's comments are turned to spaces once, and each
declaration's text is taken from that copy; revisions 2 and 3 made the copy again for every declaration, which took
minutes on a release of a few large files (OpenAI's ten-proofs: 23 files, 21.6 million bytes). The results are the same.
Revision 5 (17 December 2026, Response 122, Claude Opus 5.5): for releases of a billion bytes of Lean, each file is read
twice, one file at a time, in place of holding every file at once: the first reading finds the declarations, the second
the names each one writes; the ties are kept as compact arrays. The walk, the ties and the report are those of revision 4.
Revision 6 (17 December 2026, Response 122, Claude Opus 5.5): the result no longer depends on the order in which Python
lists a set. Where a declaration writes several names that point to the same declaration, the tie kept is the surest
of them (exact, qualified, unique short name, name space, dot, shared short name, in that order); revisions 2 to 5 kept
the first one met, and Python lists a set of names in an order that changes from run to run, so two runs could differ in
a few ties (on OpenAI's Euler folder, 4,274 and 4,283 declarations reached along sure ties). The names are now read in
sorted order and the ties stored in sorted order, so every run gives the same report.
Revision 7 (17 December 2026, Response 122, Claude Opus 5.5): the folder may be given as @<list file>, a file that names
the Lean files to read, one to a line, such as the files that one solution module imports; the walk is that of revision 6.
Revision 8 (17 December 2026, Response 123, Claude Opus 5.5): the pattern for the start of a declaration now allows spaces
before the keyword and the modifiers public, meta, scoped and local, and a section may be marked public or private.
Revisions 2 to 7 saw a declaration only when its keyword stood at the very start of the line, so they missed every
declaration written with spaces before it: on OpenAI's Euler folder 1,491 of 16,294, on Anthropic's formal-math
6,192 of 122,482 (count_declarations_the_walk_saw_and_missed-r1-20261217.py). A missed declaration's text was taken
as part of the declaration before it, and a name that pointed to it could not be followed.
"""
import collections, json, re, subprocess, sys, time

GIT, COMMIT, SCOPE, RULES, JOBKEY, REPORT, RESULTS = sys.argv[1:8]
MAINS = sys.argv[8:]
t0 = time.time()
run = lambda a: subprocess.run(a, check=True, capture_output=True).stdout
if SCOPE.startswith('@'):      # revision 7: a file that lists the Lean files to read, one path to a line (the files a solution module imports)
    LISTED = [x.strip() for x in open(SCOPE[1:], encoding='utf-8') if x.strip()]
    files = LISTED
    SCOPE = '.'
else:
    files = [p for p in run(['git', '--git-dir', GIT, 'ls-tree', '-r', '--name-only', COMMIT, '--', SCOPE]).decode().split('\n') if p.endswith('.lean')]
# read the blobs one at a time, twice (revision 5): a file's text is held only while that file is read
ids = run(['git', '--git-dir', GIT, 'ls-tree', '-r', COMMIT, '--', SCOPE]).decode().split('\n')
blob_of = {}
for l in ids:
    if not l.strip():
        continue
    meta, path = l.split('\t', 1)
    if path.endswith('.lean'):
        blob_of[path] = meta.split()[2]
import threading
from array import array
def stream():
    p = subprocess.Popen(['git', '--git-dir', GIT, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def feed():
        for f in files:
            p.stdin.write((blob_of[f] + '\n').encode())
        p.stdin.close()
    threading.Thread(target=feed, daemon=True).start()
    for f in files:
        head = p.stdout.readline().split()
        data = p.stdout.read(int(head[2])); p.stdout.read(1)
        yield f, data.decode('utf-8', 'replace')
    p.wait()


def strip_comments(s):
    """comments become spaces, so that line numbers and positions stay where they are"""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith('--', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            res.append(' ' * (j - i)); i = j
        elif s.startswith('/-', i):
            depth += 1; res.append('  '); i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1; res.append('  '); i += 2
        elif depth:
            res.append('\n' if s[i] == '\n' else ' '); i += 1
        else:
            res.append(s[i]); i += 1
    return ''.join(res)


DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|meta|scoped|local)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s:({\[⦃]+)?", re.M)
NS_OPEN = re.compile(r"^\s*namespace\s+([^\s]+)", re.M)
NS_END = re.compile(r"^\s*end\s+([^\s]+)\s*$", re.M)
SECTION = re.compile(r"^\s*(?:(?:public|private)\s+)?(?:noncomputable\s+)?section\b\s*([^\s]*)", re.M)
OPEN = re.compile(r"^\s*open\s+(?:scoped\s+)?([^\n(]+)", re.M)
TOK = re.compile(r"[A-Za-z_À-ɏͰ-Ͽᴀ-ᶿ₀-ₜ][\w'À-ɏͰ-Ͽᴀ-ᶿ₀-ₜ!?.]*")

decls = []          # dict(name, short, ns, file, a, b, opens)
CLEAN = {}          # each file's lines with comments turned to spaces, made once (revision 4)
OPC = {}
for p, _text in stream():
    s = strip_comments(_text)
    lines = s.split('\n')
    del _text
    # walk the file line by line to follow namespaces and sections
    stack = []      # ('ns', name) or ('sec', name)
    opens = set()
    starts = []
    for k, line in enumerate(lines, 1):
        m = NS_OPEN.match(line)
        if m:
            for part in m.group(1).split('.'):
                stack.append(('ns', part))
            continue
        m = SECTION.match(line)
        if m and not line.strip().startswith('section_'):
            stack.append(('sec', m.group(1)))
            continue
        m = re.match(r"^\s*end\b\s*([^\s]*)\s*$", line)
        if m:
            name = m.group(1)
            if name:
                parts = name.split('.')
                for _ in parts:
                    if stack:
                        stack.pop()
            elif stack:
                stack.pop()
            continue
        m = OPEN.match(line)
        if m:
            for w in m.group(1).split():
                if re.match(r"^[A-Z][\w.]*$", w):
                    opens.add(w)
            continue
        m = DECL.match(line)
        if m and m.group(2):
            nm = m.group(2)
            ns = '.'.join(x[1] for x in stack if x[0] == 'ns')
            full = nm[len('_root_.'):] if nm.startswith('_root_.') else ((ns + '.' + nm) if ns else nm)
            starts.append((k, full, ns, m.group(1)))
    for idx, (k, full, ns, kind) in enumerate(starts):
        b = starts[idx + 1][0] - 1 if idx + 1 < len(starts) else len(lines)
        decls.append(dict(name=full, short=full.split('.')[-1], ns=ns, file=p, a=k, b=b, kind=kind, opens=OPC.setdefault(tuple(sorted(opens)), tuple(sorted(opens)))))
by_short = collections.defaultdict(list)
by_full = collections.defaultdict(list)
for i, d in enumerate(decls):
    by_short[d['short']].append(i)
    by_full[d['name']].append(i)


def resolve(tok, d):
    """the declarations a written name can mean, and how sure the tie is"""
    if tok in by_full and len(by_full[tok]) == 1:
        return by_full[tok], 'exact'
    parts = tok.split('.')
    # a qualified name: declarations whose full name ends with it
    if len(parts) > 1:
        cands = [i for i in by_short.get(parts[-1], []) if decls[i]['name'] == tok or decls[i]['name'].endswith('.' + tok)]
        if len(cands) == 1:
            return cands, 'qualified'
        if cands:
            return cands, 'ambiguous'
        # dot notation: h.foo, where h is a local name
        cands = by_short.get(parts[-1], [])
        if len(cands) == 1:
            return cands, 'dot'
        return [], None
    cands = by_short.get(tok, [])
    if len(cands) == 1:
        return cands, 'unique short name'
    if not cands:
        return [], None
    pref = []
    nsparts = d['ns'].split('.') if d['ns'] else []
    scopes = ['.'.join(nsparts[:j]) for j in range(len(nsparts), 0, -1)] + list(d['opens'])
    for sc in scopes:
        pref = [i for i in cands if decls[i]['ns'] == sc or decls[i]['name'] == sc + '.' + tok]
        if pref:
            break
    if len(pref) == 1:
        return pref, 'namespace'
    return (pref or cands), 'ambiguous'


HOWS = ['exact', 'qualified', 'unique short name', 'namespace', 'ambiguous', 'dot']
HC = {h: k for k, h in enumerate(HOWS)}
RANK = {'exact': 0, 'qualified': 1, 'unique short name': 2, 'namespace': 3, 'dot': 4, 'ambiguous': 5}   # the surest tie wins (revision 6)
FILE_DECLS = collections.defaultdict(list)
for i, d in enumerate(decls):
    FILE_DECLS[d['file']].append(i)
edges = {}
for p, _text in stream():
    lines_ = strip_comments(_text).split('\n')
    del _text
    for i in FILE_DECLS.get(p, ()):
        d = decls[i]
        body = '\n'.join(lines_[d['a'] - 1:d['b']])
        seen = {}
        for tok in sorted(set(TOK.findall(body))):
            tok = tok.rstrip('.')
            for t in (tok,) + ((tok.split('.')[-1],) if '.' in tok else ()):
                js, how = resolve(t, d)
                for j in js:
                    if j != i and (j not in seen or RANK[how] < RANK[seen[j]]):
                        seen[j] = how
                if js:
                    break
        ks = sorted(seen)
        edges[i] = (array('i', ks), bytes(HC[seen[k]] for k in ks))

rules = json.load(open(RULES, encoding='utf-8'))
job = [j for j in rules['jobs'] if j['key'] == JOBKEY][0]
targets = [r for r in job['rows'] if r['counted'] == 'yes']


def holder(path, line):
    c = [i for i in FILE_DECLS.get(path, ()) if decls[i]['a'] <= line <= decls[i]['b']]
    return c[-1] if c else None


starts_i = []
if MAINS == ['--roots']:
    named = set(j for e in edges.values() for j in e[0])
    starts_i = [i for i, d in enumerate(decls) if d['kind'] in ('theorem', 'lemma') and i not in named]
    MAINS = ['every theorem and lemma that no other declaration names (%d)' % len(starts_i)]
else:
    for mname in MAINS:
        c = by_full.get(mname, [])
        starts_i += c
# breadth-first walk, keeping the parent and whether the way so far used an ambiguous tie
def walk(ok):
    par = {i: (None, 'start') for i in starts_i}
    q = collections.deque(starts_i)
    while q:
        i = q.popleft()
        for j, hc in zip(*edges.get(i, ((), b''))):
            how = HOWS[hc]
            if j not in par and ok(how):
                par[j] = (i, how)
                q.append(j)
    return par
SURE = ('exact', 'qualified', 'unique short name', 'namespace')
parent_all = walk(lambda how: True)
parent_sure = walk(lambda how: how in SURE)
parent = parent_sure
lines_out = []
P = lambda x='': (lines_out.append(x), print(x))
P('WHICH RULE LINES THE MAIN THEOREMS REACH BY NAME   [which_rule_lines_the_main_theorems_reach_by_name-r8-20261217.py]')
P('release: %s; commit %s; folder %s; Lean files read: %d; declarations found: %d; seconds: %.0f' % (job['label'], COMMIT[:8], SCOPE, len(files), len(decls), time.time() - t0))
P('main theorems: %s; found: %d of %d' % (', '.join(MAINS), len(starts_i), len(MAINS)))
P('declarations reached from them by name: along every tie %d; along the sure ties only %d' % (len(parent_all), len(parent_sure)))
P('')
res = []
for r in targets:
    h = holder(r['path'], r['line'])
    if h is None:
        P('%s, line %d: no declaration found around the line' % (r['path'], r['line'])); continue
    reached_any = h in parent_all
    parent = parent_sure if h in parent_sure else parent_all
    chain, hows, k = [], [], h
    reached = h in parent
    while reached and k is not None:
        chain.append(decls[k]['name']); hows.append(parent[k][1]); k = parent[k][0]
    chain.reverse(); hows.reverse()
    amb = any(x not in SURE + ('start',) for x in hows)
    P('%s, line %d, %s (%s): %s' % (r['path'], r['line'], r['group'], decls[h]['name'], ('REACHED by name, %d steps, %s' % (len(chain) - 1, 'with a tie that is not sure (shared short name or dot notation)' if amb else 'every tie sure')) if reached else 'not reached by name'))
    if reached:
        for step, (nm, how) in enumerate(zip(chain, hows)):
            P('      %s%s%s' % ('  ' * min(step, 12), nm, '' if how == 'start' else '   [tie: %s]' % how))
    res.append(dict(path=r['path'], line=r['line'], group=r['group'], text=r['text'].strip(), holder=decls[h]['name'], reached=reached, ambiguous=amb, chain=chain, ties=hows))
P('')
for g in sorted(set(x['group'] for x in res)) + ['ALL']:
    rr = [x for x in res if g == 'ALL' or x['group'] == g]
    P('%s: counted lines %d; reached from a main theorem along sure ties only %d; reached only through a tie that is not sure %d; not reached by name %d'
      % (g, len(rr), sum(x['reached'] and not x['ambiguous'] for x in rr), sum(x['reached'] and x['ambiguous'] for x in rr), sum(not x['reached'] for x in rr)))
open(REPORT, 'x', encoding='utf-8').write('\n'.join(lines_out) + '\n')
json.dump(dict(job=JOBKEY, commit=COMMIT, scope=SCOPE, mains=MAINS, files=len(files), declarations=len(decls), reached_all=len(parent_all), reached_sure=len(parent_sure), lines=res), open(RESULTS, 'x', encoding='utf-8'), ensure_ascii=False, indent=1)
