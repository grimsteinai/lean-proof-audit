#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
trace_main_theorems_to_the_rule_lines_through_the_source-r9-20261221.py

WHAT IT DOES
  For one release of a Lean 4 proof it traces, through the source text, from the release's main theorems down to
  the lines that write a rule which gives a value to an operation that mathematics leaves without one (a number
  divided by zero, the logarithm of zero, and the others of the list of 74 rules). It reads every Lean file of the
  folder at the counted version straight out of the packed git copy. Nothing of the release is run.

  It is revision 9 of the walk of 17 December 2026 (which_rule_lines_the_main_theorems_reach_by_name, revisions
  2 to 8, by Claude Opus 5.5), written anew on 21 December 2026 so that a chain can be read link by link:

  1. EVERY LINK HAS ITS LINE. For each step "declaration A calls declaration B" the report gives the file and the
     line of A's text where B's name stands, and prints that line. Revision 8 gave the names only.
  2. A NAME IS TIED THE WAY LEAN TIES IT. A written name is looked up in the name spaces the declaration stands in
     (innermost first, its own name's prefix included), then at the root and in the name spaces opened at that
     place (an `open` ends with its section or name space; `open ... in` holds for one declaration). A protected
     declaration is not found by its short name; a private one only in its own file. Revision 8 tied a short name
     to the one declaration that had it anywhere in the release, whether or not that name space was in reach.
     Where a name is followed by a field or a projection (foo.trans, foo.1), the name before it is looked up.
  3. A NAME THAT A LOCAL NAME MAY HIDE IS NOT COUNTED AS SURE. If the declaration's own text binds a name of the
     same spelling (a hypothesis, a variable, a pattern, a field written `name :=`), the tie is marked unsure.
  4. EVERY LINK HAS ITS FORM. A name written as a term (after exact, apply, refine, have, in a calc step, as an
     argument) or in a rewrite list (rw, rwa, rewrite, erw, nth_rw, nth_rewrite) is a step the checker must use:
     an accepted file cannot hold a term that does not check or a rewrite that finds nothing to rewrite. A name
     in the list of a tactic that may leave it unused (simp, simp only, simp_rw, norm_num, field_simp, linarith,
     nlinarith, aesop, grind, omega and the like), or under try, first, repeat, any_goals or all_goals, or after
     <;> (where Lean may reach the tactic with no goal left, and then never runs it), is only OFFERED.
  5. A DECLARATION ENDS WHERE THE NEXT COMMAND BEGINS. An `example`, an unnamed `instance`, a `variable`, an
     `attribute`, a `macro`, a `notation` and the other commands end the declaration before them. Revision 8
     counted their text as part of the declaration above.

  A CERTAIN CHAIN is a chain from a main theorem to the declaration that holds a rule line in which every tie is
  sure (2, 3), every link is a step the checker must use (4), and the rule itself is applied in a rewrite or as
  a term. If the release compiles as its makers state, the main theorem's proof term holds that rule. The last
  word is Lean's own list of what a proof term uses, which this script does not produce: it reads text.

  The rule lines are those of the count of 74 rules (count_every_rule_that_gives_a_value_where_mathematics_gives_
  none, revisions 2 and 3): one CSV row for each line of code that names a rule (path, line, names, kinds, text).

USAGE
  python3 -I this.py <git dir> <commit> <folder or @list file> <rule-lines .csv> <label> <report .txt> <results .json> <main theorem> [...]
  A main theorem is a full name. `--roots` in place of names takes every theorem and lemma that no other
  declaration names. `--mains-file <path>` reads the names from a file, one to a line.
  `--mains-in <regular expression>` takes every theorem and lemma written in a file whose path matches the expression
  (for a release that keeps its end results in files of their own, such as Statements/...Proved....lean).

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 21 December 2026 (Response 151), under the direction
of Grimm Oracular Δαίμων, who asked that the way from each rule line back to the main theorem be traced and
confirmed. It reuses the file reader of revision 8.
"""
import bisect
import collections
import csv
import json
import re
import subprocess
import sys
import threading
import time
from array import array

csv.field_size_limit(10 ** 8)
GIT, COMMIT, SCOPE, RULECSV, LABEL, REPORT, RESULTS = sys.argv[1:8]
MAINS = sys.argv[8:]
if MAINS and MAINS[0] == '--mains-file':
    MAINS = [x.strip() for x in open(MAINS[1], encoding='utf-8') if x.strip()]
MAINS_IN = None
if MAINS and MAINS[0] == '--mains-in':
    MAINS_IN = re.compile(MAINS[1])
    MAINS = ['--mains-in', MAINS[1]]
SCRIPT = 'trace_main_theorems_to_the_rule_lines_through_the_source-r9-20261221.py'
import os
# TRACE_LIBNAMES: a file with the full names of the library's declarations (Mathlib, Lean's core and the other
# packages the release builds on), one to a line. With it, a written name that the library also declares at a place
# Lean looks in is never counted as a sure tie into the release. TRACE_NAMES_ONLY: write the full names of the
# declarations of the files read to that path and stop (this is how the library's list is made).
LIBNAMES = set()
if os.environ.get('TRACE_LIBNAMES'):
    with open(os.environ['TRACE_LIBNAMES'], encoding='utf-8') as _f:
        LIBNAMES = set(x.strip() for x in _f if x.strip())
NAMES_ONLY = os.environ.get('TRACE_NAMES_ONLY')
DEBUG_DECL = set(x for x in os.environ.get('TRACE_DEBUG_DECL', '').split(',') if x)      # print every tie of these declarations
t0 = time.time()
run = lambda a: subprocess.run(a, check=True, capture_output=True).stdout

# ------------------------------------------------------------------ the files, read one at a time from the git copy
if SCOPE.startswith('@'):
    files = [x.strip() for x in open(SCOPE[1:], encoding='utf-8') if x.strip()]
    SCOPE_SHOWN = 'the %d files listed in %s' % (len(files), SCOPE[1:].split('/')[-1])
    listing = run(['git', '--git-dir', GIT, 'ls-tree', '-r', COMMIT]).decode('utf-8', 'replace').split('\n')
else:
    listing = run(['git', '--git-dir', GIT, 'ls-tree', '-r', COMMIT] + ([] if SCOPE in ('', '.') else ['--', SCOPE])).decode('utf-8', 'replace').split('\n')
    files = None
    SCOPE_SHOWN = SCOPE or '.'
blob_of = {}
for l in listing:
    if not l.strip():
        continue
    meta, path = l.split('\t', 1)
    if path.startswith('"'):
        path = path[1:-1].encode('latin-1', 'backslashreplace').decode('unicode_escape').encode('latin-1').decode('utf-8', 'replace')
    if path.endswith('.lean'):
        blob_of[path] = meta.split()[2]
if files is None:
    files = sorted(blob_of)
else:
    files = [f for f in files if f in blob_of]
FID = {f: k for k, f in enumerate(files)}


def stream(which=None):
    want = files if which is None else which
    p = subprocess.Popen(['git', '--git-dir', GIT, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def feed():
        for f in want:
            p.stdin.write((blob_of[f] + '\n').encode())
        p.stdin.close()
    threading.Thread(target=feed, daemon=True).start()
    for f in want:
        head = p.stdout.readline().split()
        data = p.stdout.read(int(head[2]))
        p.stdout.read(1)
        yield f, data.decode('utf-8', 'replace')
    p.wait()


# ------------------------------------------------------------------ comments and strings become spaces
CM = re.compile(r"'\\?.'|\"|--|/-|-/")
STR_END = re.compile(r'(?:[^"\\]|\\.)*"', re.S)
NOT_NL = re.compile(r'[^\n]')


def strip_comments(s):
    """Comments and the insides of strings become spaces, so that lines and positions stay where they are."""
    out, i, n, depth = [], 0, len(s), 0
    while True:
        m = CM.search(s, i)
        if not m:
            out.append(s[i:] if depth == 0 else NOT_NL.sub(' ', s[i:]))
            break
        j, tok = m.start(), m.group()
        seg = s[i:j]
        out.append(seg if depth == 0 else NOT_NL.sub(' ', seg))
        if depth == 0:
            if tok == '--':
                k = s.find('\n', j)
                k = n if k < 0 else k
                out.append(' ' * (k - j))
                i = k
            elif tok == '/-':
                depth = 1
                out.append('  ')
                i = j + 2
            elif tok == '"':
                e = STR_END.match(s, j + 1)
                k = e.end() if e else n
                out.append('"' + NOT_NL.sub(' ', s[j + 1:k - 1]) + ('"' if e else ''))
                i = k
            else:                      # a char literal, or a stray '-/'
                out.append(tok)
                i = m.end()
        else:
            if tok == '/-':
                depth += 1
            elif tok == '-/':
                depth -= 1
            out.append(NOT_NL.sub(' ', tok))
            i = m.end()
    return ''.join(out)


# ------------------------------------------------------------------ pass 1: the declarations and where each ends
IDC = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
NAME = IDC + r"(?:\." + IDC + r")*"
MODS = r"(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|meta|scoped|local)\s+)*"
ATTR = r"(?:@\[[^\]\n]*\]\s*)*"
DECL = re.compile(r"^[ \t]*" + ATTR + r"(" + MODS + r")(theorem|lemma|def|abbrev|instance|structure|class\s+inductive|class\s+abbrev|class|inductive|opaque|axiom|example|alias|irreducible_def|coinductive)\b[ \t]*(?:\(priority[^)\n]*\)[ \t]*)?(" + NAME + r")?")
OTHER = re.compile(r"^[ \t]*" + ATTR + MODS + r"(?:macro_rules|macro|syntax|notation3?|infixl|infixr|infix|prefix|postfix|elab_rules|elab|declare_syntax_cat|initialize|builtin_initialize|run_cmd|run_meta|variable|variables|universe|attribute|export|deriving|mutual|set_option|unseal|seal|suppress_compilation|library_note|add_decl_doc|assert_not_exists|compile_inductive|import|module|register_simp_attr|declare_simp_like_tactic|omit|include|local\s+notation|scoped\s+notation|unif_hint|recall|insert_to_additive_translation|proof_wanted|#\w+)\b")
PREFIX_LINE = re.compile(r"^[ \t]*(?:(?:set_option|open|omit|include|attribute|unseal|seal|variable)\b[^\n]*\bin|@\[[^\]\n]*\]|" + MODS.replace('*', '+') + r")[ \t]*$")
NS_OPEN = re.compile(r"^[ \t]*namespace[ \t]+(" + NAME + r")")
SECTION = re.compile(r"^[ \t]*" + ATTR + r"(?:(?:public|private|noncomputable|meta)[ \t]+)*section\b[ \t]*(" + NAME + r")?[ \t]*$")
END = re.compile(r"^[ \t]*end\b[ \t]*(" + NAME + r")?[ \t]*$")
MUTUAL = re.compile(r"^[ \t]*mutual[ \t]*$")
OPEN = re.compile(r"^[ \t]*open[ \t]+(scoped[ \t]+)?([^\n]*)$")
OPEN_NAME = re.compile(r"^" + NAME + r"$")

d_name, d_file, d_a, d_b, d_ctx, d_flags, d_kind = [], array('i'), array('i'), array('i'), array('i'), bytearray(), []
CTX, CTX_ID = [], {}             # a context: (the name spaces to try, innermost first; the opened name spaces)
F_PROTECTED, F_PRIVATE = 1, 2
file_first = array('i')          # the first declaration of each file, and one past the last
LINES_READ = 0


def ctx_id(ns_chain, opens):
    key = (ns_chain, opens)
    k = CTX_ID.get(key)
    if k is None:
        k = CTX_ID[key] = len(CTX)
        CTX.append(key)
    return k


def prefixes(ns):
    parts = ns.split('.') if ns else []
    return tuple('.'.join(parts[:j]) for j in range(len(parts), 0, -1))


def read_declarations(p, lines):
    """One file: every declaration with its name, its lines and the name spaces in reach."""
    global LINES_READ
    LINES_READ += len(lines)
    stack = [['file', '', []]]     # frames: [kind, name, opens]
    starts = []                    # (first line, decl line, full name or None, kind, flags, ctx) and ('cut', line)
    for k, line in enumerate(lines, 1):
        if not line or line.isspace():
            continue
        m = NS_OPEN.match(line)
        if m:
            for part in m.group(1).split('.'):
                stack.append(['ns', part, []])
            starts.append(('cut', k))
            continue
        if MUTUAL.match(line):
            stack.append(['mutual', '', []])
            starts.append(('cut', k))
            continue
        m = SECTION.match(line)
        if m:
            stack.append(['sec', m.group(1) or '', []])
            starts.append(('cut', k))
            continue
        m = END.match(line)
        if m:
            name = m.group(1)
            for _ in (name.split('.') if name else ['']):
                if len(stack) > 1:
                    stack.pop()
            starts.append(('cut', k))
            continue
        m = OPEN.match(line)
        if m and not line.rstrip().endswith(' in'):
            if not m.group(1):
                body = re.split(r"\b(?:hiding|renaming)\b|\(", m.group(2))[0]
                for w in body.split():
                    if OPEN_NAME.match(w):
                        stack[-1][2].append(w)
            starts.append(('cut', k))
            continue
        m = DECL.match(line)
        if m:
            mods, kind, nm = m.group(1) or '', re.sub(r'\s+', ' ', m.group(2)), m.group(3)
            ns = '.'.join(f[1] for f in stack if f[0] == 'ns')
            if nm and nm.startswith('_root_.'):
                full = nm[7:]
            elif nm:
                full = (ns + '.' + nm) if ns else nm
            else:
                full = None
            if kind == 'example':
                full = None
            flags = (F_PROTECTED if 'protected' in mods else 0) | (F_PRIVATE if 'private' in mods else 0)
            opens = [o for f in stack for o in f[2]]
            # `open X in` and attribute lines just above belong to this declaration
            first = k
            while first > 1 and PREFIX_LINE.match(lines[first - 2]):
                first -= 1
                mo = OPEN.match(lines[first - 1].rstrip()[:-3] if lines[first - 1].rstrip().endswith(' in') else '')
                if mo and not mo.group(1):
                    opens += [w for w in mo.group(2).split() if OPEN_NAME.match(w)]
            decl_ns = full.rsplit('.', 1)[0] if full and '.' in full else ''
            chain = prefixes(decl_ns) if full else prefixes(ns)
            if ns and ns not in chain:
                chain = chain + tuple(x for x in prefixes(ns) if x not in chain)
            starts.append((first, k, full, kind, flags, ctx_id(chain, tuple(dict.fromkeys(opens)))))
            continue
        if OTHER.match(line) and not line.rstrip().endswith(' in'):
            starts.append(('cut', k))
    file_first.append(len(d_name))
    n = len(lines)
    for idx, s in enumerate(starts):
        if s[0] == 'cut':
            continue
        nxt = starts[idx + 1] if idx + 1 < len(starts) else None
        end = (nxt[1] if nxt[0] == 'cut' else nxt[0]) - 1 if nxt else n
        d_name.append(s[2])
        d_file.append(FID[p])
        d_a.append(s[0])
        d_b.append(end)
        d_ctx.append(s[5])
        d_flags.append(s[4])
        d_kind.append(s[3])


for p, text in stream():
    read_declarations(p, strip_comments(text).split('\n'))
    del text
file_first.append(len(d_name))
ND = len(d_name)
by_full = collections.defaultdict(list)
by_short = collections.defaultdict(list)
for i, nm in enumerate(d_name):
    if nm:
        by_full[nm].append(i)
        by_short[nm.rsplit('.', 1)[-1]].append(i)
t1 = time.time()
if NAMES_ONLY:
    with open(NAMES_ONLY, 'w', encoding='utf-8') as _f:
        for nm in sorted(by_full):
            _f.write(nm + '\n')
    print('names written: %d, from %d files' % (len(by_full), len(files)))
    sys.exit(0)

# ------------------------------------------------------------------ how Lean ties a written name
RCACHE = {}


def visible(ids, atomic, fid):
    out = []
    for j in ids:
        fl = d_flags[j]
        if atomic and fl & F_PROTECTED:
            continue
        if fl & F_PRIVATE and d_file[j] != fid:
            continue
        out.append(j)
    return out


def resolve_head(head, cid, fid):
    """The declarations of the release that the written name `head` can mean at this place, by Lean's order."""
    if head.startswith('_root_.'):
        return visible(by_full.get(head[7:], ()), False, fid)
    atomic = '.' not in head
    chain, opens = CTX[cid]
    # Lean v4.37.0-rc2, asked on 21 December 2026 (the test file Lookup2.lean): inside a name space the innermost
    # level that holds the name wins, and neither an outer level, nor the root, nor an opened name space is tried.
    for ns in chain:
        full = ns + '.' + head
        c = visible(by_full.get(full, ()), atomic, fid)
        if c:
            return c
        if full in LIBNAMES:
            return LIB_HIT            # the name means a declaration of the library at this level
    # at the root and in the opened name spaces every declaration of the name is a candidate, told apart by type
    hits = visible(by_full.get(head, ()), False, fid)
    lib = head in LIBNAMES
    for o in opens:
        for ns in chain + ('',):
            full = ((ns + '.') if ns else '') + o + '.' + head
            c = visible(by_full.get(full, ()), atomic, fid)
            for j in c:
                if j not in hits:
                    hits.append(j)
            if full in LIBNAMES:
                lib = True
    if lib:
        return LIB_HIT if not hits else hits + [LIB_COMPETES]
    return hits


LIB_COMPETES = -7                 # marker: a declaration of the library can be meant as well
LIB_HIT = [LIB_COMPETES]          # the name means a declaration of the library, or may: no sure tie into the release


def resolve(tok, cid, fid):
    """-> (declarations, kind): kind 'name' when the written name (or the name before a field) is found by Lean's
    order, 'dot' when only the last part matches some declaration's short name (x.foo with x a local)."""
    key = (tok, cid)
    r = RCACHE.get(key)
    if r is None:
        parts = tok.split('.')
        r = ((), None)
        for k in range(len(parts), 0, -1):
            if parts[k - 1].isdigit():
                continue
            c = resolve_head('.'.join(parts[:k]), cid, -1)
            if c:
                r = (tuple(c), 'name')
                break
        if r[1] is None and len(parts) > 1 and not parts[-1].isdigit():
            c = by_short.get(parts[-1], ())
            if 0 < len(c) <= 5:
                r = (tuple(c), 'dot')
        RCACHE[key] = r
    ids, kind = r
    if ids and ids[-1] == LIB_COMPETES:
        # a library declaration of the same name is in reach: the release's own candidates stay, as unsure ties
        ids, kind = ids[:-1], ('dot' if len(ids) > 1 else None)
    if ids and any(d_flags[j] & F_PRIVATE and d_file[j] != fid for j in ids):
        ids = tuple(j for j in ids if not (d_flags[j] & F_PRIVATE and d_file[j] != fid))
    return ids, kind


# ------------------------------------------------------------------ the form of a use: a step, or only offered
TOKS = re.compile(NAME + r"(?:\.\d+)*")
WORD_BEFORE = re.compile(r"[\w'!?»]")
OFFER = set("""simp simp_all simpa dsimp simp_arith simp_wf field_simp norm_num norm_num1 linarith nlinarith positivity
 polyrith aesop aesop_cat omega grind push_cast ring_nf gcongr bound fun_prop measurability continuity apply_rules
 solve_by_elim tauto simp_intro cancel_denoms zify qify rify push_neg abel_nf module compute_degree mono monotonicity
 simp_rw unfold_let norm_cast exact_mod_cast decide bv_decide cases_type constructorm subsingleton nontriviality
 interval_cases fin_cases field tfae_finish infer_instance trivial""".split())
REWRITE = set("rw rwa rewrite erw nth_rw nth_rewrite rw_mod_cast grw".split())
SKIPWORD = set("only at using with config".split())
TOLERANT = re.compile(r"(?<![\w'.])(?:try|first|repeat'?|iterate|any_goals|all_goals)(?![\w'])|<;>")
# a line that opens a block whose tactics Lean may run on no goal at all, or whose failure it forgives
TOL_OPEN = re.compile(r"(?:^|[\s·(;])(?:try|first|repeat'?|any_goals|all_goals|iterate(?:\s+\d+)?)\s*\(?\s*$|<;>\s*\(?\s*$")
ALT_LINE = re.compile(r"^\s*\|\s*(?:exact|apply|rw|rwa|simp|simpa|simp_all|refine'?|linarith|nlinarith|omega|norm_num|positivity|aesop|decide|rfl|trivial|assumption|constructor|intro|use|field_simp|ring|ring_nf|gcongr|calc|have|obtain|exfalso|contradiction|tauto|done|skip|unfold|show|change|convert|norm_cast|exact_mod_cast|push_cast|grind|erw|rewrite|simp_rw|bound|fun_prop)\b")
CONFIG_PAREN = re.compile(r"\((?:disch|discharger|add|erase|config|rule_sets|simp)\b[^()]*$")
BRACKETS = re.compile(r"[\[\]]")
BINDER_KW = re.compile(r"(?<![\w'.])(have|haveI|let|letI|set|obtain|suffices|replace|generalize|choose|by_cases|wlog|lift|rename_i|intro|intros|rintro|ext|funext|next|case|fun|λ|induction'?|cases'?|rcases|peel|filter_upwards|by_contra!?|contrapose!?|match)(?![\w'])([^\n]*)")
ARM = re.compile(r"^\s*\|([^\n]*?)=>", re.M)
SIG_BINDER = re.compile(r"[({⦃\[]\s*((?:[^\W\d][\w'!?]*\s+)*[^\W\d][\w'!?]*)\s*:(?![:=])")
NOTATION_BINDER = re.compile(r"[∀∃∑∏⋃⋂⨆⨅∫λ]!?\s*((?:[^\W\d][\w'!?]*\s*)+)(?:[,:∈⊆<≤>≥]|\bin\b)")
ATOM = re.compile(r"[^\W\d][\w'!?]*")
AFTER_WITH = ('rcases', 'cases', "cases'", 'induction', "induction'", 'peel', 'filter_upwards', 'lift', 'match')
ARROW = ('fun', 'λ', 'next', 'case')


def local_names(body):
    """Names that the declaration's own text binds: a written name of the same spelling may mean the local one."""
    loc = set()
    for m in BINDER_KW.finditer(body):
        kw, rest = m.group(1), m.group(2)
        if kw in AFTER_WITH:
            part = rest.split(' with ', 1)[1] if ' with ' in rest else ''
        elif kw in ARROW:
            part = rest.split('=>', 1)[0][:120]
        else:
            part = re.split(r":=|\busing\b|\bfrom\b|<;>|;", rest, maxsplit=1)[0]
            if kw == 'set' and ' with ' in rest:
                part += ' ' + rest.split(' with ', 1)[1][:40]
            if kw != 'generalize' and ' : ' in part:
                part = part.split(' : ', 1)[0]
            if kw in ('intro', 'intros', 'rintro', 'ext', 'funext', 'rename_i'):
                part = part[:160]
        loc.update(ATOM.findall(part))
    for m in ARM.finditer(body):
        loc.update(ATOM.findall(m.group(1)))
    for m in SIG_BINDER.finditer(body):
        loc.update(m.group(1).split())
    for m in NOTATION_BINDER.finditer(body):
        loc.update(m.group(1).split())
    return loc


class Region:
    """One declaration's text, with what is needed to say in what form a name is written at a position."""

    def __init__(self, body, first_line):
        self.body, self.first_line = body, first_line
        self.nl = [0]
        find = body.find
        p = find('\n')
        while p >= 0:
            self.nl.append(p + 1)
            p = find('\n', p + 1)
        self.b_start, self.b_end, self.b_parent = [], [], []
        stack = []
        for m in BRACKETS.finditer(body):
            if m.group() == '[':
                self.b_parent.append(stack[-1] if stack else -1)
                self.b_start.append(m.start())
                self.b_end.append(len(body))
                stack.append(len(self.b_start) - 1)
            elif stack:
                self.b_end[stack.pop()] = m.start()
        self._heads = {}
        self._tol_line = {}

    def enclosed_tolerant(self, pos):
        """True when a line above, at a smaller indent, opens a try, first, repeat, any_goals or all_goals block,
        or ends in <;>: the tactic at pos then runs only if that block reaches it with a goal."""
        k = bisect.bisect_right(self.nl, pos) - 1
        got = self._tol_line.get(k)
        if got is not None:
            return got
        body, nl = self.body, self.nl
        def text(j):
            e = nl[j + 1] - 1 if j + 1 < len(nl) else len(body)
            return body[nl[j]:e]
        cur = text(k)
        ind = len(cur) - len(cur.lstrip())
        res, j = False, k - 1
        while j >= 0 and ind > 0:
            t = text(j)
            if t.strip():
                i2 = len(t) - len(t.lstrip())
                if i2 < ind:
                    if TOL_OPEN.search(t):
                        res = True
                        break
                    ind = i2
            j -= 1
        self._tol_line[k] = res
        return res

    def line_of(self, pos):
        return self.first_line + bisect.bisect_right(self.nl, pos) - 1

    def line_text(self, pos):
        k = bisect.bisect_right(self.nl, pos) - 1
        e = self.nl[k + 1] - 1 if k + 1 < len(self.nl) else len(self.body)
        return self.body[self.nl[k]:e]

    def _line_prefix(self, pos):
        k = bisect.bisect_right(self.nl, pos) - 1
        pre = self.body[self.nl[k]:pos]
        if not pre.strip() and k > 0:          # the list opens a line: its tactic stands on the line before
            pre = self.body[self.nl[k - 1]:self.nl[k]].rstrip('\n') + ' ' + pre
        return pre

    def _head(self, b):
        """What stands before the bracket b: ('rewrite' | 'offered' | 'attr' | None, tolerant?)."""
        h = self._heads.get(b)
        if h is not None:
            return h
        s = self.b_start[b]
        if s > 0 and self.body[s - 1] == '@':
            h = ('attr', False)
        else:
            pre = self._line_prefix(s).rstrip()
            full = pre
            word = None
            for _ in range(8):
                if pre.endswith(')') or pre.endswith('}'):
                    close, opener = pre[-1], '(' if pre[-1] == ')' else '{'
                    depth, k = 0, len(pre) - 1
                    while k >= 0:
                        if pre[k] == close:
                            depth += 1
                        elif pre[k] == opener:
                            depth -= 1
                            if depth == 0:
                                break
                        k -= 1
                    pre = pre[:max(k, 0)].rstrip()
                    continue
                m = re.search(r"([+\-]?[^\s()\[\]{}⟨⟩,;:=←·|<>]+)$", pre)
                if not m:
                    break
                w = m.group(1).rstrip('?!')
                if w in SKIPWORD or w.isdigit() or w[:1] in '+-' or w == '':
                    pre = pre[:m.start()].rstrip()
                    continue
                word = w
                break
            if word in REWRITE:
                kind = 'rewrite'
            elif word in OFFER or (full.lstrip().startswith('attribute') and word is not None):
                kind = 'offered'
            else:
                kind = None
            tol = bool(kind) and bool(TOLERANT.search(full) or ALT_LINE.match(full))
            h = (kind, tol)
        self._heads[b] = h
        return h

    def form(self, pos):
        """'step' (a term, or a rewrite list), 'offered', or 'attr' for the use that stands at pos."""
        b = bisect.bisect_right(self.b_start, pos) - 1
        while b >= 0 and self.b_end[b] < pos:
            b = self.b_parent[b]
        while b >= 0:
            kind, tol = self._head(b)
            if kind == 'attr':
                return 'attr', 'an attribute'
            if kind == 'rewrite':
                if tol or self.enclosed_tolerant(pos):
                    return 'offered', 'a rewrite list under try, first, repeat, any_goals or all_goals, or after <;>'
                return 'step', 'a rewrite list' 
            if kind == 'offered':
                return 'offered', 'the list of a tactic that may leave it unused'
            b = self.b_parent[b]
        pre = self._line_prefix(pos)
        if TOLERANT.search(pre) or ALT_LINE.match(pre):
            return 'offered', 'a term under try, first, repeat, any_goals or all_goals, or after <;>'
        if self.enclosed_tolerant(pos):
            return 'offered', 'a term inside a try, first, repeat, any_goals or all_goals block, or after <;>'
        if CONFIG_PAREN.search(pre):
            return 'offered', 'a tactic setting'
        stripped = pre.lstrip()
        if stripped.startswith('open ') or stripped.startswith('attribute'):
            return 'attr', 'an open or attribute line'
        return 'step', 'a term'


def occurrences(body, tok):
    """Positions where tok stands as a whole name: (position, after a dot?, binds or names a field?)."""
    n, L = len(body), len(tok)
    p = body.find(tok)
    while p >= 0:
        e = p + L
        before = body[p - 1] if p else ' '
        after = body[e] if e < n else ' '
        if not (WORD_BEFORE.match(before) or before == '«') and not (after.isalnum() or after in "_'!?»"):
            q = e
            while q < n and body[q] in ' \t':
                q += 1
            two = body[q:q + 2]
            binds = two == ':=' or (two[:1] == ':' and two != '::')
            yield p, before == '.', binds
        p = body.find(tok, p + 1)


# ------------------------------------------------------------------ the rule lines of the count
RULE_ROWS = collections.defaultdict(list)
with open(RULECSV, encoding='utf-8', newline='') as f:
    for row in csv.DictReader(f):
        if row['path'] in FID:
            RULE_ROWS[row['path']].append((int(row['line']), row['names'].split(), row['kinds'], row['text']))
DIV = {'div_zero', 'inv_zero'}
targets = []          # dict per rule line

# ------------------------------------------------------------------ pass 2: ties, with line and form
e_off = array('i', [0])
e_tgt, e_line, e_cls = array('i'), array('i'), bytearray()     # e_cls: 1 = the tie is sure, 2 = the use is a step
SURE, STEP = 1, 2
n_ties = collections.Counter()


def holder_of(fidx, line):
    lo, hi = file_first[fidx], file_first[fidx + 1]
    k = bisect.bisect_right(d_a, line, lo, hi) - 1
    if k >= lo and d_a[k] <= line <= d_b[k]:
        return k
    return None


for p, text in stream():
    lines_ = strip_comments(text).split('\n')
    del text
    fidx = FID[p]
    rows = RULE_ROWS.get(p, ())
    row_by_decl = collections.defaultdict(list)
    for r in rows:
        h = holder_of(fidx, r[0])
        if h is None:
            targets.append(dict(path=p, line=r[0], names=r[1], kinds=r[2], text=r[3].strip(), holder=None, form='outside any declaration', form_why=''))
        else:
            row_by_decl[h].append(r)
    for i in range(file_first[fidx], file_first[fidx + 1]):
        a, b = d_a[i], d_b[i]
        body = '\n'.join(lines_[a - 1:b])
        named = d_name[i] is not None
        region = None
        if named:
            toks = set(TOKS.findall(body))
            ties = {}
            loc = None
            for tok in sorted(toks):
                ids, kind = resolve(tok, d_ctx[i], fidx)
                if not ids:
                    continue
                ncand = len(ids)
                ids = [j for j in ids if j != i]
                if not ids:
                    continue
                if region is None:
                    region = Region(body, a)
                    loc = local_names(body)
                best = None      # (rank, position)
                for pos, dotted, binds in occurrences(body, tok):
                    if binds and '.' not in tok:
                        continue
                    if dotted:
                        rank = 0
                    else:
                        fm = region.form(pos)[0]
                        rank = 2 if fm == 'step' else (1 if fm == 'offered' else -1)
                    if rank < 0:
                        continue
                    if best is None or rank > best[0]:
                        best = (rank, pos)
                        if rank == 2:
                            break
                if best is None:
                    continue
                first_part = tok.split('.', 1)[0]
                if DEBUG_DECL and d_name[i] in DEBUG_DECL:
                    print('DEBUG %s | token %s | kind %s | candidates %d | rank %d | local %s | to %s' % (
                        d_name[i], tok, kind, ncand, best[0], ('.' not in tok and tok in loc) or (first_part in loc and '.' in tok and not by_full.get(tok)),
                        ', '.join(d_name[j] or '?' for j in ids[:3])), file=sys.stderr)
                sure = kind == 'name' and ncand == 1 and best[0] > 0 and not ('.' not in tok and tok in loc) and not (first_part in loc and '.' in tok and not by_full.get(tok))
                cls = (SURE if sure else 0) | (STEP if best[0] == 2 else 0)
                ln = region.line_of(best[1])
                for j in ids:
                    old = ties.get(j)
                    if old is None or (cls & 3) > (old[0] & 3) or ((cls & 3) == (old[0] & 3) and ln < old[1]):
                        ties[j] = (cls, ln)
            for j in sorted(ties):
                cls, ln = ties[j]
                e_tgt.append(j)
                e_line.append(ln)
                e_cls.append(cls)
                n_ties[cls] += 1
        e_off.append(len(e_tgt))
        for (rl, names, kinds, rtext) in row_by_decl.get(i, ()):
            if region is None:
                region = Region(body, a)
            k = rl - a
            start = region.nl[k] if 0 <= k < len(region.nl) else None
            form, why = 'not found on the line', ''
            if start is not None:
                end = region.nl[k + 1] if k + 1 < len(region.nl) else len(body)
                best = None
                for nm in names:
                    for mm in re.finditer(r"(?<![\w'«])((?:" + IDC + r"\.)*)" + re.escape(nm) + r"(?![\w'!?»])", body[start:end]):
                        pos = start + mm.start(1 if mm.group(1) else 0)
                        pos_name = start + mm.end() - len(nm)
                        e = start + mm.end()
                        q = e
                        while q < len(body) and body[q] in ' \t':
                            q += 1
                        two = body[q:q + 2]
                        own = bool(re.search(r"(?:theorem|lemma|def|abbrev|instance|alias)\s+(?:" + IDC + r"\.)*$", body[max(0, pos_name - 60):pos_name]))
                        if own:
                            cand = (0, 'states a lemma of its own under the name', '')
                        elif two == ':=':
                            cand = (0, 'sets a field or an argument of that name', '')
                        else:
                            fm, w = region.form(pos)
                            if fm == 'step':
                                cand = (3 if w == 'a rewrite list' else 2, 'rewrite' if w == 'a rewrite list' else 'term', w)
                            elif fm == 'offered':
                                cand = (1, 'offered', w)
                            else:
                                cand = (0, 'attribute', w)
                        if best is None or cand[0] > best[0]:
                            best = cand
                if best:
                    form, why = best[1], best[2]
            targets.append(dict(path=p, line=rl, names=names, kinds=kinds, text=rtext.strip(), holder=i, form=form, form_why=why))
t2 = time.time()

# ------------------------------------------------------------------ the main theorems, and the three walks
starts_i, missing = [], []
if MAINS == ['--roots']:
    named_by_others = set(e_tgt)
    starts_i = [i for i in range(ND) if d_name[i] and d_kind[i] in ('theorem', 'lemma') and i not in named_by_others]
    MAINS_SHOWN = 'every theorem and lemma that no other declaration names (%d)' % len(starts_i)
elif MAINS_IN is not None:
    starts_i = [i for i in range(ND) if d_name[i] and d_kind[i] in ('theorem', 'lemma') and MAINS_IN.search(files[d_file[i]])]
    MAINS_SHOWN = 'every theorem and lemma written in a file whose path matches %s (%d): %s' % (
        MAINS[1], len(starts_i), ', '.join(d_name[i] for i in starts_i[:60]) + (' ...' if len(starts_i) > 60 else ''))
else:
    for mname in MAINS:
        c = by_full.get(mname, [])
        if not c:
            c = [i for i in by_short.get(mname.rsplit('.', 1)[-1], []) if d_name[i].endswith('.' + mname) or mname.endswith('.' + d_name[i])]
            if len(c) != 1:
                c = []
        if c:
            starts_i += c
        else:
            missing.append(mname)
    MAINS_SHOWN = ', '.join(MAINS) if len(MAINS) <= 8 else '%d names, the first %s' % (len(MAINS), ', '.join(MAINS[:4]))
starts_i = list(dict.fromkeys(starts_i))


def walk(need):
    """Breadth first from the main theorems along the ties whose class holds every bit of `need`."""
    depth = {i: 0 for i in starts_i}
    parent = {}
    q = collections.deque(starts_i)
    while q:
        i = q.popleft()
        for k in range(e_off[i], e_off[i + 1]):
            if e_cls[k] & need == need:
                j = e_tgt[k]
                if j not in depth:
                    depth[j] = depth[i] + 1
                    parent[j] = (i, k)
                    q.append(j)
    return depth, parent


depth_c, parent_c = walk(SURE | STEP)       # every tie sure, every use a step
depth_s, parent_s = walk(SURE)              # every tie sure; a use may be only offered
depth_a, parent_a = walk(0)                 # every tie
t3 = time.time()

CLASS_TEXT = {
    1: 'CERTAIN CHAIN: every tie sure, every link a step the checker must use, and the rule applied in a rewrite or as a term',
    2: 'chain of sure names, in which a link or the rule itself is only offered to a tactic that may leave it unused (class 2a: every link above the line is certain, and only the rule on the line is offered)',
    3: 'reached only along a tie that is not sure (a local name of the same spelling, or a field written after a dot)',
    4: 'not reached by name from a main theorem',
    5: 'not a use: the line states a lemma of the release under the name, or sets a field of that name',
}
for t in targets:
    h = t['holder']
    if t['form'] in ('states a lemma of its own under the name', 'sets a field or an argument of that name', 'attribute'):
        t['cls'] = 5
    elif h is None or d_name[h] is None:
        t['cls'] = 4
    elif h in depth_c and t['form'] in ('rewrite', 'term'):
        t['cls'] = 1
    elif h in depth_s:
        t['cls'] = 2
    elif h in depth_a:
        t['cls'] = 3
    else:
        t['cls'] = 4
    t['division'] = bool(set(t['names']) & DIV)
    t['holder_certain'] = bool(h is not None and h in depth_c)      # the declaration that holds the line is reached by certain links
    t['kindA'] = 'A' in t['kinds']
    t['holder_name'] = d_name[h] if h is not None else None
    t['holder_kind'] = d_kind[h] if h is not None else None
    t['depth'] = depth_c.get(h) if t['cls'] == 1 else (depth_s.get(h) if t['cls'] == 2 else None)


def chain_to(h, parent):
    steps = []
    k = h
    while k in parent:
        i, e = parent[k]
        steps.append((i, k, e))
        k = i
    steps.reverse()
    return steps


# the chains to print: for each family of rule, the shortest certain chain (a rewrite before a term)
def family(t):
    if t['division']:
        return 'division by zero (div_zero, inv_zero)'
    return ' '.join(sorted(t['names']))


want_lines = collections.defaultdict(set)
chosen = collections.OrderedDict()
for t in sorted([t for t in targets if t['cls'] == 1], key=lambda t: (not t['division'], not t['kindA'], t['depth'], t['form'] != 'rewrite', t['path'], t['line'])):
    fam = family(t)
    if fam not in chosen:
        chosen[fam] = t
for fam, t in chosen.items():
    t['chain'] = []
    for (i, j, e) in chain_to(t['holder'], parent_c):
        t['chain'].append(dict(frm=d_name[i], to=d_name[j], file=files[d_file[i]], line=e_line[e], frm_line=d_a[i]))
        want_lines[files[d_file[i]]].add(e_line[e])
    want_lines[t['path']].add(t['line'])
# a second-best chain for class 2 (to show what is offered), division first
chosen2a = sorted([t for t in targets if t['cls'] == 2 and t['holder_certain'] and (t['division'] or t['kindA'])],
                  key=lambda t: (not t['division'], depth_c[t['holder']], t['path'], t['line']))
for t in chosen2a[:12]:
    t['chain_c'] = []
    for (i, j, e) in chain_to(t['holder'], parent_c):
        t['chain_c'].append(dict(frm=d_name[i], to=d_name[j], file=files[d_file[i]], line=e_line[e], frm_line=d_a[i]))
        want_lines[files[d_file[i]]].add(e_line[e])
    want_lines[t['path']].add(t['line'])
chosen2 = None
if not any(t['division'] for t in chosen.values()) and not any(t['division'] for t in chosen2a):
    c2 = sorted([t for t in targets if t['cls'] == 2 and t['division']], key=lambda t: (t['depth'], t['path'], t['line']))
    if c2:
        chosen2 = c2[0]
        chosen2['chain'] = []
        for (i, j, e) in chain_to(chosen2['holder'], parent_s):
            chosen2['chain'].append(dict(frm=d_name[i], to=d_name[j], file=files[d_file[i]], line=e_line[e], frm_line=d_a[i], step=bool(e_cls[e] & STEP)))
            want_lines[files[d_file[i]]].add(e_line[e])
        want_lines[chosen2['path']].add(chosen2['line'])
LINE_TEXT = {}
for p, text in stream(sorted(want_lines)):
    ls = text.split('\n')
    for n in want_lines[p]:
        LINE_TEXT[(p, n)] = ls[n - 1].strip() if 0 < n <= len(ls) else ''
    del text

# ------------------------------------------------------------------ the report
out = []
P = lambda x='': (out.append(x), print(x))
fmt = lambda n: '{:,}'.format(n)
P('TRACE THROUGH THE SOURCE: FROM THE MAIN THEOREMS TO THE LINES THAT WRITE A RULE WHICH GIVES A VALUE WHERE MATHEMATICS GIVES NONE')
P('Script: ' + SCRIPT)
P('release: %s' % LABEL)
P('version: commit %s; folder: %s; Lean files read: %s; lines read: %s; declarations found: %s (with a name %s; examples and unnamed instances %s)'
  % (COMMIT[:8], SCOPE_SHOWN, fmt(len(files)), fmt(LINES_READ), fmt(ND), fmt(sum(1 for x in d_name if x)), fmt(sum(1 for x in d_name if not x))))
P('seconds: reading the declarations %.0f; tying the names %.0f; walking %.0f' % (t1 - t0, t2 - t1, t3 - t2))
P('main theorems: %s; found: %d of %s%s' % (MAINS_SHOWN, len(starts_i), 'those' if (MAINS == ['--roots'] or MAINS_IN is not None) else str(len(MAINS)), ('; NOT FOUND: ' + ', '.join(missing)) if missing else ''))
P('ties between declarations: %s; of them sure and a step %s; sure and only offered %s; not sure %s'
  % (fmt(len(e_tgt)), fmt(n_ties[3]), fmt(n_ties[1]), fmt(n_ties[0] + n_ties[2])))
P('declarations reached from the main theorems: along certain links (every tie sure, every use a step) %s; along sure names in any form %s; along every tie %s'
  % (fmt(len(depth_c)), fmt(len(depth_s)), fmt(len(depth_a))))
P('')
P('THE RULE LINES OF THE COUNT IN THESE FILES: %s (naming div_zero or inv_zero: %s; naming a rule of kind A: %s)'
  % (fmt(len(targets)), fmt(sum(t['division'] for t in targets)), fmt(sum(t['kindA'] for t in targets))))
for c in (1, 2, 3, 4, 5):
    tt = [t for t in targets if t['cls'] == c]
    P('  class %d: %s lines (division %s; kind A %s). %s' % (c, fmt(len(tt)), fmt(sum(t['division'] for t in tt)), fmt(sum(t['kindA'] for t in tt)), CLASS_TEXT[c]))
P('')
if chosen:
    P('THE SHORTEST CERTAIN CHAIN FOR EACH RULE, EVERY LINK WITH ITS FILE, ITS LINE AND THE LINE AS WRITTEN')
for fam, t in chosen.items():
    P('')
    P('RULE: %s%s. Links: %d.' % (fam, ' (kind A)' if t['kindA'] else ' (kind B)', len(t['chain'])))
    if not t['chain']:
        P('   The rule line stands in the main theorem itself: %s' % t['holder_name'])
    for n, c in enumerate(t['chain']):
        P('   [%d] %s' % (n, c['frm']))
        P('        calls %s' % c['to'])
        P('        at %s, line %d:  %s' % (c['file'], c['line'], LINE_TEXT.get((c['file'], c['line']), '')[:220]))
    P('   [%d] %s' % (len(t['chain']), t['holder_name']))
    P('        applies the rule (%s) at %s, line %d:  %s' % (t['form_why'], t['path'], t['line'], LINE_TEXT.get((t['path'], t['line']), t['text'])[:220]))
if chosen2a:
    P('')
    P('CLASS 2a. LINES OF DIVISION BY ZERO AND OF KIND A WHERE EVERY LINK ABOVE THE LINE IS CERTAIN AND THE RULE ITSELF IS OFFERED TO A TACTIC: %d (division %d).'
      % (len(chosen2a), sum(t['division'] for t in chosen2a)))
    P('Whether the tactic used the rule on such a line is for Lean to say (its warning for an unused argument, or the proof term). The chain down to the line, for up to 12 of them:')
    for t in chosen2a[:12]:
        P('')
        P('RULE LINE: %s at %s, line %d. Links above it: %d.' % (' '.join(t['names']), t['path'], t['line'], len(t['chain_c'])))
        for n, c in enumerate(t['chain_c']):
            P('   [%d] %s' % (n, c['frm']))
            P('        calls %s' % c['to'])
            P('        at %s, line %d:  %s' % (c['file'], c['line'], LINE_TEXT.get((c['file'], c['line']), '')[:220]))
        P('   [%d] %s' % (len(t['chain_c']), t['holder_name']))
        P('        offers the rule (%s) at %s, line %d:  %s' % (t['form_why'], t['path'], t['line'], LINE_TEXT.get((t['path'], t['line']), t['text'])[:260]))
if chosen2:
    t = chosen2
    P('')
    P('NO CERTAIN CHAIN REACHES A DIVISION LINE. THE SHORTEST CHAIN OF SURE NAMES TO ONE (a link marked OFFERED may be left unused by its tactic):')
    for n, c in enumerate(t['chain']):
        P('   [%d] %s' % (n, c['frm']))
        P('        %s %s' % ('calls' if c['step'] else 'OFFERS to a tactic', c['to']))
        P('        at %s, line %d:  %s' % (c['file'], c['line'], LINE_TEXT.get((c['file'], c['line']), '')[:220]))
    P('   [%d] %s' % (len(t['chain']), t['holder_name']))
    P('        writes the rule (%s%s) at %s, line %d:  %s' % (t['form'], (': ' + t['form_why']) if t['form_why'] else '', t['path'], t['line'], LINE_TEXT.get((t['path'], t['line']), t['text'])[:220]))
P('')
P('EVERY RULE LINE: class, form, rule, where, the declaration that holds it')
for t in sorted(targets, key=lambda t: (t['cls'], not t['division'], t['path'], t['line'])):
    P('  class %s | %-9s | %s | %s:%d | %s' % (('2a' if (t['cls'] == 2 and t['holder_certain'] and t['form'] == 'offered') else str(t['cls'])), t['form'][:9], ' '.join(t['names']), t['path'], t['line'], t['holder_name'] or ('(%s)' % (t['holder_kind'] or 'none'))))
open(REPORT, 'x', encoding='utf-8').write('\n'.join(out) + '\n')
summary = dict(script=SCRIPT, label=LABEL, commit=COMMIT, scope=SCOPE_SHOWN, files=len(files), lines=LINES_READ, declarations=ND,
               mains=MAINS if MAINS != ['--roots'] else ['--roots'], mains_found=len(starts_i), mains_missing=missing,
               ties=len(e_tgt), ties_certain=n_ties[3], reached_certain=len(depth_c), reached_sure=len(depth_s), reached_all=len(depth_a),
               rule_lines=len(targets), seconds=round(time.time() - t0),
               by_class={str(c): dict(lines=sum(t['cls'] == c for t in targets), division=sum(t['cls'] == c and t['division'] for t in targets),
                                      kindA=sum(t['cls'] == c and t['kindA'] for t in targets)) for c in (1, 2, 3, 4, 5)},
               chains=[dict(rule=fam, kindA=t['kindA'], path=t['path'], line=t['line'], form=t['form'], holder=t['holder_name'],
                            text=LINE_TEXT.get((t['path'], t['line']), t['text']),
                            links=[dict(c, text=LINE_TEXT.get((c['file'], c['line']), '')) for c in t['chain']]) for fam, t in chosen.items()],
               offered_chain=(dict(path=chosen2['path'], line=chosen2['line'], form=chosen2['form'], holder=chosen2['holder_name'],
                                   links=[dict(c, text=LINE_TEXT.get((c['file'], c['line']), '')) for c in chosen2['chain']]) if chosen2 else None),
               class_2a=dict(lines=sum(t['cls'] == 2 and t['holder_certain'] and t['form'] == 'offered' for t in targets),
                             division=sum(t['cls'] == 2 and t['holder_certain'] and t['form'] == 'offered' and t['division'] for t in targets),
                             kindA=sum(t['cls'] == 2 and t['holder_certain'] and t['form'] == 'offered' and t['kindA'] for t in targets)),
               chains_2a=[dict(path=t['path'], line=t['line'], names=t['names'], holder=t['holder_name'], division=t['division'],
                               text=LINE_TEXT.get((t['path'], t['line']), t['text']),
                               links=[dict(c, text=LINE_TEXT.get((c['file'], c['line']), '')) for c in t['chain_c']]) for t in chosen2a[:12]],
               lines_detail=[dict(path=t['path'], line=t['line'], names=t['names'], kinds=t['kinds'], cls=t['cls'], form=t['form'], form_why=t['form_why'],
                                  holder=t['holder_name'], holder_certain=t['holder_certain'], depth=t['depth']) for t in targets])
json.dump(summary, open(RESULTS, 'x', encoding='utf-8'), ensure_ascii=False, indent=1)
