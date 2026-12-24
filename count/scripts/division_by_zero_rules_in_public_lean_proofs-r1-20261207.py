#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
division_by_zero_rules_in_public_lean_proofs-r1-20261207.py

WHAT THIS SCRIPT DOES
  It downloads the public Lean files of the announced computer-checked proofs of the Riemann hypothesis and of
  Navier-Stokes blow-up, at every version their public repositories hold, and counts the lines of code that call
  a rule which hands back a number for an operation that has no result. The first such rule is the library's
  div_zero: "anything divided by zero is zero" (a / 0 = 0). It also downloads the library each proof is built on
  (Mathlib, at the revision each version names) and prints the lines where that library states the rule, and the
  lines where it defines the zeta function as a quotient and obtains its zeros at -2, -4, -6, ... with that rule.
  It reads the same rule for the counting numbers in the core library of the checker itself (Lean 4), and it counts
  the second library that the newer versions of the Riemann proof name (Tau Ceti).
  It runs nothing from any of those repositories. It reads text and counts lines, and it prints file and line.

HOW TO RUN IT
  python3 division_by_zero_rules_in_public_lean_proofs-r1-20261207.py > report.txt
  Needs Python 3.8 or later and git, and nothing else. A full run downloads about 1.7 gigabytes and takes
  about half an hour on a small machine.
  Options:  --only WORD     read only the proofs whose key holds WORD (riemann, navier, control, first, compact, main ...)
            --workdir DIR   where the downloaded repositories are kept (default: lean_proofs_download)

HOW A LINE IS COUNTED
  A version is one commit on the first-parent line of a branch: each state the branch itself has had.
  A line of code is a line of a .lean file that is not blank once Lean comments are taken out.
  A line is counted for a rule when the rule's name stands on it as a whole name, with or without a prefix
  (Real.log_zero counts for log_zero; my_div_zero does not count for div_zero).
  The count by name is a floor: the library marks div_zero and inv_zero for its automatic simplifier, so a line
  that calls the simplifier with its whole rule set can use either rule without naming it. Those lines are counted too.

NOTE
  An AI model wrote this script at the author's direction, and such models make errors. Nothing here asks to be
  taken on trust: the script is short, it reads only public text, and every count can be checked by opening the file.

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Argument and direction: Grimm Oracular Δαίμων. Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 7 December 2026.
"""
import argparse
import ast
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter

MATHLIB = 'https://github.com/leanprover-community/mathlib4.git'
TAUCETI = 'https://github.com/TauCetiProject/TauCeti.git'
LEAN = 'https://github.com/leanprover/lean4.git'
RH = 'https://github.com/leanprover-community/riemann-hypothesis.git'
TARGETS = [
    dict(key='riemann-first-release', url=RH, branch='alpoge', scope='',
         title='RIEMANN HYPOTHESIS: the first release (20 November 2026, about 17 million lines) and every later version of it'),
    dict(key='riemann-shortened-readable-edition', url='https://github.com/lsernau/grh-lean.git', branch='main', scope='grh',
         title='RIEMANN HYPOTHESIS: the shortened release (25 November 2026), its readable edition (folder grh)'),
    dict(key='riemann-shortened-compact-edition', url='https://github.com/lsernau/grh-lean.git', branch='main', scope='grh-compact',
         title='RIEMANN HYPOTHESIS: the shortened release (25 November 2026), its compact edition (folder grh-compact)'),
    dict(key='riemann-main', url=RH, branch='main', scope='',
         title='RIEMANN HYPOTHESIS: the main branch of the community repository, every version from the shortened release to the newest'),
    dict(key='navier-stokes-openai', url='https://github.com/openai/NavierStokesAndEuler.git', branch='main', scope='',
         title="NAVIER-STOKES: OpenAI's formalization (folder NavierStokes; the folder Euler holds a separate proof)"),
    dict(key='navier-stokes-alpoge-buckmaster', url='https://github.com/tristanbuckmaster/navier-stokes.git', branch='main', scope='lean',
         title='NAVIER-STOKES: the Lean package of the release of L. Alpöge and T. Buckmaster (20 November 2026; folder lean)'),
    dict(key='control-invariant-subspace', url='https://github.com/anthropics/formal-math.git', branch='main', scope='isp-hilbert-spaces',
         title="CONTROL: Anthropic's invariant subspace proof (2 December 2026; folder isp-hilbert-spaces)"),
]

# The rules. DIVISION: a number is handed back for a division by zero. OTHER and FURTHER: a number is handed back
# for another operation that has no result, or such a rule is read backwards.
DIVISION = {'div_zero': 'anything divided by zero is zero (a / 0 = 0)',
            'inv_zero': 'the inverse of zero is zero (0⁻¹ = 0)'}
OTHER = {'log_zero': 'the logarithm of zero is zero',
         'zero_cpow': 'zero to a non-zero complex power is zero',
         'sqrt_eq_zero_of_nonpos': 'the square root of a negative number is zero',
         'tsum_eq_zero_of_not_summable': 'a sum without end that has no total is zero',
         'riemannZeta_one': 'the zeta function is given a value at 1'}
FURTHER = {'integral_undef': 'the integral of a function that has no integral is zero',
           'of_integral_ne_zero': 'the same rule read backwards',
           'integral_non_aestronglyMeasurable': 'the integral of a function that cannot be measured is zero',
           'deriv_zero_of_not_differentiableAt': 'the derivative where there is none is zero',
           'differentiableAt_of_deriv_ne_zero': 'the same rule read backwards',
           'fderiv_zero_of_not_differentiableAt': 'the derivative in several variables where there is none is zero',
           'tprod_eq_one_of_not_multipliable': 'a product without end that has no value is one',
           'Gammaℝ_eq_zero_iff': 'the gamma factor is zero exactly at its poles',
           'Gamma_eq_zero_iff': 'the gamma function is zero exactly at its poles',
           'Gamma_neg_nat_eq_zero': 'the gamma function is zero at 0, -1, -2, ..., which are its poles',
           'sSup_of_not_bddAbove': 'the least upper bound of a set with no upper bound is zero',
           'iSup_of_not_bddAbove': 'the least upper bound of a family with no upper bound is zero',
           'sInf_of_not_bddBelow': 'the greatest lower bound of a set with no lower bound is zero',
           'iInf_of_not_bddBelow': 'the greatest lower bound of a family with no lower bound is zero',
           'log_neg_eq_log': 'the logarithm of a negative number is the logarithm of the number without its sign',
           'zero_rpow': 'zero to a non-zero real power is zero (so zero to the power minus one is zero)',
           'zero_zpow': 'zero to a non-zero whole power is zero (so zero to the power minus one is zero)',
           'arg_zero': 'the angle of the complex number zero is zero',
           'mod_zero': 'the remainder on division by zero is the number itself',
           'div_eq_zero_iff': 'a quotient is zero exactly when its top or its divisor is zero',
           'inv_eq_zero': 'an inverse is zero exactly when the number is zero',
           "sqrt_eq_zero'": 'a square root is zero exactly when the number is zero or negative',
           'tsub_eq_zero_of_le': 'a smaller number take away a larger one is zero',
           'sub_eq_zero_of_le': 'in the counting numbers a smaller number take away a larger one is zero'}
RULES = {**DIVISION, **OTHER, **FURTHER}
SIX = ['div_zero'] + list(OTHER)                      # the six names counted on 30 November 2026


def name_rx(n):
    return re.compile(r"(?<![\w'])(?:[A-Za-z_][\w']*\.)*" + re.escape(n) + r"(?![\w'])")


RX = {n: name_rx(n) for n in RULES}
ANY = re.compile('|'.join(re.escape(n) for n in sorted(RULES, key=len, reverse=True)))
ZETA = name_rx('riemannZeta')
SIMP = re.compile(r"(?<![\w'.])(?:simp|simpa|simp_all|simp_arith|field_simp|norm_num)(?![\w'])(?!\s+only)")
SAYS = re.compile(r"(?i)\b(?:division|divide[sd]?|dividing)\s+by\s+(?:zero|`?0`?)(?![\w.])|junk value")

# Where the library defines the zeta function and where its zeros at -2, -4, -6, ... come from.
LSERIES = 'Mathlib/NumberTheory/LSeries'
PIECES = [('the library gives the gamma function the value 0 where, in its own words, the function is undefined',
           'Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean', r'/-- At `-n` for `n ∈ ℕ`, the Gamma function is undefined', 2),
          ('so its gamma factor is zero at 0, -2, -4, ...', 'Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.lean', r'lemma Gammaℝ_eq_zero_iff\b', 1),
          ('the family of the zeta function is defined as a quotient with that gamma factor as its divisor', LSERIES + '/HurwitzZetaEven.lean', r'noncomputable def hurwitzZetaEven\b', 3),
          ('the zeta function is that quotient', LSERIES + '/RiemannZeta.lean', r'def riemannZeta\b', 1),
          ('its zeros at -2, -4, -6, ... are obtained by putting the divisor zero and calling div_zero', LSERIES + '/HurwitzZetaEven.lean', r'theorem hurwitzZetaEven_neg_two_mul_nat_add_one\b', 6),
          ('the statement the proofs prove is about the zeros of that function', LSERIES + '/RiemannZeta.lean', r'def RiemannHypothesis\b', 2)]
# Where the core library of the checker itself hands back a number for the counting numbers.
CORE = [('a counting number divided by zero is zero', 'src/Init/Data/Nat/Div/Basic.lean', r'theorem div_zero\b'),
        ('the remainder on division by zero is the number itself', 'src/Init/Data/Nat/Div/Basic.lean', r'theorem mod_zero\b'),
        ('a smaller counting number take away a larger one is zero', 'src/Init/Data/Nat/Basic.lean', r'theorem sub_eq_zero_of_le\b')]
LABEL = {'files': '.lean files', 'lines': 'lines', 'div_zero': 'lines of code that name div_zero', 'inv_zero': 'lines of code that name inv_zero',
         'either': 'lines of code that name div_zero or inv_zero', 'any': 'lines of code that name at least one of the rules'}

# Figures of versions whose commits cannot change: (key, commit, folder or '' for all of it, what, lines).
EXPECT = [('riemann-first-release', '40e56bab', '', 'files', 175187), ('riemann-first-release', '40e56bab', '', 'lines', 17374215),
          ('riemann-first-release', '40e56bab', '', 'div_zero', 235), ('riemann-first-release', '40e56bab', '', 'inv_zero', 199),
          ('riemann-first-release', '40e56bab', '', 'either', 433),
          ('riemann-shortened-readable-edition', '72fead10', '', 'either', 2), ('riemann-shortened-compact-edition', '72fead10', '', 'either', 0),
          ('riemann-shortened-compact-edition', '72fead10', '', 'any', 39), ('riemann-shortened-compact-edition', '72fead10', '', 'lines', 112854),
          ('navier-stokes-openai', 'f9e8bc5b', 'NavierStokes', 'div_zero', 5), ('navier-stokes-openai', 'f9e8bc5b', 'NavierStokes', 'inv_zero', 2),
          ('navier-stokes-openai', 'f9e8bc5b', '', 'either', 18),
          ('navier-stokes-alpoge-buckmaster', 'ad53419d', '', 'either', 14),
          ('control-invariant-subspace', '6bb031d7', '', 'lines', 3753), ('control-invariant-subspace', '6bb031d7', '', 'any', 0)]
MEMO, READ = {}, Counter()


def fmt(n):
    return format(n, ',')


class Git:
    """One downloaded repository, read through git; no file of it is checked out or run."""

    def __init__(self, folder, url):
        self.dir, self.url, self.pipe = folder, url, None
        if not os.path.isdir(folder):
            subprocess.run(['git', 'init', '-q', '--bare', folder], check=True)
            self.run('remote', 'add', 'origin', url)

    def run(self, *args):
        return subprocess.run(['git', '--git-dir', self.dir] + list(args), capture_output=True, text=True, check=True).stdout

    def fetch(self, what, *options):
        subprocess.run(['git', '--git-dir', self.dir, 'fetch', '-q'] + list(options) + ['origin', what], check=True)

    def obj(self, name):
        """Returns (kind, bytes) of the object called name, or (None, b'') where there is none."""
        if self.pipe is None:
            self.pipe = subprocess.Popen(['git', '--git-dir', self.dir, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.pipe.stdin.write(name.encode() + b'\n')
        self.pipe.stdin.flush()
        head = self.pipe.stdout.readline().split()
        if head[-1] == b'missing':
            return None, b''
        data = self.pipe.stdout.read(int(head[2]))
        self.pipe.stdout.read(1)
        return head[1].decode(), data

    def text(self, name):
        return self.obj(name)[1].decode('utf-8', 'replace')

    def folder(self, ident):
        """The entries of one folder as git stores it: (is it a folder, name, id); only folders and plain files."""
        tree, i = self.obj(ident)[1], 0
        while i < len(tree):
            sp = tree.index(b' ', i)
            nul = tree.index(b'\0', sp)
            if tree[i:sp] in (b'40000', b'100644', b'100755'):
                yield tree[i:sp] == b'40000', tree[sp + 1:nul].decode('utf-8', 'replace'), tree[nul + 1:nul + 21].hex()
            i = nul + 21

    def under(self, tree, path):
        """The id of the folder at path below tree, or '' where there is none."""
        for part in [p for p in path.split('/') if p]:
            tree = ''.join(i for sub, n, i in self.folder(tree) if sub and n == part)
        return tree


def code_of(line, depth):
    """The line with Lean comments taken out (-- to the end of the line; /- ... -/ blocks, which nest)."""
    if not depth and '--' not in line and '/-' not in line:
        return line, 0
    out, j = [], 0
    while j < len(line):
        a, b, c = line.find('/-', j), line.find('-/', j), line.find('--', j)
        if depth:
            if a < 0 and b < 0:
                break
            if a >= 0 and (b < 0 or a < b):
                depth, j = depth + 1, a + 2
            else:
                depth, j = depth - 1, b + 2
        elif a < 0 and c < 0:
            out.append(line[j:])
            break
        elif c >= 0 and (a < 0 or c < a):
            out.append(line[j:c])
            break
        else:
            out.append(line[j:a])
            depth, j = 1, a + 2
    return ''.join(out), depth


def lines_of(text):
    """Yields (line number, the line, the line without comments) for one .lean file."""
    lines = text.split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    depth = 0
    for k, line in enumerate(lines, 1):
        code, depth = code_of(line, depth)
        yield k, line, code


def count_text(text):
    """Counts one .lean file."""
    c = Counter(files=1)
    for _, line, code in lines_of(text):
        c['lines'] += 1
        if SAYS.search(line):
            c['says'] += 1
        if ANY.search(line):
            named = [n for n in RULES if RX[n].search(line)]
            in_code = [n for n in named if RX[n].search(code)]
            c.update('all:' + n for n in named)
            c.update(in_code)
            c['any'] += bool(in_code)
            c['either'] += any(n in DIVISION for n in in_code)
        if code.strip():
            c['code'] += 1
            c['simp'] += bool(SIMP.search(code))
            c['zeta'] += bool(ZETA.search(code))
    return c


def tally(git, ident, is_folder=True):
    """The counts of every .lean file under a folder. Each folder and file is read once, however many versions hold it."""
    if ident not in MEMO:
        READ['folders' if is_folder else 'files'] += 1
        if is_folder:
            total = Counter()
            for sub, name, child in git.folder(ident):
                if sub or name.endswith('.lean'):
                    total.update(tally(git, child, sub))
        else:
            total = count_text(git.text(ident))
        MEMO[ident] = total
    return MEMO[ident]


def matching_lines(git, ident, key, test, prefix=''):
    """Every line under a folder that passes test, as (path, line number, text); key says which count to follow down."""
    for sub, name, child in git.folder(ident):
        if not (sub or name.endswith('.lean')) or not tally(git, child, sub)[key]:
            continue
        if sub:
            yield from matching_lines(git, child, key, test, prefix + name + '/')
        else:
            for k, line, code in lines_of(git.text(child)):
                shown = test(line, code)
                if shown:
                    yield prefix + name, k, shown.strip()[:150]


def named_revisions(git, tree, scope):
    """The Lean version and the revisions of Mathlib and of Tau Ceti that a version names, read from its own files."""
    lean, revs = '', {}
    for place in [scope + '/' if scope else ''] + ([] if scope else [n + '/' for sub, n, _ in git.folder(tree) if sub]):
        kind, data = git.obj(tree + ':' + place + 'lean-toolchain')
        if kind and not lean:
            lean = data.decode().strip()
        kind, data = git.obj(tree + ':' + place + 'lake-manifest.json')
        if kind:
            for package in json.loads(data.decode()).get('packages', []):
                revs.setdefault(package.get('name'), package.get('rev', ''))
        kind, data = git.obj(tree + ':' + place + 'lakefile.toml')
        for name in ('mathlib', 'TauCeti'):
            m = re.search(r'name\s*=\s*"%s".*?rev\s*=\s*"([0-9a-f]{40})"' % name, data.decode(), re.S) if kind else None
            if m:
                revs.setdefault(name, m.group(1))
    return lean, revs.get('mathlib', ''), revs.get('TauCeti', '')


def read_target(t, repos, workdir):
    """Downloads one branch whole and counts each of its versions."""
    if t['url'] not in repos:
        repos[t['url']] = Git(os.path.join(workdir, re.sub(r'\W+', '_', t['url'].split('github.com/')[1])), t['url'])
    git = repos[t['url']]
    ref = 'refs/remotes/origin/' + t['branch']
    git.fetch('+refs/heads/%s:%s' % (t['branch'], ref))
    versions = []
    for row in git.run('log', '--first-parent', '--reverse', '--format=%H %T %cI', ref).split('\n'):
        if not row:
            continue
        commit, tree, date = row.split()
        top = git.under(tree, t['scope'])
        if not top:
            continue
        lean, rev, tau = named_revisions(git, tree, t['scope'])
        versions.append(dict(commit=commit, tree=top, date=date, c=tally(git, top), lean=lean, mathlib=rev, tau=tau))
        if sys.stderr.isatty():
            print('   %s: version %d (%s) read' % (t['key'], len(versions), date[:10]), end='\r', file=sys.stderr)
    return git, versions


def read_library(workdir, revisions):
    """For each Mathlib revision named: the two division rules, the library's own counts, and its lines on the zeta function."""
    lib, found = Git(os.path.join(workdir, 'leanprover_community_mathlib4_git'), MATHLIB), {}
    for rev in sorted(revisions):
        lib.fetch(rev, '--depth', '1')
        tree = lib.run('rev-parse', rev + '^{tree}').strip()
        basic = lib.text(rev + ':Mathlib/Algebra/GroupWithZero/Basic.lean').split('\n')
        defs = lib.text(rev + ':Mathlib/Algebra/GroupWithZero/Defs.lean').split('\n')
        d = [i for i, l in enumerate(basic) if re.match(r'\s*(?:@\[simp\]\s*)?theorem div_zero\b.*a / 0 = 0', l)]
        v = [i for i, l in enumerate(defs) if 'inv_zero : (0 : G₀)⁻¹ = 0' in l]
        pieces = []
        for what, path, start, size in PIECES:
            lines = lib.text(rev + ':' + path).split('\n')
            at = [i for i, l in enumerate(lines) if re.match(start, l)]
            pieces.append((what, path, at[0] + 1 if at else 0, lines[at[0]:at[0] + size] if at else []))
        found[rev] = dict(date=lib.run('log', '-1', '--format=%cI', rev).strip(), pieces=pieces,
                          div=(d[0] + 1, basic[d[0]].strip(), '@[simp]' in basic[d[0]] + basic[max(d[0] - 1, 0)]) if d else None,
                          inv=(v[0] + 1, defs[v[0]].strip()) if v else None,
                          whole=tally(lib, lib.under(tree, 'Mathlib')), zeta_files=tally(lib, lib.under(tree, LSERIES)),
                          zeta=any('/ Gammaℝ s' in l for l in pieces[2][3]) and any('div_zero' in l for l in pieces[4][3]))
    return found


def read_second_library(workdir, revisions):
    """Tau Ceti, the second library that some versions name: its own counts at the given revisions."""
    lib, found = Git(os.path.join(workdir, 'TauCetiProject_TauCeti_git'), TAUCETI), {}
    for rev in sorted(revisions):
        lib.fetch(rev, '--depth', '1')
        found[rev] = dict(date=lib.run('log', '-1', '--format=%cI', rev).strip(), whole=tally(lib, lib.under(lib.run('rev-parse', rev + '^{tree}').strip(), 'TauCeti')))
    return found


def read_checker(workdir, named):
    """The core library of Lean itself at each Lean version named: the lines that hand back a number for the counting numbers."""
    core, found = Git(os.path.join(workdir, 'leanprover_lean4_git_only_the_files_read'), LEAN), {}
    core.run('config', 'remote.origin.promisor', 'true')
    core.run('config', 'remote.origin.partialclonefilter', 'blob:none')
    for name in sorted(named):
        tag = name.split(':')[-1]
        core.fetch('refs/tags/%s:refs/tags/%s' % (tag, tag), '--depth', '1', '--filter=blob:none')
        found[name] = []
        for what, path, start in CORE:
            lines = core.text(tag + ':' + path).split('\n')
            at = [i for i, l in enumerate(lines) if re.search(start, l)]
            found[name].append((what, path, at[0] + 1 if at else 0, lines[at[0]].strip() if at else ''))
    return found


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--only', default='')
    ap.add_argument('--workdir', default='lean_proofs_download')
    args = ap.parse_args()
    os.makedirs(args.workdir, exist_ok=True)
    repos, done = {}, []
    for t in TARGETS:
        if args.only in t['key']:
            done.append((t,) + read_target(t, repos, args.workdir))
    library = read_library(args.workdir, {v['mathlib'] for _, _, vs in done for v in vs if v['mathlib']})
    second = read_second_library(args.workdir, {vs[-1]['tau'] for _, _, vs in done if vs[-1]['tau']})
    checker = read_checker(args.workdir, {v['lean'] for _, _, vs in done for v in vs if v['lean']})

    def holds(v, what='rules'):
        f = library.get(v['mathlib'])
        return bool(f and (f['zeta'] if what == 'zeta' else f['div'] and f['div'][2] and f['inv']))

    print('PUBLIC LEAN PROOFS: THE LINES THAT CALL A RULE WHICH HANDS BACK A NUMBER FOR A DIVISION BY ZERO')
    print('   printed by division_by_zero_rules_in_public_lean_proofs-r1-20261207.py; every number is a count of lines unless it says otherwise')
    print('   the repositories were read on ' + time.strftime('%d %B %Y at %H:%M UTC', time.gmtime()) + '; a branch that is still being changed will have newer versions later')
    print()
    print('PART 1.  THE SHORT ANSWER, ONE BLOCK FOR EACH PROOF')
    for t, git, vs in done:
        named = [v['c']['either'] for v in vs]
        pair = [('first version', vs[0]['c']), ('newest version', vs[-1]['c'])] if len(vs) > 1 else [('its one version', vs[0]['c'])]

        def both(text):
            return '; '.join('%s %s' % (label, text(c)) for label, c in pair)

        print()
        print('  ' + t['title'])
        print('     read: %s, branch %s%s' % (t['url'], t['branch'], (', folder ' + t['scope']) if t['scope'] else ''))
        print('     versions read: %s, from %s (commit %s) to %s (commit %s)' % (fmt(len(vs)), vs[0]['date'][:10], vs[0]['commit'][:8], vs[-1]['date'][:10], vs[-1]['commit'][:8]))
        print('     size: ' + both(lambda c: '%s .lean files, %s lines, %s of them lines of code' % (fmt(c['files']), fmt(c['lines']), fmt(c['code']))))
        print('     THE LIBRARY. Versions built on a Mathlib revision that states a / 0 = 0, marks it for the simplifier, and states that the inverse of zero is zero: %s of %s'
              % (fmt(sum(holds(v) for v in vs)), fmt(len(vs))))
        if any(v['c']['zeta'] for v in vs):
            print('     THE STATEMENT. Versions built on a Mathlib revision that defines the zeta function as a quotient and obtains its zeros at -2, -4, -6, ... with div_zero: %s of %s'
                  % (fmt(sum(holds(v, 'zeta') for v in vs)), fmt(len(vs))))
            print('        lines of code that write the name of that function, riemannZeta: ' + both(lambda c: fmt(c['zeta'])))
        if any(v['tau'] for v in vs):
            print('     A SECOND LIBRARY. Versions that name the library Tau Ceti beside Mathlib: %s of %s, at %s different revisions of it' % (fmt(sum(1 for v in vs if v['tau'])), fmt(len(vs)), fmt(len({v['tau'] for v in vs if v['tau']}))))
        print('     BY NAME. Versions in which at least one line of code names div_zero or inv_zero: %s of %s' % (fmt(sum(1 for x in named if x)), fmt(len(vs))))
        print('        lines of code that name div_zero or inv_zero (a line that names both is counted once): ' + both(lambda c: fmt(c['either']))
              + ('; fewest in any version %s; most in any version %s' % (fmt(min(named)), fmt(max(named))) if len(vs) > 1 else ''))
        print('        each name, lines of code: ' + both(lambda c: 'div_zero %s and inv_zero %s' % (fmt(c['div_zero']), fmt(c['inv_zero']))))
        print('     ALL %d RULES. Lines of code that name at least one of the %d rules of this script: ' % (len(RULES), len(RULES)) + both(lambda c: fmt(c['any'])))
        print('     WITHOUT A NAME. Lines of code that call the simplifier with its whole rule set: ' + both(lambda c: fmt(c['simp'])))
        print('     IN WORDS. Lines, comments included, that say "division by zero" or "junk value": ' + both(lambda c: fmt(c['says'])))

    print()
    print('PART 2.  WHAT THE PROOFS ARE BUILT ON: THE LIBRARY MATHLIB AT EACH REVISION THAT A VERSION NAMES, THE SECOND LIBRARY, AND THE CHECKER ITSELF')
    for rev, f in sorted(library.items(), key=lambda kv: kv[1]['date']):
        users = ['%s (%s versions)' % (t['key'], fmt(sum(1 for v in vs if v['mathlib'] == rev))) for t, _, vs in done if any(v['mathlib'] == rev for v in vs)]
        print()
        print('  Mathlib revision %s of %s, named by: %s' % (rev[:8], f['date'][:10], '; '.join(users)))
        if f['div']:
            print('     Mathlib/Algebra/GroupWithZero/Basic.lean, line %d: %s   [marked @[simp], the mark that hands a rule to the simplifier: %s]' % (f['div'][0], f['div'][1], 'yes' if f['div'][2] else 'no'))
        if f['inv']:
            print('     Mathlib/Algebra/GroupWithZero/Defs.lean, line %d: %s' % (f['inv'][0], f['inv'][1]))
        w, z = f['whole'], f['zeta_files']
        print('     the library itself: %s .lean files, %s lines of code; div_zero named on %s lines of code, inv_zero on %s; the simplifier called with its whole rule set on %s'
              % (fmt(w['files']), fmt(w['code']), fmt(w['div_zero']), fmt(w['inv_zero']), fmt(w['simp'])))
        print('     its files on the zeta function and its relatives (folder %s): %s files; div_zero or inv_zero named on %s lines of code' % (LSERIES, fmt(z['files']), fmt(z['either'])))
        print('     the zeta function in this revision is a quotient, and its zeros at -2, -4, -6, ... are obtained with div_zero: %s' % ('yes' if f['zeta'] else 'no'))
        for what, path, at, block in f['pieces']:
            print('       %s' % what)
            print('          %s, line %d:' % (path, at) if at else '          not found in %s' % path)
            for l in block:
                print('             ' + l[:150])
    for t, _, vs in done:
        if any(not v['mathlib'] for v in vs):
            print('  %s: %s versions name no Mathlib revision in a file this script reads' % (t['key'], fmt(sum(1 for v in vs if not v['mathlib']))))
    for rev, f in sorted(second.items(), key=lambda kv: kv[1]['date']):
        w = f['whole']
        print()
        print('  THE SECOND LIBRARY, Tau Ceti (%s), at revision %s of %s, the revision named by the newest version of: %s' % (TAUCETI, rev[:8], f['date'][:10], '; '.join(t['key'] for t, _, vs in done if vs[-1]['tau'] == rev)))
        print('     %s .lean files, %s lines of code; div_zero named on %s lines of code, inv_zero on %s; at least one of the %d rules on %s; the simplifier called with its whole rule set on %s'
              % (fmt(w['files']), fmt(w['code']), fmt(w['div_zero']), fmt(w['inv_zero']), len(RULES), fmt(w['any']), fmt(w['simp'])))
        print('     lines of it, comments included, that say "division by zero" or "junk value" in words: %s' % fmt(w['says']))
    print()
    print('  THE CHECKER ITSELF. The core library of Lean (%s), at each Lean version that a version names:' % LEAN)
    for name, rows in sorted(checker.items()):
        print('     %s, named by: %s' % (name, '; '.join('%s (%s versions)' % (t['key'], fmt(sum(1 for v in vs if v['lean'] == name))) for t, _, vs in done if any(v['lean'] == name for v in vs))))
        for what, path, at, line in rows:
            print('        %s, line %d: %s   [%s]' % (path, at, line, what) if at else '        not found in %s: %s' % (path, what))

    print()
    print('PART 3.  FIRST AND NEWEST VERSION OF EACH PROOF: ITS FOLDERS, EVERY RULE NAME IT WRITES, AND THE LINES THEMSELVES')
    for t, git, vs in done:
        for label, v in ((('first version', vs[0]), ('newest version', vs[-1])) if len(vs) > 1 else (('its one version', vs[0]),)):
            print()
            print('  %s, %s: commit %s of %s; Lean: %s; Mathlib revision: %s' % (t['key'], label, v['commit'][:8], v['date'], v['lean'] or 'not named', v['mathlib'][:8] or 'not named'))
            for sub, n, s in git.folder(v['tree']):
                c = tally(git, s, sub) if sub else Counter()
                if c['files']:
                    print('     folder %-24s %7s files %10s lines %10s code | div_zero %4s | inv_zero %4s | any of the %d rules %5s | simplifier, whole rule set %7s'
                          % (n, fmt(c['files']), fmt(c['lines']), fmt(c['code']), fmt(c['div_zero']), fmt(c['inv_zero']), len(RULES), fmt(c['any']), fmt(c['simp'])))
            print('     rule name                             lines of code | lines, comments included | what the rule says')
            for n, what in RULES.items():
                if v['c']['all:' + n]:
                    print('       %-36s %8s | %8s | %s' % (n, fmt(v['c'][n]), fmt(v['c']['all:' + n]), what))
            print('       the six names counted on 30 November 2026, added up (a line that writes two of them is counted under each): %s lines of code' % fmt(sum(v['c'][n] for n in SIX)))
            print('       all %d names added up the same way: %s lines of code; lines of code that write at least one of them: %s' % (len(RULES), fmt(sum(v['c'][n] for n in RULES)), fmt(v['c']['any'])))
            for title, key, test in (('lines of code that name div_zero or inv_zero', 'either', lambda line, code: code if any(RX[n].search(code) for n in DIVISION) else ''),
                                     ('lines that say "division by zero" or "junk value" in words', 'says', lambda line, code: line if SAYS.search(line) else '')):
                hits = list(matching_lines(git, v['tree'], key, test))
                print('     %s: %s%s' % (title, fmt(len(hits)), ' (the first 10 follow)' if len(hits) > 10 else ''))
                for path, k, text in hits[:10]:
                    print('       %s:%d: %s' % (path, k, text))

    print()
    print('PART 4.  EVERY VERSION, ONE ROW EACH')
    print('  columns: number | date | commit | .lean files | lines | lines of code | lines of code that name div_zero | inv_zero | at least one of the')
    print('  %d rules | lines of code that call the simplifier with its whole rule set | the library states a / 0 = 0 and marks it for the simplifier' % len(RULES))
    for t, git, vs in done:
        print()
        print('  ' + t['key'])
        for k, v in enumerate(vs, 1):
            c = v['c']
            print('  %4d | %s | %s | %7s | %10s | %10s | %4s | %4s | %5s | %7s | %s'
                  % (k, v['date'][:10], v['commit'][:8], fmt(c['files']), fmt(c['lines']), fmt(c['code']), fmt(c['div_zero']), fmt(c['inv_zero']), fmt(c['any']), fmt(c['simp']), 'yes' if holds(v) else 'no'))

    print()
    print('PART 5.  FOR A READER WHO HAS LEAN: THE CHECKER ITSELF (this script does not run it)')
    print('  Lean accepted each of these lines without an error when the author had them checked on 30 November 2026.')
    print('  With Lean alone and no library:')
    print('     theorem one_div_zero : (1 : Nat) / 0 = 0 := rfl')
    print('     theorem seven_mod_zero : (7 : Nat) % 0 = 7 := rfl')
    print('  With the library Mathlib:')
    print('     import Mathlib')
    print('     example : (1 : ℝ) / 0 = 0 := div_zero 1')

    print()
    print('PART 6.  CHECKS: THE FIGURES OF THE VERSIONS WHOSE COMMITS CANNOT CHANGE')
    passed = total = 0
    for key, commit, folder, what, want in EXPECT:
        for t, git, vs in done:
            for v in vs:
                if t['key'] == key and v['commit'].startswith(commit):
                    got = tally(git, git.under(v['tree'], folder))[what]
                    total, passed = total + 1, passed + (got == want)
                    print('  [%s] %s, commit %s, %s: %s: %s (the figure on record: %s)' % ('pass' if got == want else 'DIFFERS', key, commit, 'folder ' + folder if folder else 'all of it', LABEL[what], fmt(got), fmt(want)))
    print('  %d of %d checks pass' % (passed, total))

    print()
    print('PART 7.  THIS SCRIPT')
    src = open(os.path.abspath(__file__), encoding='utf-8').read().rstrip('\n').split('\n')
    doc_end = ast.parse('\n'.join(src)).body[0].end_lineno
    code = [l for k, l in enumerate(src, 1) if k > doc_end and l.strip() and not l.strip().startswith('#')]
    print('  this script has %s lines; %s of them are lines of code, and the rest are its description, its comments and blank lines' % (fmt(len(src)), fmt(len(code))))
    print('  it read %s different .lean files and %s different folders, each once; versions of the proofs read: %s; revisions of the library read: %s'
          % (fmt(READ['files']), fmt(READ['folders']), fmt(sum(len(vs) for _, _, vs in done)), fmt(len(library))))


if __name__ == '__main__':
    main()
