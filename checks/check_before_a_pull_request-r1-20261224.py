#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
check_before_a_pull_request-r1-20261224.py

Run this on the folder of a repository before its changes are offered for merging. It reads the files as they stand and looks for:

  1. links between the repository's own files that point to a file which is not there;
  2. matter that must not reach a public repository: an e-mail address, an access token or key, a telephone number,
     the address of a private chat or of a private Drive file, the account's own name inside a file (when the name is
     given with --account), an earlier spelling of the author's name, and rough language;
  3. sentences that rest on the author's word where the source, the arithmetic, the dictionary or the measurement
     can carry them;
  4. files too large for GitHub (over 100 MiB is refused; over 50 MiB draws a warning).

It prints counts and places (file and line). For matter of kind 2 it never prints the text it found.
It ends with the line "TO LOOK AT: N" and returns 1 when N is above zero.

The words of kind 2 that this program searches for are stored in rot13, so that this file does not itself hold them.

Usage:  python3 -I checks/check_before_a_pull_request-r1-20261224.py [folder] [--account NAME]

Copyright (c) 2026 Grimm Oracular Δαίμων. Licensed under the MIT License.
Written by Claude Fable 5.2 (claude-fable-5-2) via claude.ai, 24 December 2026, under the author's direction. The searches
of kinds 2 and 3 follow two programs of 22 December 2026 by Claude Opus 5.6, which read a repository's whole history.
"""
import codecs, os, re, sys, urllib.parse

args = [a for a in sys.argv[1:]]
account = None
if '--account' in args:
    i = args.index('--account'); account = args[i + 1]; del args[i:i + 2]
root = os.path.abspath(args[0] if args else '.')
r13 = lambda s: codecs.decode(s, 'rot13')

TEXT = ('.md', '.txt', '.html', '.htm', '.py', '.yml', '.yaml', '.lean', '.csv', '.tsv', '.json', '.toml', '.css', '.js',
        '.srt', '.vtt', '.sh', '.cfg', '.ini')
SKIP_DIRS = {'.git', 'node_modules', '.lake'}

PRIVATE = {
    'an e-mail address': (r"(?<![\w.+-])[A-Za-z0-9][A-Za-z0-9._%+-]*@(?!users\.noreply\.github\.com|v\d|anthropic\.com|example\.(?:com|org))"
                          r"[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.(?:com|org|net|ai|edu|io|me|gov|uk|de)\b", re.I),
    'an access token or key': (r"gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-[A-Za-z0-9_-]{20,}|AIza[0-9A-Za-z_-]{30,}"
                               r"|xox[abpr]-[0-9A-Za-z-]{10,}|-----BEGIN [A-Z ]*PRIVATE KEY-----|AKIA[0-9A-Z]{16}", 0),
    'a telephone number': (r"(?<![\d.])(?:\+1[ .-]?)?\(?[2-9]\d{2}\)?[ .-][2-9]\d{2}[ .-]\d{4}(?![\d.])", 0),
    'the address of a private chat or Drive file': (r"gemini\.google\.com/(?:u/\d/)?app/[0-9a-f]{6,}|claude\.ai/chat/[0-9a-f-]{8,}"
                                                    r"|chatgpt\.com/c/[0-9a-f-]{8,}|(?:drive|docs)\.google\.com/(?:file/d|document/d|drive/folders)/[\w-]{10,}", re.I),
    'an earlier spelling of the author\'s name': (r13(r"Tevz Birermnybhf|Tevzz Benphyne Qæzba|Tevzz Benphyne δαίμων"), 0),
    'rough language': (r"\b(?:" + r13(r"shpx\j*|fuvg\j*|ohyyfuvg|nffubyr|wnpxnff|ovgpu\j*|tbqqnza\j*").replace(r'\j', r'\w') + r")\b", re.I),
}
if account:
    PRIVATE["the account's own name inside a file"] = (re.escape(account), re.I)

RESTS = {
    'position-holder': r"position-holder",
    'his position': r"\b[Hh]is position\b",
    'the author holds, says, asks or believes': r"\b[Tt]he author (?:holds|says|asks|believes|maintains)\b",
    'what he said in a session': r"\b[Hh]is (?:sentence|words) of that day\b|\bhe said\b",
}

MD = re.compile(r'(?<!\\)\]\(\s*<?([^)\s>]+)>?(?:\s+"[^"]*")?\s*\)')
HT = re.compile(r'''(?:href|src)\s*=\s*["']([^"'#][^"']*)["']''', re.I)

files = []
for d, ds, fs in os.walk(root):
    ds[:] = [x for x in ds if x not in SKIP_DIRS]
    for f in fs:
        files.append(os.path.join(d, f))
files.sort()
rel = lambda p: os.path.relpath(p, root)
me = os.path.basename(__file__)

broken, private, rests, big, warn = [], {k: [] for k in PRIVATE}, {k: [] for k in RESTS}, [], []
links = 0
for p in files:
    size = os.path.getsize(p)
    if size > 100 * 2**20: big.append((rel(p), size))
    elif size > 50 * 2**20: warn.append((rel(p), size))
    low = p.lower()
    if not (low.endswith(TEXT) or os.path.basename(p) in ('LICENSE', 'CLAUDE.md', 'lean-toolchain')): continue
    try:
        text = open(p, encoding='utf-8', errors='replace').read()
    except OSError:
        continue
    if low.endswith(('.md', '.html', '.htm')):
        if low.endswith('.md'):
            body = re.sub(r'```.*?```', '', text, flags=re.S); body = re.sub(r'`[^`\n]*`', '', body); found = MD.findall(body)
        else:
            # the text between <script> and </script> is program text, where a link can be put together from parts
            found = HT.findall(re.sub(r'(<script\b[^>]*>).*?</script>', r'\1</script>', text, flags=re.S | re.I))
        for link in found:
            if re.match(r'^[a-zA-Z][a-zA-Z0-9+.-]*:', link) or link.startswith(('#', '//')) or '${' in link or '{{' in link: continue
            target = urllib.parse.unquote(link.split('#')[0].split('?')[0])
            if not target: continue
            links += 1
            dest = os.path.normpath(os.path.join(os.path.dirname(p), target))
            if not (dest == root or dest.startswith(root + os.sep)) or not os.path.exists(dest):
                broken.append((rel(p), link))
    clean = re.sub(r'data:[a-z/+.-]+;base64,[A-Za-z0-9+/=]+', '', text)
    line_of = lambda pos: clean.count('\n', 0, pos) + 1
    for k, (rx, fl) in PRIVATE.items():
        for m in re.finditer(rx, clean, fl):
            private[k].append((rel(p), line_of(m.start())))
    if os.path.basename(p) != me and low.endswith(('.md', '.html', '.htm', '.txt', '.srt', '.vtt')):
        for k, rx in RESTS.items():
            for m in re.finditer(rx, clean):
                rests[k].append((rel(p), line_of(m.start())))

print('REPORT of ' + me)
print('folder read: %s; files: %d' % (os.path.basename(root), len(files)))
print('1. Links between the repository\'s own files: %d read; pointing to a file that is not there: %d' % (links, len(broken)))
for f, l in broken[:40]: print('      %s -> %s' % (f, l))
n2 = sum(len(v) for v in private.values())
print('2. Matter that must not reach a public repository: %d places' % n2)
for k, v in private.items():
    print('      %s: %d' % (k, len(v)) + (''.join('\n         %s, line %d' % x for x in v[:12]) if v else ''))
n3 = sum(len(v) for v in rests.values())
print('3. Sentences that rest on the author\'s word: %d places' % n3)
for k, v in rests.items():
    print('      %s: %d' % (k, len(v)) + (''.join('\n         %s, line %d' % x for x in v[:12]) if v else ''))
print('4. Files over 100 MiB, which GitHub refuses: %d; files over 50 MiB, which draw a warning: %d' % (len(big), len(warn)))
for f, s in big + warn: print('      %s: %s bytes' % (f, format(s, ',')))
total = len(broken) + n2 + n3 + len(big)
print('TO LOOK AT: %d' % total)
sys.exit(1 if total else 0)
