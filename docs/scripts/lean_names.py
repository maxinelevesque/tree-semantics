#!/usr/bin/env python3
"""Resolve the Lean names cited in a document against the Lean sources.

Usage:
    python3 lean_names.py <lean file or directory> <document.md|.tex> [more documents...]
        [--lean-out check_names.lean] [--map-out name_map.tsv]

It does two things.

1. Parses the Lean sources textually (namespace / end blocks and declaration
   headers) to list every declared name, fully qualified.
2. Extracts every name written in code font in the documents (`Tree.rice` in
   Markdown, \\lean{Tree.rice} or \\texttt{Tree.rice} in LaTeX), resolves each
   against the declared names, and reports the ones that do not resolve or
   are ambiguous.

With --lean-out it writes a Lean file of `#check @Full.Name` lines; compiling
that file is the real test, since this script only reads text. With --map-out
it writes cited name, full name and source file, which is the raw material
for a theorem index.

Named instances are indexed; anonymous ones cannot be cited.

A name cited without its namespace (for example `fork_inj` straight after
`TreeAlgebra.stem_inj`) resolves if exactly one declaration ends with it; if
several do, all are listed and marked AMBIGUOUS. Names from other libraries
(`Nat.Partrec`) are reported UNRESOLVED unless that library's sources are on
the path given; that is expected.
"""
import os, re, sys

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\s+([^\s:({\[]+)')
NS = re.compile(r'^\s*namespace\s+(\S+)')
END = re.compile(r'^\s*end\s+(\S+)\s*$')

def declared(path):
    files = []
    if os.path.isdir(path):
        for root, _, names in os.walk(path):
            if '.lake' in root.split(os.sep):
                continue
            files += [os.path.join(root, n) for n in names if n.endswith('.lean')]
    else:
        files = [path]
    out = {}
    for f in sorted(files):
        stack, in_comment = [], 0
        for line in open(f, encoding='utf-8', errors='replace'):
            # crude block-comment tracking; good enough for declaration headers
            opens, closes = line.count('/-'), line.count('-/')
            if in_comment:
                in_comment += opens - closes
                in_comment = max(in_comment, 0)
                continue
            if opens > closes:
                in_comment += opens - closes
                continue
            m = NS.match(line)
            if m:
                stack.append(m.group(1)); continue
            m = END.match(line)
            if m and stack and stack[-1].split('.')[-1] == m.group(1).split('.')[-1]:
                stack.pop(); continue
            m = DECL.match(line)
            if m:  # anonymous instances never match (the name group excludes ':' and '('); named ones do
                name = m.group(2)
                if name.startswith('_root_.'):
                    full = name[len('_root_.'):]
                else:
                    full = '.'.join(stack + [name])
                out.setdefault(full, f)
    return out

MD_CODE = re.compile(r'`([^`\n]+)`')
TEX_CODE = re.compile(r'\\(?:lean|leanref|texttt|code)\{([^}]+)\}')
NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_'₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'₀-₉]*)*$")

def cited(doc):
    text = open(doc, encoding='utf-8', errors='replace').read()
    # drop fenced code blocks
    text = re.sub(r'```.*?```', '', text, flags=re.S)
    found = []
    for rx in (MD_CODE, TEX_CODE):
        for m in rx.finditer(text):
            s = m.group(1).replace('\\_', '_').strip()
            if s.rsplit('.', 1)[-1] in ('md', 'lean', 'toml', 'py', 'tex', 'bib', 'svg', 'tsv'):
                continue  # a file name, not a declaration
            if NAME.match(s) and ('.' in s or '_' in s):
                found.append(s)
    seen, out = set(), []
    for s in found:
        if s not in seen:
            seen.add(s); out.append(s)
    return out

def resolve(name, decls):
    if name in decls:
        return [name]
    hits = [d for d in decls if d.endswith('.' + name)]
    return sorted(hits, key=len)

def main(argv):
    args, lean_out, map_out = [], None, None
    it = iter(argv)
    for a in it:
        if a == '--lean-out': lean_out = next(it)
        elif a == '--map-out': map_out = next(it)
        else: args.append(a)
    if len(args) < 2:
        print(__doc__); return 2
    decls = declared(args[0])
    rows, bad = [], 0
    for doc in args[1:]:
        for name in cited(doc):
            hits = resolve(name, decls)
            if len(hits) == 1:
                rows.append((name, hits[0], decls[hits[0]], doc))
            elif not hits:
                bad += 1
                print(f'UNRESOLVED  {name}   (in {doc})')
            else:
                # keep every candidate; a person must say which one is meant
                for h in hits:
                    rows.append((name + '  [AMBIGUOUS]', h, decls[h], doc))
                print(f'AMBIGUOUS   {name}   -> {", ".join(hits[:4])}   (in {doc})')
    print(f'{len(decls)} declarations; {len(rows)} cited names resolved; {bad} unresolved')
    if map_out:
        with open(map_out, 'w', encoding='utf-8') as f:
            f.write('cited\tfull_name\tsource\tdocument\n')
            for r in rows: f.write('\t'.join(r) + '\n')
    if lean_out:
        with open(lean_out, 'w', encoding='utf-8') as f:
            f.write('import TreeCalculus\n\n-- Generated by docs/scripts/lean_names.py. Every name cited in the documents.\n')
            for full in sorted({r[1] for r in rows}):
                f.write(f'#check @{full}\n')
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
