#!/usr/bin/env python3
"""Generate a lightweight source/import map. Does not invoke Lean or infer proof status."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def uncomment(text):
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        pair = text[i:i + 2]
        c = text[i]
        if depth:
            if pair == '/-':
                depth += 1
                out.extend('  ')
                i += 2
            elif pair == '-/':
                depth -= 1
                out.extend('  ')
                i += 2
            else:
                out.append('\n' if c == '\n' else ' ')
                i += 1
        elif string:
            out.append('\n' if c == '\n' else ' ')
            if c == '\\' and i + 1 < len(text):
                out.append(' ')
                i += 2
            else:
                string = c != '"'
                i += 1
        elif pair == '/-':
            depth = 1
            out.extend('  ')
            i += 2
        elif pair == '--':
            end = text.find('\n', i)
            end = len(text) if end < 0 else end
            out.extend(' ' * (end - i))
            i = end
        else:
            string = c == '"'
            out.append(' ' if string else c)
            i += 1
    return ''.join(out)


def imports(text):
    return [name for line in re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)', uncomment(text), re.M)
            for name in line.split()]


def generate():
    entries = []
    for directory, package, prefix in [('TreeCalculus', 'native', ''),
                                       ('mathlib/TreeCalculusMathlib', 'mathlib-bridge', 'mathlib/')]:
        for p in sorted((ROOT / directory).rglob('*.lean')):
            path = p.relative_to(ROOT).as_posix()
            module = path.removeprefix(prefix).removesuffix('.lean').replace('/', '.')
            body = p.read_bytes()
            entries.append(dict(module=module, path=path, package=package,
                                sha256=hashlib.sha256(body).hexdigest(),
                                directImports=imports(body.decode())))
    table = {x['module']: x for x in entries}
    roots = {'native': 'TreeCalculus.lean', 'mathlib-bridge': 'mathlib/TreeCalculusMathlib.lean'}
    for package, path in roots.items():
        seen, pending = set(), imports((ROOT / path).read_text())
        while pending:
            name = pending.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in table:
                pending.extend(table[name]['directImports'])
        for x in entries:
            if x['package'] == package:
                x['reachableFromPackageRoot'] = x['module'] in seen
    return {'schemaVersion': 1,
            'description': 'Filesystem hashes and lexical direct imports only; not Lean elaboration, theorem validation or the generated ProofIndex.',
            'roots': roots, 'modules': entries}


if __name__ == '__main__':
    data = generate()
    (ROOT / 'docs/source-map.json').write_text(json.dumps(data, indent=2) + '\n')
    print(f"Mapped {len(data['modules'])} source modules; no Lean invoked.")
