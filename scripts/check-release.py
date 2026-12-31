#!/usr/bin/env python3
"""Offline consistency checks for the modular distribution, without invoking Lean."""
import hashlib
import json
import re
import runpy
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
source = runpy.run_path(str(ROOT / 'scripts/update-source-map.py'))


def check(ok, reason):
    if not ok:
        raise SystemExit(reason)


def read_json(path):
    return json.loads((ROOT / path).read_text(encoding='utf-8'))


def validate():
    data = read_json('docs/source-map.json')
    check(data == source['generate'](), 'Stale source map. Run scripts/update-source-map.py.')
    modules = data['modules']
    roots = set(data['roots'].values())
    library = {row['module'] for row in modules} | {Path(p).stem for p in roots}
    files = {row['path'] for row in modules} | roots
    check(len(library) == len(modules) + len(roots), 'Duplicate library module')
    check({m['module'] for m in modules if not m['reachableFromPackageRoot']} ==
          {'TreeCalculusMathlib.AxiomAudit'}, 'Unexpected module outside package roots')

    experiments = read_json('experiments/catalog.json')
    drafts = {row['module'] for row in experiments}
    check(len(drafts) == len(experiments) and not library & drafts, 'Duplicate module')
    paths = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'experiments').rglob('*.lean')}
    check(paths == {e['path'] for e in experiments}, 'Draft list differs from disk')
    for row in experiments:
        name = row['module']
        base = 'experiments/mathlib/' if name.startswith('TreeCalculusMathlib.') else 'experiments/'
        check(row['path'] == base + name.replace('.', '/') + '.lean', name)
        digest = hashlib.sha256((ROOT / row['path']).read_bytes()).hexdigest()
        check(digest == row['sha256'], 'Draft hash differs for ' + name)
    for path in sorted(files | paths):
        for dep in source['imports']((ROOT / path).read_text(encoding='utf-8')):
            if dep.startswith('TreeCalculus'):
                check(dep in library or (path in paths and dep in drafts), f'{path} imports {dep}')

    catalog = read_json('docs/research/catalog.json')
    check(len({r['id'] for r in catalog}) == len(catalog), 'Duplicate topic')
    covered = set()
    for row in catalog:
        page = ROOT / 'docs/research' / row['page']
        text = page.read_text(encoding='utf-8')
        sources = set(row.get('sources', []))
        check(sources <= files, 'Missing source for ' + row['id'])
        selected = {e['path'] for e in experiments if e['topic'] == row['id']}
        check(selected == set(row.get('experiments', [])), 'Draft mismatch for ' + row['id'])
        check(all('(../../' + p + ')' in text for p in sources | selected), str(page))
        covered |= selected
    check(covered == paths, 'Orphan experiment')
    for folder in ['docs', 'experiments', 'index', 'tests', '.']:
        for path in (ROOT / folder).glob('*.md' if folder == '.' else '**/*.md'):
            for target in re.findall(r'\]\(([^ )]+)\)', path.read_text(encoding='utf-8')):
                local = unquote(target.split('#')[0])
                if local and ':' not in local:
                    dest = (path.parent / local).resolve()
                    check(dest.is_relative_to(ROOT) and dest.exists(), f'Broken link {path} -> {local}')
    checks = (ROOT / 'scripts/check-all.sh').read_text()
    docs = set((ROOT / 'docs/out').glob('*/check_names.lean'))
    check(len(docs) == 7, 'Expected seven document checks')
    for path in docs:
        check('../' + path.relative_to(ROOT).as_posix() in checks, 'Missing check for ' + str(path))
        check('#check ' in path.read_text(), 'Empty check ' + str(path))
    print(f'{len(library)-1} library modules including roots, one audit, {len(catalog)} topics, '
          f'{len(drafts)} experiments and {len(docs)} document checks. Offline checks passed.')


if __name__ == '__main__':
    validate()
