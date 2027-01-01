#!/usr/bin/env python3
"""Search the committed proof index without Lean, a network or third-party packages."""
import argparse
import json
from pathlib import Path

INDEX = Path(__file__).resolve().parents[1] / 'index'


def entries(kind):
    rows = json.loads((INDEX / (kind + 's.json')).read_text(encoding='utf-8'))
    if kind == 'claim':
        rows = rows['claims']
    for row in rows:
        if kind == 'claim':
            name = row['id']
            evidence = ' '.join(e['short'] for e in row['evidence'])
            info = f"{row['title']} [{row['status']}]"
            detail = '\n'.join([row['statement'], row['caveats'], evidence]).strip()
        elif kind == 'module':
            name = row['module']
            info = row['file']
            detail = row.get('header') or ''
        else:
            name = row['short']
            info = f"{row['file']}:{row['line']} ({row['kind']})"
            detail = '\n'.join([row.get('statement') or '', row.get('doc') or '']).strip()
        yield name, info, detail, row.get('name', name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('words', nargs='+', help='all fragments must match, ignoring case')
    parser.add_argument('--kind', choices=['declaration', 'module', 'claim'], default='declaration')
    parser.add_argument('--limit', type=int, default=10)
    parser.add_argument('--detail', action='store_true', help='print statement or module header')
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('--limit must be positive')
    terms = [word.casefold() for word in args.words]
    matches = []
    for name, info, detail, full in entries(args.kind):
        label = name.casefold()
        fields = ' '.join([label, info, detail, full]).casefold()
        if all(word in fields for word in terms):
            rank = (terms != [label] and terms != [full.casefold()],
                    not all(word in label for word in terms))
            matches.append((rank, name, info, detail))
    for _, name, info, detail in sorted(matches)[:args.limit]:
        print(f'{name}  {info}')
        if args.detail and detail:
            print(detail, end='\n\n')
    print(f'{len(matches)} matches, showing {min(args.limit, len(matches))}')


if __name__ == '__main__':
    main()
