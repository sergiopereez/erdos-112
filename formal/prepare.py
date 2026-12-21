"""Reproduce the five adapted K63 modules from pinned, separately hosted originals."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
REV = 'f3212344cc30304bc7cc301f564c76f2d930f41d'
URL = f'https://raw.githubusercontent.com/MOAI-cloud/Digraph-Ramsey-number/{REV}/lean/'


def hashes(file):
    return {path: h for h, path in (line.split() for line in (ROOT / file).read_text().splitlines())}


def check(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'Unexpected SHA-256 for {name}')


def adapt(name, data):
    lines = data.decode('utf-8').splitlines(keepends=True)
    if name == 'K63/Defs.lean':
        # Keep the definitions through Forces. Remove the unrelated 31-vertex assumptions.
        return (ROOT / 'imports.txt').read_bytes() + ''.join(
            lines[3:4] + lines[10:72] + lines[74:75] + lines[126:]).encode()
    if name == 'K63/Lemmas.lean':
        lines[4:4] = ['import Mathlib.Algebra.Order.BigOperators.Group.Finset\n',
                      'import Mathlib.Algebra.Group.Action.Defs\n']
    if name == 'K63/Small.lean':
        lines[3:5] = [lines[3].split('.  Only')[0] + '.\n']
    return ''.join(lines).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, help='local path to the original lean directory containing K63/')
    args = parser.parse_args()
    base = hashes('BASE.sha256')
    initial = hashes('upstream.sha256')
    if set(initial) != set(base):
        raise ValueError('Different file lists')
    with tempfile.TemporaryDirectory() as work:
        for name, h in sorted(initial.items()):
            dst = ROOT / name
            if dst.exists():
                check(dst.read_bytes(), base[name], name)
                print('Already checked', name)
                continue
            if args.upstream:
                data = (args.upstream / name).read_bytes()
            else:
                src = Path(work) / dst.name
                sp.run(['curl', '-q', '--proto', '=https', '--proto-redir', '=https',
                        '--fail', '--location', '--silent', '--show-error', '--retry', '2',
                        '--output', src, URL + name], check=True)
                data = src.read_bytes()
            check(data, h, 'source ' + name)
            result = adapt(name, data)
            check(result, base[name], 'adapted ' + name)
            dst.parent.mkdir(exist_ok=True)
            with dst.open('xb') as f:
                f.write(result)
            print('Prepared', name)


if __name__ == '__main__':
    main()
