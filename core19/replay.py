"""Rebuild the order-19 case split, compare clauses and optionally replay all nine DRAT proofs."""
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'six'))
from replay import SOURCE, SOURCE_HASH, digest, obtain, require, statuses, verify

RELEASE = 'https://github.com/sergiopereez/erdos-112/releases/download/core19-v1/'
CASES = ['P5', 'P6', 'P7', 'E10', 'P5842', 'P5853', 'P5884', 'P5874', 'E5874']
ENCODERS = ['density57', 'extend57', 'density58', 'extend58']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--assets', type=Path, default=HERE / 'assets')
    parser.add_argument('--checker-source', type=Path)
    parser.add_argument('--verify', action='store_true')
    parser.add_argument('--fetch', action='store_true')
    args = parser.parse_args()
    require(not args.fetch or args.verify, '--fetch requires --verify')
    rows = json.loads((HERE / 'manifest.json').read_text())
    require([m['case'] for m in rows] == CASES, 'Bad case list')
    checksums = ''.join(f"{m['sha256_archivo']}  {m['prueba']}\n" for m in rows)
    require(checksums == (HERE / 'SHA256SUMS').read_text(), 'Inconsistent manifest')
    with tempfile.TemporaryDirectory() as work:
        wd = Path(work)
        for sub in ('57', '58'):
            (wd / sub).mkdir()
        for src in ENCODERS:
            sp.run([os.environ.get('CXX', 'c++'), '-O2', '-std=c++17',
                    HERE / (src + '.cpp'), '-o', wd / src], check=True)
        for m in rows:
            name = m['case']
            require(m['cnf'] == name + '.cnf' and m['prueba'] == name + '.drat.gz', name)
            require(m['opciones'] == ['-i', '-t', '2147483647'], 'Wrong DRAT options')
            require(m['program'] in ENCODERS, 'Bad program')
            log = HERE / 'logs' / (name + '.log')
            require(digest(log) == m['sha256_log'] and statuses(log.read_bytes()) == [b's VERIFIED'],
                    f'Wrong historical log for {name}')
            cnf = wd / m['program'][-2:] / m['cnf']
            sp.run([wd / m['program'], name[1:], 'unused', cnf], check=True)
            require(digest(cnf) == m['sha256_cnf'], f'Bad DIMACS digest for {name}')
        for sub in ('57', '58'):
            sp.run([sys.executable, '-B', HERE / ('read' + sub + '.py')], cwd=wd / sub, check=True)
        if args.verify:
            c = args.checker_source or args.assets / 'drat-trim.c'
            obtain(c, SOURCE, SOURCE_HASH, args.fetch)
            sp.run([os.environ.get('CC', 'cc'), '-O2', c, '-o', wd / 'drat-trim'], check=True)
            for m in rows:
                proof = args.assets / m['prueba']
                obtain(proof, RELEASE + proof.name, m['sha256_archivo'], args.fetch)
                require(proof.stat().st_size == m['bytes_archivo'], 'Bad archive length')
                print('Checking', m['case'], flush=True)
                verify(wd / 'drat-trim', wd / m['program'][-2:] / m['cnf'], proof, m, wd)
        print('Cases checked:', ', '.join(CASES), '| live DRAT replay:', args.verify)


if __name__ == '__main__':
    main()
