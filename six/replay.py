"""Regenerate six rooted instances. Optionally replay individual binary DRAT proofs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile
import shutil
import urllib.request

HERE = Path(__file__).resolve().parent
RELEASE = 'https://github.com/sergiopereez/erdos-112/releases/download/six-v1/'
SOURCE = ('https://raw.githubusercontent.com/marijnheule/drat-trim/'
          '2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c')
SOURCE_HASH = 'd834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee'


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def obtain(path, url, expected, fetch):
    if not path.exists():
        require(fetch, f'Missing {path}. Supply it or enable --fetch.')
        path.parent.mkdir(parents=True, exist_ok=True)
        print('Downloading', path.name, flush=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            tmp = Path(temp) / path.name
            # System curl can use the platform trust store independently of Python.
            if shutil.which('curl'):
                sp.run(['curl', '-q', '--proto', '=https', '--proto-redir', '=https',
                        '--fail', '--location', '--silent', '--show-error', '--retry', '2',
                        '--output', tmp, url], check=True)
            else:
                with urllib.request.urlopen(url, timeout=180) as src, tmp.open('xb') as dst:
                    while data := src.read(1024 * 1024):
                        dst.write(data)
            require(digest(tmp) == expected, f'Unexpected SHA-256 for downloaded {path.name}')
            os.link(tmp, path)
    require(digest(path) == expected, f'Bad SHA-256 for {path}')


def statuses(data):
    return [s for s in data.splitlines() if s.startswith(b's ')]


def verify(tool, cnf, proof, m, wd):
    log = wd / 'current.log'
    with log.open('wb') as out, gzip.open(proof, 'rb') as f:
        with sp.Popen([tool, cnf, *m['opciones']], stdin=sp.PIPE, stdout=out,
                      stderr=sp.STDOUT) as proc:
            raw = hashlib.sha256()
            length = 0
            with proc.stdin:
                while chunk := f.read(1024 * 1024):
                    raw.update(chunk)
                    length += len(chunk)
                    proc.stdin.write(chunk)
    data = log.read_bytes()
    print(data.decode('utf-8', 'replace'), flush=True)
    require(raw.hexdigest() == m['sha256_drat'] and length == m['bytes_drat'], 'Wrong DRAT stream')
    require(proc.returncode == 0 and statuses(data) == [b's VERIFIED'], 'DRAT check failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', type=int, nargs='*', help='case numbers in 1..6 (default all)')
    parser.add_argument('--assets', type=Path, default=HERE / 'assets')
    parser.add_argument('--checker-source', type=Path)
    parser.add_argument('--verify', action='store_true', help='also run drat-trim')
    parser.add_argument('--fetch', action='store_true', help='download missing proofs and checker source')
    args = parser.parse_args()
    require(not args.fetch or args.verify, '--fetch requires --verify')
    selected = args.cases or list(range(1, 7))
    require(all(i in range(1, 7) for i in selected), 'Expected case numbers in 1..6')
    rows = json.loads((HERE / 'manifest.json').read_text())
    require([m['case'] for m in rows] == list(range(1, 7)), 'Bad case list')
    checksums = ''.join(f"{m['sha256_archivo']}  {m['prueba']}\n" for m in rows)
    require(checksums == (HERE / 'SHA256SUMS').read_text(), 'Inconsistent manifest')
    with tempfile.TemporaryDirectory() as work:
        wd = Path(work)
        for src in ('encode', 'leer'):
            sp.run([os.environ.get('CXX', 'c++'), '-O2', '-std=c++17',
                    HERE / (src + '.cpp'), '-o', wd / src], check=True)
        if args.verify:
            c = args.checker_source or args.assets / 'drat-trim.c'
            obtain(c, SOURCE, SOURCE_HASH, args.fetch)
            sp.run([os.environ.get('CC', 'cc'), '-O2', c, '-o', wd / 'drat-trim'], check=True)
        for i in selected:
            m = rows[i-1]
            name = f'r{i}'
            require(m['cnf'] == name + '.cnf' and m['prueba'] == name + '.drat.gz', name)
            require(m['opciones'] == ['-i', '-t', '2147483647'], 'Wrong DRAT options')
            log = HERE / 'logs' / (name + '.log')
            require(digest(log) == m['sha256_log'] and statuses(log.read_bytes()) == [b's VERIFIED'],
                    f'Wrong historical log for {name}')
            cnf = wd / m['cnf']
            sp.run([wd / 'encode', str(i), cnf], check=True)
            require(digest(cnf) == m['sha256_cnf'], f'Bad DIMACS digest for {name}')
            sp.run([wd / 'leer', str(i), cnf], check=True)
            if args.verify:
                proof = args.assets / m['prueba']
                obtain(proof, RELEASE + proof.name, m['sha256_archivo'], args.fetch)
                require(proof.stat().st_size == m['bytes_archivo'], 'Bad archive length')
                verify(wd / 'drat-trim', cnf, proof, m, wd)
            cnf.unlink()
        print('Cases checked:', selected, '| live DRAT replay:', args.verify)


if __name__ == '__main__':
    main()
