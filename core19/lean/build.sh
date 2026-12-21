#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
cd ../../formal
export LEAN_PATH="$root" LEAN_NUM_THREADS=1
for f in Diecinueve Minimos PisoBajo Cyclic19 Blocks58 CoreResult Examples19; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$root" -o "$root/$f.olean" "$root/$f.lean"
  lake env leanchecker -v "$f"
done
