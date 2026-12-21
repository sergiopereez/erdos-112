# Four equality cases

**All four CNFs are UNSAT.** These cases complement [six rooted instances](../six/README.md) by treating the equality alternative in the Lean reduction. The formulas have 180,162 variables and 683,663 clauses each.

| Case and raw log | Row masks | SAT wall seconds | Gzip bytes | Check wall seconds | Backward check |
|---|---|---:|---:|---:|---|
| [D1](logs/D1.log) | `3,7,13,25,30` | 2.59 | 1,956,640 | 2.27 | `s VERIFIED` |
| [D2](logs/D2.log) | `3,13,14,21,27` | 3.46 | 1,921,487 | 3.16 | `s VERIFIED` |
| [D3](logs/D3.log) | `3,13,21,25,30` | 12.60 | 5,265,778 | 6.63 | `s VERIFIED` |
| [D4](logs/D4.log) | `3,13,21,27,28` | 0.57 | 859,788 | 0.75 | `s VERIFIED` |

The [manifest](manifest.json) records the historical runs. The search used CaDiCaL with a 120,000-conflict cap for these four formulas. Each run completed with exit 20 and produced a complete proof. No conflict cap was used in the original group of six. In both groups an independent checker accepted the refutations.

## Mathematical assumptions and clause map

Each formula asks for a directed graph on 30 vertices with no loops, opposite arcs or transitive triangles, and with five in- and five out-neighbours at each vertex. For a non-edge $xy$, take $i$ and $j$ to be the numbers of common successors and predecessors respectively, and $k,l$ the numbers of two-step paths from $x$ to $y$ and from $y$ to $x$. Restrict $(i,j,k,l)$ to the following nine possibilities.

| $i=j$ | $k$ | $l$ |
|---|---|---|
| 0 | 1 or 2 | 1 or 2 |
| 1 | 0 or 1 | 0 or 1 |
| 2 | 0 | 0 |

An independent six-set is allowed in these four formulas. Excluding the larger class suffices for the application. Neither an arc count on non-neighbours nor a triangle lower bound is imposed here.

A root has successors 1 through 5 and predecessors 6 through 10, with the displayed matrix from the former to the latter. Both sides are independent and every edge between them must point from a successor to a predecessor. The other direction creates a transitive triangle. Bit 0 is column 6. The 19 remaining vertices can be ordered by the same four blocks of incidence bits as in [the six cases](../six/README.md).

For a graph with these properties set every arc and adjacency variable to its graph value. Set each prefix bit to equality of all earlier bits. Use actual partial counts for the truncated degree thresholds. For each unordered pair and third vertex use the four products of arc bits in the order of the four profile coordinates. Their threshold counters are truncated at three, enough to specify the exact values 0, 1 and 2. At an edge choose no profile. At a non-edge choose its actual profile. This satisfies the guarded disjunctions and implications, so such a graph would yield a model. The nine possibilities are closed under swapping $k$ and $l$.

The [emitter](pares.cpp) and [reader](control.py) implement this map. The explanation from graph to assignment is by hand. The reader reconstructs the clause sequence, with its own code for all counters and products. Agreement cannot rule out a shared mathematical mistake.

## Run from the repository root

```sh
python3 four/replay.py
python3 four/replay.py --verify --fetch
```

The first command regenerates and reads all four formulas. The second additionally downloads and checks [all four proofs](https://github.com/sergiopereez/erdos-112/releases/tag/four-v1) with the same pinned checker as the six cases. The proofs total 10,003,693 bytes. For offline use, replace `--fetch` with `--assets /path/to/assets --checker-source /path/to/drat-trim.c`.
