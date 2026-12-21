# Six rooted instances on 30 vertices

**All six CNFs are UNSAT.** The proof of each formula was checked independently by [drat-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). This result concerns a restricted class of hypothetical counterexamples to the bound $k(6,3)\le 30$.

| Case and raw log | Row masks | SAT wall seconds | Gzip bytes | Check wall seconds | Backward check |
|---|---|---:|---:|---:|---|
| [r1](logs/r1.log) | `3,7,25,28,30` | 87.54 | 30,239,763 | 79.28 | `s VERIFIED` |
| [r2](logs/r2.log) | `3,7,27,28,28` | 15.66 | 16,075,029 | 15.58 | `s VERIFIED` |
| [r3](logs/r3.log) | `3,13,21,26,30` | 469.12 | 82,172,707 | 461.40 | `s VERIFIED` |
| [r4](logs/r4.log) | `3,13,22,27,28` | 3,062.83 | 462,585,124 | 4,911.35 | `s VERIFIED` |
| [r5](logs/r5.log) | `7,7,25,26,28` | 107.58 | 32,562,010 | 84.06 | `s VERIFIED` |
| [r6](logs/r6.log) | `7,11,21,26,28` | 6,477.48 | 810,009,115 | 16,768.26 | `s VERIFIED` |

[Manifest](manifest.json) records the digests of the DIMACS, compressed and uncompressed binary proofs, and logs. Solver exit 20 means UNSAT. The solver was CaDiCaL with binary proof output. Check times include decompression. The raw logs retain carriage returns and warnings about ignoring pseudo-unit deletions in backward mode. We require exit 0 and exactly one status line, `s VERIFIED`. These logs are evidence of the original runs. Use the proof files for independent replay.

## What is excluded

An oriented graph has no loops or opposite pair of arcs. Let $F_6$ mean that no six vertices are independent and no three form a transitive triangle. A vertex of outdegree or indegree six in such a graph would have six independent neighbours of the corresponding sign. In this experiment we additionally require **five of each sign at every vertex**.

Write $T_v$ for the number of cyclic triangles through $v$. Each triangle in the underlying graph is cyclic by the forbidden configuration. For every vertex require $15\le T_v\le17$, and require $\sum_v(T_v-15)\le9$. Every nonadjacent pair must have at most **four** common neighbours. These are explicit restrictions of the six formulas.

Choose a root $x$, let $A=N^+(x)$ and $B=N^-(x)$. Both sets are independent. Between them only arcs from $A$ to $B$ are possible. Number the sets 1 through 5 and 6 through 10. The five row masks of one of the six cases specify this incidence matrix, with bit 0 for vertex 6. Let $V$ be the sum of the squares of the deviations of all ten row and column sums from 3.

For each of the 19 non-neighbours $y$ of $x$ record $(i,j,k,l)$ in the following order.

| Coordinate | Arcs counted |
|---|---|
| $i$ | $y\to A$ |
| $j$ | $B\to y$ |
| $k$ | $A\to y$ |
| $l$ | $y\to B$ |

Every one of $i+k,i+l,j+k,j+l$ is positive. Indeed $i+l>0$ because $x$ must meet the independent five-set $N^+(y)$ to avoid an independent six-set. The other three inequalities follow by interchanging vertices or signs. Require at least four profiles $(2,2,0,0)$ and

$$\sum_{y}(10+2i_yj_y-k_y^2-l_y^2)\ge 230+V.$$

The six formulas exclude a graph **with all these properties at once**. They leave open other roots, other common-neighbour profiles, smaller $T_v$, and nonregular graphs. The conclusion that a restriction holds for a particular mathematical branch needs its own argument.

## Why an example would give a satisfying assignment

1. Put the root at 0. Order its two neighbourhoods as in its matrix. List the remaining vertices in nondecreasing lexicographic order of their 20 incidence bits by the four blocks above. Ties are arbitrary. This relabelling changes none of the numerical restrictions.
2. Use the graph's arc and adjacency bits. Each ordered out-star with adjacent tips would be a transitive triangle, so the negative triples hold. Every set of six supplies at least one adjacency. Use true conjunctions for common neighbours and triangles.
3. In each truncated counter set slot $j$ to the truth of “the count is at least $j$”, indexing from one. The two directions of the merge clauses hold by addition of the two child counts. Use equality of all earlier bits for each prefix variable in the lexicographic comparisons.
4. Select the actual four counts for each profile and use the first $10+2ij-k^2-l^2$ of its 18 score indicators. On the permitted domain this number lies between 0 and 18. The required counts and the score threshold ensure the remaining unit clauses.

This direction suffices to apply UNSAT. The argument above is a hand proof. The independent [reader](leer.cpp) checks the syntax and the intended clause families of the generated DIMACS. Neither it nor a DRAT checker proves the relabelling lemma in Lean.

## Reproduce

From the repository root, use Python 3.11 or newer and a C++17 compiler. The first command works offline. It compiles both programs, regenerates and reads all six CNFs, checks hashes and discards scratch files. The next command downloads only the small second proof and the pinned checker source, verifies both, then runs the checker. A C compiler and network are needed for that step.

```sh
python3 six/replay.py
python3 six/replay.py --verify --fetch 2
python3 six/replay.py --verify --fetch
```

[Download proof assets separately](https://github.com/sergiopereez/erdos-112/releases/tag/six-v1). For offline replay provide the directory holding the named gzip files and the pinned `drat-trim.c`.

```sh
python3 six/replay.py --verify --assets /path/to/assets --checker-source /path/to/drat-trim.c 2
```

The cache path defaults to `six/assets`. Proofs are streamed without extracting a full DRAT file. Memory and runtime can be substantial, especially for r4 and r6. Running the final example with no case number checks all six. To produce a new proof, compile `encode.cpp`, run `./encode 2 r2.cnf` and use `cadical --binary r2.cnf r2.drat.gz` in a fresh directory. Solver versions may give different proofs for identical formulas.
