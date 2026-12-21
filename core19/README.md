# A lower bound on the number of arcs among 19 non-neighbours

Let D be an oriented graph on 30 vertices with no transitive triangle and no independent six-set. If v has total degree ten, the subgraph induced by its 19 non-neighbours, excluding v, has **at least 59 arcs**. This applies regardless of the other 29 degrees. It uses no order-31 census.

Two small graphs explain why it is necessary to use vertices outside the core. On the residues modulo 19 put an arc from i to i+s for each s in {1,7,11}. Call this graph R. Add just the arc from 11 to 8 to get X. Both avoid transitive triangles and independent five-sets. There are exactly 57 arcs in R and 58 in X. At these two densities the reduction below gives only these models up to isomorphism. Neither permits the two sets of five neighbours required outside the core.

| Claim | Evidence | Dependency |
|---|---|---|
| A graph of order 19 with neither a transitive triangle nor an independent five-set has at least 57 arcs | [Lean](lean/Diecinueve.lean) | The smaller order estimates imported from the [formal project](../formal/README.md) |
| The two models themselves meet both prohibitions and have the stated sizes | [Lean positive controls](lean/Examples19.lean) | Closed finite computations by the Lean kernel, without a SAT premise |
| The root choices cover the cases at 57 and 58 | [Lean](lean/Minimos.lean) and [Lean](lean/PisoBajo.lean) | Counting and the previous density lemmas |
| Four 58-arc matrices and the extension representative are copies of X | [Lean permutations](lean/Blocks58.lean), [reader](read58.py) | The reader compares the five input tables to the encoder and the block data |
| The 57-arc model is R, the 58-arc model is X | [Conditional Lean proof](lean/CoreResult.lean) | Seven explicit local implications. The CNF proofs below and the hand translation justify those implications |
| The two models have no extension at v | Two external DRAT checks and the hand argument below | E10 and E5874 |
| The bound of 59 at a degree-ten vertex | [core59](lean/CoreResult.lean) and [log](lean/verified.log) | Seven local and two extension obligations. Lean checks the implication, drat-trim checks each CNF, the graph-to-CNF reasoning remains a hand argument |

The result does not decide the existence of D. The 59-arc case and denser cores are outside this bound. No claim of priority is made.

## Reproduction

Run these commands from the repository root with Python 3.11 or later, a C++17 compiler and a C compiler.

~~~sh
python3 -B core19/replay.py
python3 -B core19/replay.py --verify --fetch
~~~

The first command regenerates the nine DIMACS files and checks their hashes and clauses. The second downloads the [nine compressed binary DRAT files](https://github.com/sergiopereez/erdos-112/releases/tag/core19-v1) and the pinned drat-trim source. Both downloaded and uncompressed hashes are checked. Offline, use `--verify --assets DIR --checker-source PATH`. The two readers [for 57](read57.py) and [for 58](read58.py) are independent implementations of the clause checks, with the same mathematical assumptions as the emitters.

After the [formal build](../formal/README.md#lean-replay), run `sh core19/lean/build.sh` from the repository root. The local proof files use the same Lean and Mathlib versions. The proof of the bound is stated for subsets of Fin 30. A change of vertex names transports the result.

## Nine verified refutations

Times in seconds are the original wall times, excluding later replays. The case name links to the literal output of drat-trim. [SHA-256 checksums](SHA256SUMS) and [full manifest](manifest.json) are included.

| Case | What unsatisfiability implies after the translation | SAT s | Binary DRAT bytes | Gzip bytes | Check s |
|---|---|---:|---:|---:|---:|
| [P5](logs/P5.log) | No degree-five vertex at 57 | 9.32 | 6,019,018 | 2,648,633 | 5.16 |
| [P6](logs/P6.log) | No six-regular case with a 26-arc inner core | 3.22 | 1,616,016 | 710,015 | 3.86 |
| [P7](logs/P7.log) | Every remaining 57-arc graph is a copy of R | 0.57 | 1,712,097 | 711,338 | 0.63 |
| [E10](logs/E10.log) | R cannot extend | 3.92 | 12,194,643 | 4,081,844 | 3.65 |
| [P5842](logs/P5842.log) | No minimum degree four at 58 | 1.31 | 1,238,163 | 481,196 | 0.81 |
| [P5853](logs/P5853.log) | No minimum degree five at 58 | 223.83 | 46,818,762 | 20,468,095 | 191.44 |
| [P5884](logs/P5884.log) | No maximum degree eight when the minimum is six | 4.09 | 2,784,814 | 1,116,329 | 4.12 |
| [P5874](logs/P5874.log) | Four labelled possibilities suffice at 58 | 126.47 | 28,483,360 | 12,945,401 | 116.49 |
| [E5874](logs/E5874.log) | The representative of X cannot extend | 11.86 | 36,676,243 | 11,101,861 | 15.94 |

## Why a counterexample gives a model

Write F(r) for oriented graphs without a transitive triangle or an independent r-set. Let C be the non-neighbours of v, excluding v. The two sides of the neighbourhood of v are independent. Both have size five, and C is in F(5), since any five independent vertices in C could be joined by v. All semidegrees in C are at most four. The [counting proof](lean/Diecinueve.lean) gives at least 57 arcs.

The emitters use two ordered arc variables for each pair and an adjacency bit equal to their disjunction. The arc bits cannot both hold. The transitive triangle clauses forbid two adjacent out-neighbours of the same vertex. A clause containing the adjacency bits of a set forbids its independence. Assign each conjunction its Boolean value. In a counter of capacity k, bit j, numbered from one, records that at least j inputs hold. The merge clauses express that lower bounds on the two counts add, and that upper bounds below the cap add. These assignments also work when a count exceeds the cap. A comparison uses prefix indicators that may be set to exact equality of the earlier bits.

### Local counts

For u in C let d(u) be its degree in C, let Y be its non-neighbours in C other than u, let t count triangles through u in C, and let S be one of its two neighbourhoods of size b. Set k=d(u), e=e(C), and let m be the lower bound on the degree. Put g(w)=d(w)−m. Between the two sides at u every edge points from a successor to a predecessor. Counting incidences gives

~~~text
e(Y) = e − km − sum of g(w) over neighbours of u + t
t + edges between S and Y = b(m−1) + sum of g(w) over S.
~~~

The lower bounds on e(Y) for k equal to 4, 5 and 6 are 42, 33 and 26 respectively. Y belongs to F(4) and has 18−k vertices. The contact lower bounds for b equal to 2, 3 and 4 are 10−k, 15−k and 28−2k. For b=2 the part of Y avoiding S is in F(3) and has at most eight vertices. For b=3 that part is a tournament of size at most three. For b=4 every vertex of Y touches S. At most two vertices of Y can touch only a specified member of S, since they must be pairwise adjacent and together with that member form a tournament. This yields the last bound. For nonadjacent u,w in C with q common neighbours, the 17−d(u)−d(w)+q common non-neighbours form an F(3), giving q≤d(u)+d(w)−9.

### The seven local formulas

A root is numbered first, followed by its successors, its predecessors and Y. If the semidegrees are unequal, reverse all arcs when needed to put the larger side first. Inside the three blocks choose a numbering minimizing the word of pairs in increasing index order. Each pair contributes adjacency followed by the forward arc bit. The root incidences are fixed. Every transposition tested in the formulas respects the three blocks, so no tested word can be smaller. Both R and X are isomorphic to their reversals by negation modulo 19. [Lean checks this change of orientation](lean/Cyclic19.lean).

* At 57 arcs all degrees are between five and eight. For degree five, [cinco](lean/Minimos.lean) gives sides of sizes 3 and 2, between 33 and 34 arcs in Y, and 10 or 11 contacts between Y and the larger side. At every such vertex the first identity gives t at least one plus the sum of neighbouring excesses over five. P5 permits all these assignments. If the minimum is six, the degree sum makes every degree six. By [seis](lean/Minimos.lean) both sides have size three and e(Y) is 26 or 27, so t is five or six. P6 takes a root with e(Y)=26 if one exists. Otherwise P7 uses an arbitrary root. Each of its 36 blocking clauses forbids only a labelled copy of R, checked explicitly by the reader. A graph not isomorphic to R would survive every block.
* At 58 arcs [cuatroCasos](lean/PisoBajo.lean) gives the four alternatives. For a minimum of four the two sides are 2 and 2, Y has 14 vertices, 42 arcs and both semidegrees three throughout. For a minimum of five the sides are 3 and 2, Y has 13 vertices and 33 to 35 arcs, and the contacts of the size-three side with Y are between 10 and 12. These cases are P5842 and P5853. The lower bound three on degrees inside Y follows already from the bound eight in F(3). With minimum at least six the degree sum is 116. Either a vertex has degree eight and all others have degree six (P5884), or the maximum is seven (P5874). The respective root semidegrees are 4 and 4 or 4 and 3. In all four cases the indicators of excess degree sum to 116−19m. Thresholds on triangle and side counts use the two identities above, with t at most 16. The four final clauses of P5874 block only matrices [labelled explicitly](bloqueos.txt). The reader checks the [permutations](testigos.txt) and compares all five masks in the Lean proof with the four blocks and the [representative](reps.txt).

The local emitters are [density57.cpp](density57.cpp) and [density58.cpp](density58.cpp). The conclusions require only that each forbidden block has the claimed form. They do not require a separate enumeration to have found every possible labelling.

### The two extension formulas

In [E10](extend57.cpp) and [E5874](extend58.cpp), omit v and take C in the order of the specified representative. The next five positions form A, the successors of v, and the final five form B, its predecessors. The only possible arcs between the two independent sides go from A to B. The semidegree bounds subtract the known arc at v for each of these ten vertices. A six-set containing five or more members of C already has an edge. E10 also omits six-sets with a known edge in R, and can leave out known absent internal pairs in the remaining clauses. E5874 requires the selected matrix via a unit selector.

Sort the rows on each side by their contacts with C, reading adjacency and then the arc from the row to each point of C. For E10 first minimize the first A row over the choice of its vertex and the common relabellings of C by x ↦ ax+d with a in {1,7,11}. These are automorphisms of R. One may then sort both sides without worsening the first row. This supplies all comparisons simultaneously. E5874 uses only the two row sorts. The omitted vertex and its contacts are fixed, so an extension in the stated class would satisfy the appropriate formula.

## Credits and scope

The [main credits](../README.md#provenance-and-review) apply here, including MOAI-cloud for the Lean starting point and earlier bounds, Ihringer, Rajendraprasad and Weinert for contact estimates, and Orden and Schubr for related work on the order-30 problem. Exploratory searches also used [PySAT](https://pysathq.github.io/). The certificates use CaDiCaL and drat-trim. OpenAI Codex (GPT-6) developed and checked the arguments and code under the direction of [@sergiopereez](https://github.com/sergiopereez). There is no claim of independent human review.
