# From 30 vertices to ten finite exclusions

## Result and trust boundary

Let $D$ be an oriented graph on 30 vertices with no transitive triangle and no independent six-set. Suppose every vertex has total degree 10, and the 19 non-neighbours of every vertex induce at least 65 arcs. **Then some nonadjacent pair has at least five common neighbours.**

The mathematical argument combines [Lean](Result112.lean), ten externally checked SAT refutations and a hand translation. These are three distinct checks. The following table identifies what was actually proved in Lean.

| Step | Evidence | Dependency |
|---|---|---|
| A graph under the hypotheses with at most four common neighbours per non-edge gives one of two families of rooted instances | Lean, [`diezSAT`](DiezSAT.lean) | The single choice of root, companion and orientation in [`eleccionGlobal`](ReglaSAT.lean) and the equality analysis |
| Relate common neighbours to second non-neighbourhoods | Lean, [`commonCount112`](Result112.lean) | Regular degree 10, order 30 |
| Deduce the displayed result | Lean conditional, [`commonFive112`](Result112.lean) | Exactly the two explicit external premises `NoFour112` and `NoSix112` |
| Each remaining graph predicate would give a satisfying assignment | Hand proof | [Four cases](../four/README.md) and [six cases](../six/README.md). C++ and Python readers check the emitted clause families separately |
| No such satisfying assignment exists | External certificates | DRAT files, exact DIMACS hashes and checker logs for the two groups |

The Lean theorem does not import the CNFs or run a DRAT verifier. Its two arguments are hypotheses to be discharged by the last two rows. This route does not need the census on 20 vertices, the transfer from order 31, or the alternative integer-programming premise `PasoEntero`.

## How the reduction works

Let $X_v$ be the non-neighbours of $v$ excluding $v$, and $e_v$ the arcs induced by $X_v$. Each in- and out-neighbourhood is independent, so each has size at most five and regularity forces equality. There are 150 arcs. If $T_v$ counts cyclic triangles through $v$, there are $T_v$ arcs inside the ten neighbours of $v$. Summing their degrees leaves $90-2T_v$ arcs from these ten to $X_v$, in either direction. Thus $e_v=50+T_v$.

For a non-edge $vw$, let $q$ count common neighbours without regard to direction. The degree of $w$ in $X_v$ is $10-q$, so $w$ has $8+q$ non-neighbours distinct from itself in $X_v$. This proves that the negation of the claimed conclusion gives the Lean hypothesis `Cortas` (that count is at most 12). See [`commonCount112`](Result112.lean) and [`shared`](Nucleo31.lean).

To track the choice of root, use the four profile coordinates from [the equality cases](../four/README.md). Define $R_v$ as the sum of $2ij-k^2-l^2$ over **all** $y$, including $v$ itself. If $M$ is the adjacency matrix, the totals of $ij$ and $k^2$ agree by cyclicity of trace applied to $MM^\top M^\top M$ and $M^2(M^\top)^2$. Hence the row totals $R_v$ sum to zero. Write $V_v$ for the sum of squared deviations from three of the ten row and column sums of the root matrix. Write $p_v$ for the number of non-neighbours with $i=j=2$.

* The regular counting estimates force a nonnegative row to have $e_v=65$. Under `Cortas` the local inequality $R_v+12e_v\le772+2p_v$ gives $p_v\ge4$. Each of these partners has $k=l=0$. Each has internal semidegrees $(3,3)$ in $X_v$ and minimum internal degree six.
* If the nonnegative rows all fail $V_v\le2$, the estimates and parity force $R_v=0$, $e_v=65$ and $V_v=4$ on them. Since the total is zero, every vertex has this equality. [`satisfaceCuatro`](DiezSAT.lean) gives one of [four matrices](FichasCuatro.lean) and the nine possible profiles on every non-edge.
* Otherwise take a nonnegative row with $V_v\le2$. The [joint rule](Regla.lean) chooses the companion inside the chosen core. A single global reversal is available because the companion is balanced. It makes the column sums all three. The classification gives one of [six matrices](Fichas.lean). [`CondicionesSAT`](ReglaSAT.lean) includes the global restrictions and the precise profile score. The four nonzero-dispersion matrices require 232, the last two require 230.
* In both branches the two neighbourhoods are numbered before sorting the remaining vertices by their 20 incidence bits. This is possible even in a tie. No second reversal or extra symmetry on the inside of a core is used.

The formal statements and proofs take precedence over this outline. In particular `NoFour112` is worded for the weaker predicate with no prohibition on independent six-sets. The [four formulas](../four/README.md) were constructed accordingly.

## Lean replay

Use Elan, Lean and Mathlib v4.36.0, Python 3.11+ and curl. From this directory run

```sh
python3 prepare.py
lake exe cache get
lake build
lake env leanchecker -v Result112
lake env lean Result112.lean
```

The first step fetches five source modules from [MOAI-cloud at a fixed commit](https://github.com/MOAI-cloud/Digraph-Ramsey-number/tree/f3212344cc30304bc7cc301f564c76f2d930f41d/lean/K63). It checks [upstream hashes](upstream.sha256) before adapting them, then checks [the adapted hashes](BASE.sha256). To avoid that network request run `python3 prepare.py --upstream /path/to/Digraph-Ramsey-number/lean`. The adaptation uses narrower imports, retains the definitions through `Forces`, removes the unused order-31 computational assumptions from the imported definitions, and adjusts two imports and one comment. The other sources are supplied here. No compiled Lean dependencies are distributed.

The [recorded output](Result112.log) was obtained with the previously compiled dependencies, checked against these exact sources. The final command prints the type of the result and the axioms of four key declarations. The kernel computation in ComprobarCuatro can take an hour or more. For `commonFive112` the expected axioms are `propext`, `Classical.choice` and `Quot.sound`. This list does not include arguments of the theorem. To check the computational premises use the separate commands in [four](../four/README.md) and [six](../six/README.md).
