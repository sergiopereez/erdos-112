# Erdős 112 · Oriented Ramsey numbers

**A restriction on regular 30-vertex graphs.** Suppose an oriented graph has no transitive triangle and no independent six-set. If every vertex has degree 10 and the 19 non-neighbours of every vertex induce at least 65 arcs, then some nonadjacent pair has at least **five common neighbours**.

[Read the argument and its assumptions](formal/README.md) · [Lean statement](formal/Result112.lean) · [Four proofs](https://github.com/sergiopereez/erdos-112/releases/tag/four-v1) · [Six proofs](https://github.com/sergiopereez/erdos-112/releases/tag/six-v1)

**An independent restriction on degree-ten vertices.** Even if the other degrees vary, the 19 non-neighbours of any degree-ten vertex must induce at least **59 arcs**. [The proof and its nine finite checks](core19/README.md) include [two order-19 examples in Lean](core19/lean/Examples19.lean) which explain why the extension step matters.

The value of $k(6,3)$ is unresolved here. The interval used in this project remains $30\le k(6,3)\le31$, based on the computational work of [Orden](https://doi.org/10.5281/zenodo.25437083) and [MOAI-cloud](https://github.com/MOAI-cloud/Digraph-Ramsey-number/tree/f3212344cc30304bc7cc301f564c76f2d930f41d). The published upper-bound arguments rely on stated finite computations.

[Erdős and Rado's question](https://www.erdosproblems.com/112) asks for $k(n,m)$, the least order forcing an independent $n$-set or a transitive $m$-vertex tournament. Here we study $n=6$ and $m=3$. We can use oriented graphs because deleting one direction of each digon preserves the independent sets and cannot create a transitive tournament.

A 30-vertex example without either structure would give the lower bound 31. Excluding **every** such graph would give the upper bound 30. The ten certificates for the first result cover two families of rooted instances. The nine certificates for the second result belong to a separate case split. No global improvement or priority claim is made.

## What to check first

| Material | Evidence | Scope |
|---|---|---|
| [Sparse cores](core19/README.md) | Lean reductions and positive controls, nine external DRAT checks and hand translations | Order 30 and one degree-ten vertex, without regularity |
| [Regular case reduction](formal/README.md) | Lean with explicit hypotheses, ten external DRAT checks and two hand translations | Order 30, no transitive triangle, no independent six-set, total degree 10 throughout, every non-neighbourhood induces at least 65 arcs |
| [Four equality matrices](four/README.md) | Four DRAT refutations and a clause reader | The nine-profile alternative. These formulas even allow independent six-sets |
| [Six root matrices](six/README.md) | Six external DRAT checks with raw logs, proof digests and a replay tool | Five in- and five out-neighbours at every vertex, at most four common neighbours per non-edge, specified triangle, profile and score conditions |
| [Six-case graph to CNF](six/README.md#why-an-example-would-give-a-satisfying-assignment) | Hand proof, [C++ generator](six/encode.cpp), separate [DIMACS reader](six/leer.cpp) | A graph meeting all the stated restrictions supplies a model. Checking a DRAT file only proves the CNF unsatisfiable |

```sh
git clone https://github.com/sergiopereez/erdos-112.git
cd erdos-112
python3 six/replay.py
python3 six/replay.py --verify --fetch 2
python3 four/replay.py --verify --fetch
```

The first Python command rebuilds and checks the six formulas offline. The second downloads the proof for r2 and the pinned checker source, checks SHA-256, compiles the checker and replays the proof. The third replays all four equality proofs. Run `python3 six/replay.py --verify --fetch` to check all six in the larger group. See [Lean replay](formal/README.md#lean-replay) for the formal part.

## En español

La [demostración](formal/README.md) estudia un posible contraejemplo en 30 vértices sin triángulos transitivos y sin seis independientes. Si todos los grados son diez y los 19 no vecinos de cada vértice inducen al menos 65 arcos, algún par no adyacente debe tener cinco o más vecinos comunes. Quedan por estudiar los casos que sí admiten esos pares, los núcleos más pequeños y los grafos irregulares. El resultado combina una reducción en Lean, [cuatro fórmulas de igualdad](four/README.md), seis fórmulas adicionales y la traducción matemática al SAT. [La tabla de las seis ramas](six/README.md) enlaza las salidas literales del verificador. Los certificados y el razonamiento que lleva del grafo a las fórmulas se revisan por separado.

Hay una [segunda restricción](core19/README.md) que no exige regularidad. En cada vértice de grado diez, los 19 no vecinos inducen al menos 59 arcos. Se comprueban por separado los modelos de 57 y 58 arcos y la imposibilidad de añadirles ambos lados de cinco vecinos. El paso de los grafos a las cláusulas se justifica a mano.

## Provenance and review

This project was developed with **OpenAI Codex (GPT-6)** under the direction of [@sergiopereez](https://github.com/sergiopereez). The AI developed arguments and code and ran checks. The user set the goals, questioned coverage and requested explicit validation. There is no claim of independent human peer review. Please include a file, case number, failing command or specific logical implication when [reporting an issue](https://github.com/sergiopereez/erdos-112/issues).

* [Ihringer, Rajendraprasad and Weinert](https://arxiv.org/abs/1707.09556) for earlier bounds and neighbourhood arguments.
* [Tyler Satchel Orden](https://doi.org/10.5281/zenodo.25437083) for constructions, reductions and recomputation, including the distinction between hypotheses on 31 and 30 vertices.
* [MOAI-cloud](https://github.com/MOAI-cloud/Digraph-Ramsey-number/tree/f3212344cc30304bc7cc301f564c76f2d930f41d) for the computational upper bound, catalogues and Lean starting point.
* [Scott Schubr](https://research.luminaryoddities.org/LO-2026-0429/v/1) for restrictions on degrees at order 30.
* [CaDiCaL](https://github.com/arminbiere/cadical) for SAT solving and [drat-trim](https://github.com/marijnheule/drat-trim) by Marijn Heule and Nathan Wetzler for checking the refutations.
* [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4) for formal verification.
