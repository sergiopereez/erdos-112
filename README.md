# Erdős 112 · Oriented Ramsey numbers

**Six restricted cases on 30 vertices have independently checked UNSAT proofs.** The value of $k(6,3)$ is unresolved here. The interval used in this project remains $30\le k(6,3)\le31$, based on the computational work of [Orden](https://doi.org/10.5281/zenodo.25437083) and [MOAI-cloud](https://github.com/MOAI-cloud/Digraph-Ramsey-number/tree/f3212344cc30304bc7cc301f564c76f2d930f41d). The published upper-bound arguments rely on stated finite computations.

[Erdős and Rado's question](https://www.erdosproblems.com/112) asks for $k(n,m)$, the least order forcing an independent $n$-set or a transitive $m$-vertex tournament. Here we study $n=6$ and $m=3$. We can use oriented graphs because deleting one direction of each digon preserves the independent sets and cannot create a transitive tournament.

A 30-vertex example without either structure would give the lower bound 31. Excluding **every** such graph would give the upper bound 30. The certificates below cover specific rooted instances. No global improvement or priority claim is made.

## What to check first

| Material | Evidence | Scope |
|---|---|---|
| [Six root matrices](six/README.md) | Six external DRAT checks with raw logs, proof digests and a replay tool | Five in- and five out-neighbours at every vertex, at most four common neighbours per non-edge, specified triangle, profile and score conditions |
| [Graph to CNF](six/README.md#why-an-example-would-give-a-satisfying-assignment) | Hand proof, [C++ generator](six/encode.cpp), separate [DIMACS reader](six/leer.cpp) | A graph meeting all the stated restrictions supplies a model. Checking a DRAT file only proves the CNF unsatisfiable |

```sh
git clone https://github.com/sergiopereez/erdos-112.git
cd erdos-112
python3 six/replay.py
python3 six/replay.py --verify --fetch 2
```

The first Python command rebuilds and checks the six formulas offline. The second downloads the proof for r2 and the pinned checker source, checks SHA-256, compiles the checker and replays the proof. Large proofs are released [separately](https://github.com/sergiopereez/erdos-112/releases/tag/six-v1).

## En español

Las seis ramas son casos de una reducción con hipótesis adicionales. Quedan fuera, entre otros, posibles grafos no regulares y pares no adyacentes con más de cuatro vecinos comunes. [La tabla de las seis ramas](six/README.md) enlaza las salidas literales del verificador. Los certificados y el razonamiento que lleva del grafo a las fórmulas se revisan por separado.

## Provenance and review

This project was developed with **OpenAI Codex (GPT-6)** under the direction of [@sergiopereez](https://github.com/sergiopereez). The AI developed arguments and code and ran checks. The user set the goals, questioned coverage and requested explicit validation. There is no claim of independent human peer review. Please include a file, case number, failing command or specific logical implication when [reporting an issue](https://github.com/sergiopereez/erdos-112/issues).

* [Ihringer, Rajendraprasad and Weinert](https://arxiv.org/abs/1707.09556) for earlier bounds and neighbourhood arguments.
* [Tyler Satchel Orden](https://doi.org/10.5281/zenodo.25437083) for constructions, reductions and recomputation, including the distinction between hypotheses on 31 and 30 vertices.
* [MOAI-cloud](https://github.com/MOAI-cloud/Digraph-Ramsey-number/tree/f3212344cc30304bc7cc301f564c76f2d930f41d) for the computational upper bound, catalogues and Lean starting point.
* [Scott Schubr](https://research.luminaryoddities.org/LO-2026-0429/v/1) for restrictions on degrees at order 30.
* [CaDiCaL](https://github.com/arminbiere/cadical) for SAT solving and [drat-trim](https://github.com/marijnheule/drat-trim) by Marijn Heule and Nathan Wetzler for checking the refutations.
