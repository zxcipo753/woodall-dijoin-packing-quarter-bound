# A universal quarter bound for packing dijoins

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 13, 2026

[Manuscript source](main.tex) | [Companion verifier](verify_woodall_quarter_bound.py)

A dicut is a nonempty cut whose arcs all point in the same direction across the cut. A dijoin is a set of arcs meeting every dicut. Write $\tau(D)$ for the minimum dicut size and $\nu(D)$ for the maximum number of pairwise arc-disjoint dijoins.

## Results

**Theorem A.** Every finite unweighted digraph with a dicut, allowing parallel arcs, satisfies

$$
\nu(D) \ge \left\lceil \frac{\tau(D)}{4} \right\rceil .
$$

In particular, nine arcs in every dicut suffice for three disjoint dijoins, without planarity or residue assumptions. The classical strong-orientation argument also gives two dijoins when $\tau\ge 2$.

**Theorem B.** Suppose the digraph is weakly connected, has a dicut, has $\tau\ge4$, and its underlying multigraph is 3-edge-connected. Fix any root. Each ideal shore avoiding the root requests red, and each filter shore avoiding the root requests blue. There are spanning-tree marginals $p$ and nonnegative reserves $a,b$ with $a+b=\mathbf{1}-p$ such that each row receives more than $(\tau-1)/4$ in its requested reserve. An integral coloring supplies at least $\lceil\tau/4\rceil$ requested arcs on every row. Pairing rooted out- and in-arborescences gives the packing.

**Theorem C.** If $4\mid\tau$, $\tau\ge4$ and $\nu\le\tau/4$, some weak component of minimum dicut size $\tau$, after elimination of mixed two-edge cuts, has five pairwise disjoint shores for every root. Each has at least two vertices and three boundary edges. A shore with two exits contains a source strong component avoiding the root, and one with two entrances contains a sink strong component avoiding it. A failure to pack three at minimum at least eight must have minimum exactly eight and satisfy this condition. The paper also constructs full eight-packings with arbitrarily many such shores.

**Proposition 8.** The coefficient $1/4$ is asymptotically sharp for the fractional spanning-tree certificate with a prescribed root, even with a fixed additive loss. The layered examples pack all $\tau$ dijoins.

Woodall's conjecture $\nu=\tau$ remains open. The paper also examines the unresolved three-packing problem at minimum three, including the planar case, and gives an exact test for simultaneously realizing prescribed repeated colors in the normalized bipartite setting.

## Reproduction

From the repository root, run the standalone verifier with Python 3 and the standard library.

```sh
python3 -W error -I -B verify_woodall_quarter_bound.py
```

The program constructs all inputs internally, prints the test counts, and ends with `PASS` on success. It checks the following finite domains.

- 55,050 mass systems on 529 labeled graphs, 4,238 stress systems, and three path constructions with $g=4,5,8$.
- 3,324 rounding trials with 3,987 cycle moves, 20 layered tree comparisons, and end-to-end branching and pairing tests for $p=4,6$ at two stages.
- 3,432 mixed two-edge contractions on 1,206 four-vertex digraphs.
- All 262,142 nonempty proper source masks of [Eriksson's 42-vertex example](https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/), the separating potentials, individual factors, residual tests, and an alternative three-packing.
- 78 semantic negative controls that require rejection of invalid inputs or witnesses.

Theorems A-C and Proposition 8 have analytic proofs. The finite enumeration certifies the cut and coloring claims for the specific graph in Section 7.3. The other tests exercise the proof constructions on finite inputs. The program does not optimize over real mass systems or formally verify the general theorems.

Build the manuscript with Tectonic.

```sh
tectonic -X compile main.tex
```

The bibliography is included in `main.tex`. No external figures, data files, or bibliography processor are required.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## License

[MIT License](LICENSE). Copyright (c) 2026 Qian Peng and Peiwei Wu.
