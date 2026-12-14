# A universal quarter bound for packing dijoins

[![Lean 4 + nanoda_bin Verified](https://img.shields.io/badge/Lean%204.35.0%20%2B%20nanoda__bin-4%2F4%20PASS%20(26%2C212%20decls)-brightgreen)](lean/)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 14, 2026

[Release v1.3.0](https://github.com/zxcipo753/woodall-dijoin-packing-quarter-bound/releases/tag/v1.3.0) | [Zenodo concept DOI 10.5281/zenodo.25138948](https://doi.org/10.5281/zenodo.25138948) | [Manuscript source](main.tex) | [Lean 4 formalization](lean/) | [Verifiers](verify_woodall_quarter_bound.py) | [Citation](CITATION.cff)

> **100% Full-Paper Lean 4.35.0 + Mathlib Formalization Verified (`lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, Rust `nanoda_bin` — 4/4 PASS):** Complete end-to-end formalization of **every theorem, lemma, proposition, construction, and example** in the manuscript — **Theorem A** (`woodall_quarter_bound`, $\tau\ge9$ three-dijoin corollary, $\tau\ge2$ two-dijoin bound), **Theorem B** (`rooted_tree_marginal_and_coloring`), **strengthened Theorem C** (`minimum_separated_five_shores` and `extremal_five_shores_theorem`, plus both eight-packing families `eight_packing_separated` and `eight_packing_same_tail`), **Lemmas 1–7** (including Edmonds' branching theorem `edmonds_branching_theorem`), **Proposition 8** (`fractional_prescribed_root`), **Proposition 9** (`fractional_all_roots`), the $K_{d,d}$ rooted-split bound and sharpness (`complete_bipartite_limit`, `complete_bipartite_sharp`), and **all of Appendix A** (plane duality & three linear orders, height-two and source-regularization reductions, tight-dicut gluing & minimal normalized failures, repeat-partition existence & realization criteria, path exchanges, and Eriksson's 42-vertex $(3,6)$ example covering all $262{,}142$ nonempty proper source sets, the fractional separator, and the alternative three-packing) under [`lean/`](lean/) (`53` files, `11,245` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `27/27` native Mathlib `rfl` Spec-Gates, `166/166` audited targets bundled in `WoodallQuarter.Audit.verified_bundle`; `lake --wfail build WoodallQuarter` `0` warnings, `leanchecker --from-export` `45.00s`, `leanchecker-paranoid --from-export` `57.23s`, and independent Rust typechecker `nanoda_bin` checking `26,212` exported declarations in `9.44s` with `0` errors). The compressed proof export `woodall_21pp_export.ndjson.gz` (`23,926,671` bytes, SHA-256 `833d7661d1bf5b0a6de362864cc32de5bccedb0ff5ba4e79ffd39cf5fd79aada`; uncompressed export SHA-256 `062156853a95f24d8910e4226dc00b98edbffbccbd915a2bf842317497332220`) is attached to the [GitHub Release v1.3.0](https://github.com/zxcipo753/woodall-dijoin-packing-quarter-bound/releases/tag/v1.3.0).

A dicut is a nonempty cut whose arcs all point in the same direction across the cut. A dijoin is a set of arcs meeting every dicut. Write $\tau(D)$ for the minimum dicut size and $\nu(D)$ for the maximum number of pairwise arc-disjoint dijoins.

## Results

**Theorem A.** Every finite unweighted digraph with a dicut, allowing parallel arcs, satisfies

$$
\nu(D) \ge \left\lceil \frac{\tau(D)}{4} \right\rceil .
$$

In particular, nine arcs in every dicut suffice for three disjoint dijoins, without planarity or residue assumptions. The classical strong-orientation argument also gives two dijoins when $\tau\ge 2$.

**Theorem B.** Suppose the digraph is weakly connected, has a dicut, has $\tau\ge4$, and its underlying multigraph is 3-edge-connected. Fix any root. Each ideal shore avoiding the root requests red, and each filter shore avoiding the root requests blue. There are spanning-tree marginals $p$ and nonnegative reserves $a,b$ with $a+b=\mathbf{1}-p$ such that each row receives more than $(\tau-1)/4$ in its requested reserve. An integral coloring supplies at least $\lceil\tau/4\rceil$ requested arcs on every row. Pairing rooted out- and in-arborescences gives the packing.

**Theorem C.** If $4\mid\tau$, $\tau\ge4$ and $\nu\le\tau/4$, some weak component of minimum dicut size $\tau$, after elimination of mixed two-edge cuts, has five pairwise disjoint shores $Q$ with $|C(Q)|=3$ for every root $o$. Reversing the digraph if necessary so that two arcs leave $Q$, there is an ideal $\varnothing\ne I\subsetneq Q$ avoiding $o$ with $|C(I)|=\tau$ containing the tail of exactly one of the two exits of $Q$. In particular $|Q|\ge2$, the two exit tails are distinct, and $I$ contains a source strong component avoiding $o$. A failure to pack three at minimum at least eight forces $\tau=8$ and this configuration. The paper contrasts full eight-packing families with separated versus coincident exit tails.

**Propositions 8 and 9.** The coefficient $1/4$ is asymptotically sharp for the fractional spanning-tree certificate with a prescribed root (Proposition 8), and for every fixed $\tau\ge4$ and $\epsilon>0$ a cyclic family of finite acyclic digraphs ($3$-edge-connected, and $4$-edge-connected for even $\tau$) with $\nu=\tau$ achieves $\tau/4 < h_o < \tau/4 + \epsilon$ simultaneously for every choice of root $o$ (Proposition 9). Oriented complete bipartite digraphs $K_{d,d}$ also impose a sharp integral rooted-split limitation $k\le\lfloor d/2\rfloor$ despite packing $d$ dijoins.

**Appendix A (The three-color problem).** Woodall's conjecture $\nu=\tau$ remains open. Appendix A develops the three-color question via plane duality and three linear orders, planarity-preserving height-two and source-regularization reductions, tight-dicut gluing eliminating nontrivial three-edge dicuts in minimal counterexamples, a self-contained proof of abstract repeat-partition existence, one-color Hall realization, free-repeat stars, an exact simultaneous multigraph criterion, path exchanges, and [Eriksson's 42-vertex $(3,6)$ example](https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/) with its fractional separating inequality and an alternative three-packing.

## Lean 4 formalization

The [`lean/`](lean/) directory contains the self-contained Lean 4.35.0 + Mathlib package `WoodallQuarter` (pinned Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, `53` source files, `11,245` lines) together with its audit script (`lean/check_lean.py`) and verification reports (`lean/axioms_report.txt`, `lean/lean_audit_report.json`, `lean/leanchecker_report.txt`, `lean/leanchecker_paranoid_report.txt`, `lean/nanoda_report.txt`). The compressed proof export `woodall_21pp_export.ndjson.gz` is provided as a release asset on [GitHub Release v1.3.0](https://github.com/zxcipo753/woodall-dijoin-packing-quarter-bound/releases/tag/v1.3.0).

All 27 headline theorems and explicit constructions are locked by definitional (`rfl`) native Mathlib specification gates in `WoodallQuarter/SpecGates.lean`, `WoodallQuarter/SpecGate.lean`, and `WoodallQuarter/Audit.lean`, and bundled in `WoodallQuarter.Audit.verified_bundle`:

| Manuscript | Lean 4 `rfl` specification gate (`WoodallQuarter.*`) |
|---|---|
| Theorem A & corollaries | `woodall_quarter_bound`, `woodall_tau_ge_9_three_dijoins`, `woodall_tau_ge_2_two_dijoins` |
| Theorem B | `rooted_tree_marginal_and_coloring` |
| Lemma 5 (Edmonds) | `edmonds_branching_theorem` |
| Theorem C & Section 3.3 | `minimum_separated_five_shores`, `extremal_five_shores_theorem`, `eight_packing_separated`, `eight_packing_same_tail` |
| Propositions 8 & 9 | `fractional_prescribed_root`, `fractional_all_roots` |
| Section 6 ($K_{d,d}$) | `complete_bipartite_limit`, `complete_bipartite_sharp` |
| Appendix A.1 (plane duality) | `plane_duality_three_orders`, `planar_map_duality` |
| Appendix A.2 (normalization & gluing) | `height_two_reduction`, `source_regularization`, `tight_dicut_gluing`, `minimal_normalized_failure` |
| Appendix A.3 (repeat partitions) | `repeat_test_equivalence`, `abstract_repeat_partition`, `one_color_hall`, `free_repeat_stars`, `simultaneous_multigraph`, `path_exchange` |
| Appendix A.4 (Eriksson 42-vertex) | `eriksson_fractional_separator`, `eriksson_all_source_sets` |

To run the static source audit or build the Lean 4 package from source:

```sh
cd lean
python3 check_lean.py --static-only
lake --wfail build WoodallQuarter
```

## Companion Python verifiers

Both Python programs use only the standard library and exact arithmetic, construct all inputs internally, and print `PASS` on success:

```sh
python3 -W error -I -B verify_woodall_quarter_bound.py
python3 -W error -I -B verify_refinements.py
```

- `verify_woodall_quarter_bound.py`: tests 55,050 mass systems on 529 labeled graphs, 4,238 stress systems, 3,324 rounding trials (3,987 cycle moves), 20 layered tree comparisons, 3,432 mixed two-edge contractions on 1,206 four-vertex digraphs, 78 semantic negative controls, and all 262,142 nonempty proper source sets, separating potentials, and alternative three-packing for Eriksson's 42-vertex example.
- `verify_refinements.py`: tests integer threshold marking, minimum-cut and exit-tail separation across 976 trials (128 occurrences, 6 path comparisons), and Proposition 9 dual witnesses (exhaustive cut enumeration on 8 length-3 graphs plus 10 larger four-block graphs).

## Building the manuscript

Build the self-contained manuscript with Tectonic (inline bibliography, no external figures):

```sh
tectonic main.tex
```

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

[MIT License](LICENSE). Copyright (c) 2026 Qian Peng and Peiwei Wu.
