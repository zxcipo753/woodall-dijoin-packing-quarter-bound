# A universal quarter bound for packing dijoins

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 14, 2026

[Release v1.2.0](https://github.com/zxcipo753/woodall-dijoin-packing-quarter-bound/releases/tag/v1.2.0) | [Zenodo concept DOI 10.5281/zenodo.25138948](https://doi.org/10.5281/zenodo.25138948) | [Manuscript source](main.tex) | [Lean 4 formalization](lean/) | [Companion verifier](verify_woodall_quarter_bound.py) | [Citation](CITATION.cff)

> **Lean 4.35.0 + Mathlib Formalization Verified (`lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, Rust `nanoda_bin` — 4/4 PASS):** Complete end-to-end formalization of **Theorem A** (`woodall_quarter_bound`, plus the $\tau\ge9$ three-dijoin corollary and $\tau\ge2$ two-dijoin bound), **Theorem B** (`rooted_tree_marginal_and_coloring`), **Edmonds' branching theorem** (`edmonds_branching_theorem`), **Theorem C** (`extremal_five_shores_theorem`, plus the coexistence full eight-packing family `eligible_full_packing`), and **Proposition 8** (`fractional_limit`) under [`lean/`](lean/) (`27` files, `4,848` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `39/39` audited targets including `6/6` native Mathlib `rfl` Spec-Gates and `WoodallQuarter.Audit.verified_bundle`; `lake --wfail build WoodallQuarter` `0` warnings, `leanchecker --from-export` `35.17s`, `leanchecker-paranoid --from-export` `44.15s`, and independent Rust typechecker `nanoda_bin` checking `24,976` exported declarations in `7.21s` with `0` errors).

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

Theorems A-C and Proposition 8 have analytic proofs that are also formally verified in Lean 4 (see below). The finite Python enumeration certifies the cut and coloring claims for Eriksson's specific 42-vertex graph in Section 7.3, while the remaining Python checks exercise the proof constructions on finite inputs.

## Lean 4 formalization

The [`lean/`](lean/) directory contains the self-contained Lean 4.35.0 + Mathlib package `WoodallQuarter` (`27` source files, `4,848` lines) together with its audit script (`lean/check_lean.py`), verification reports (`lean/axioms_report.txt`, `lean/lean_audit_report.json`, `lean/leanchecker_report.txt`, `lean/leanchecker_paranoid_report.txt`, `lean/nanoda_report.txt`), and compressed proof export (`lean/woodall_quarter_export.ndjson.gz`, SHA-256 `08ea6edd2cc31ff6303df2daea0e8a7dd55467ea9aeb1ceacaa1f2c6aeb75708`).

Six headline theorems are locked by definitional (`rfl`) native Mathlib specification gates in `WoodallQuarter/Audit.lean` and bundled in `WoodallQuarter.Audit.verified_bundle`:

- `WoodallQuarter.woodall_quarter_bound` (Theorem A: $\nu(D)\ge\lceil\tau(D)/4\rceil$)
- `WoodallQuarter.woodall_tau_ge_9_three_dijoins` (Theorem A corollary: $\tau(D)\ge9\Rightarrow\nu(D)\ge3$)
- `WoodallQuarter.woodall_tau_ge_2_two_dijoins` (strong-orientation supplement: $\tau(D)\ge2\Rightarrow\nu(D)\ge2$)
- `WoodallQuarter.rooted_tree_marginal_and_coloring` (Theorem B: spanning-tree marginal, fractional reserves, and integral coloring)
- `WoodallQuarter.edmonds_branching_theorem` (Edmonds' branching theorem, Lemma 5)
- `WoodallQuarter.extremal_five_shores_theorem` (Theorem C: five disjoint three-edge shores at $4\mid\tau$, $\nu\le\tau/4$)

Additional explicitly audited targets in `WoodallQuarter.Audit` include `WoodallQuarter.eligible_full_packing` (coexistence of arbitrarily many eligible shores with a full 8-packing) and `WoodallQuarter.fractional_limit` (Proposition 8, asymptotic sharpness of $1/4$ for the rooted fractional spanning-tree certificate).

To build the Lean 4 package from source:

```sh
cd lean
lake --wfail build WoodallQuarter
```

Build the manuscript with Tectonic.

```sh
tectonic -X compile main.tex
```

The bibliography is included in `main.tex`. No external figures, data files, or bibliography processor are required.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

[MIT License](LICENSE). Copyright (c) 2026 Qian Peng and Peiwei Wu.
