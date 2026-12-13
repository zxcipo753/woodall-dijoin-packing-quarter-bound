module

public import WoodallQuarter.Main

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace WoodallQuarter.Audit

theorem spec_gate_woodall_quarter_bound :
    SpecGate.woodall_quarter_bound =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V), (∀ e, tail e ≠ head e) →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    (∃ U, cut U) →
    ∀ τ : ℕ, 0 < τ → (∀ U, cut U → τ ≤ (out U).card) →
    ∃ c : A → Fin ((τ + 3) / 4), ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i) := rfl

theorem spec_gate_woodall_tau_ge_9_three_dijoins :
    SpecGate.woodall_tau_ge_9_three_dijoins =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V), (∀ e, tail e ≠ head e) →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    (∃ U, cut U) →
    (∀ U, cut U → 9 ≤ (out U).card) →
    ∃ c : A → Fin 3, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i) := rfl

theorem spec_gate_woodall_tau_ge_2_two_dijoins :
    SpecGate.woodall_tau_ge_2_two_dijoins =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V), (∀ e, tail e ≠ head e) →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    (∃ U, cut U) →
    (∀ U, cut U → 2 ≤ (out U).card) →
    ∃ c : A → Fin 2, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i) := rfl

theorem spec_gate_rooted_tree_marginal_and_coloring :
    SpecGate.rooted_tree_marginal_and_coloring =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V), (∀ e, tail e ≠ head e) →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    (∃ U, cut U) →
    ∀ τ : ℕ, 4 ≤ τ → (∀ U, cut U → τ ≤ (out U).card) →
    let crosses := fun (U : Finset V) e => ¬(tail e ∈ U ↔ head e ∈ U)
    (∀ U : Finset V, (U.Nonempty ∧ U ≠ univ) → 3 ≤ (univ.filter (crosses U)).card) →
    ∀ o : V,
    let tree := fun T : Finset A =>
      (∀ x y : V, ∀ U : Finset V, (∀ e ∈ T, tail e ∈ U ↔ head e ∈ U) → (x ∈ U ↔ y ∈ U)) ∧
      ∀ e ∈ T, ∃ U, crosses U e ∧ ∀ j ∈ T, j ≠ e → ¬crosses U j
    let row := fun (c : Bool) (U : Finset V) => U.Nonempty ∧ o ∉ U ∧
      ∀ e, (if c then head else tail) e ∈ U → (if c then tail else head) e ∈ U
    let edges := fun (c : Bool) (U : Finset V) =>
      univ.filter fun e => (if c then tail else head) e ∈ U ∧ (if c then head else tail) e ∉ U
    (∃ p a b : A → ℝ,
      p ∈ convexHull ℝ {x | ∃ T, tree T ∧ x = fun e => if e ∈ T then 1 else 0} ∧
      (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ a e + b e = 1 - p e) ∧
      (∀ U, row true U → ((τ : ℝ) - 1) / 4 < ∑ e ∈ edges true U, a e) ∧
      (∀ U, row false U → ((τ : ℝ) - 1) / 4 < ∑ e ∈ edges false U, b e)) ∧
    ∃ col : A → Bool, ∀ c U, row c U →
      (τ + 3) / 4 ≤ ((edges c U).filter fun e => col e = c).card) := rfl

theorem spec_gate_edmonds_branching_theorem :
    SpecGate.edmonds_branching_theorem =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V), (∀ e, tail e ≠ head e) →
    ∀ (o : V) (k : ℕ),
    (∀ X : Finset V, X.Nonempty → o ∉ X →
      k ≤ (univ.filter fun e => head e ∈ X ∧ tail e ∉ X).card) ↔
    ∃ T : Fin k → Finset A,
      (∀ i, (T i).card + 1 = Fintype.card V ∧ ∀ X : Finset V, X.Nonempty → o ∉ X →
        ∃ e ∈ T i, head e ∈ X ∧ tail e ∉ X) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j)) := rfl

theorem spec_gate_extremal_five_shores_theorem :
    SpecGate.extremal_five_shores_theorem =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V), (∀ e, tail e ≠ head e) →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    (∃ U, cut U) →
    ∀ τ : ℕ, 4 ≤ τ → 4 ∣ τ → (∀ U, cut U → τ ≤ (out U).card) →
    (∃ U, cut U ∧ (out U).card = τ) →
    ¬(∃ c : A → Fin (τ / 4 + 1), ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i) →
    let vertices := fun π : V → V => univ.image π
    let pt := fun (π : V → V) (x : V) =>
      (⟨π x, mem_image_of_mem π (mem_univ x)⟩ : ↥(vertices π))
    let left := fun (π : V → V) (c : Bool) =>
      if c then (fun e => pt π (tail e)) else (fun e => pt π (head e))
    let right := fun (π : V → V) (c : Bool) =>
      if c then (fun e => pt π (head e)) else (fun e => pt π (tail e))
    let exits := fun (π : V → V) (c : Bool) (U : Finset ↥(vertices π)) =>
      univ.filter fun e => left π c e ∈ U ∧ right π c e ∉ U
    let ideal := fun (π : V → V) (c : Bool) (U : Finset ↥(vertices π)) =>
      ∀ e, right π c e ∈ U → left π c e ∈ U
    let border := fun (π : V → V) (U : Finset ↥(vertices π)) =>
      univ.filter fun e => ¬(pt π (tail e) ∈ U ↔ pt π (head e) ∈ U)
    let dc := fun (π : V → V) (U : Finset ↥(vertices π)) =>
      (U.Nonempty ∧ U ≠ univ) ∧ ideal π true U ∧ (exits π true U).Nonempty
    let minimum := fun π : V → V =>
      (∀ U, dc π U → τ ≤ (exits π true U).card) ∧
        ∃ U, dc π U ∧ (exits π true U).card = τ
    let component := fun r : V =>
      @Finset.filter V (fun x => ∀ U : Finset V,
        (∀ e ∈ (univ : Finset A), tail e ∈ U ↔ head e ∈ U) → (r ∈ U ↔ x ∈ U))
        (fun _ => Classical.propDecidable _) univ
    let initial := fun r x : V => if x ∈ component r then x else r
    let step := fun π σ : V → V => ∃ (e f : A) (P : Finset ↥(vertices π)),
      (exits π true P = {e} ∧ exits π false P = {f}) ∧
      σ = fun x => if π x = π (head e) then π (tail e) else π x
    ∃ (r : V) (σ : V → V), minimum (initial r) ∧
      Relation.ReflTransGen step (initial r) σ ∧
      (∀ Q : Finset ↥(vertices σ), (Q.Nonempty ∧ Q ≠ univ) → 3 ≤ (border σ Q).card) ∧
      minimum σ ∧ ∀ o : ↥(vertices σ),
      ∃ F : Finset (Finset ↥(vertices σ)), 5 ≤ F.card ∧
        (∀ Q ∈ F, (Q.Nonempty ∧ Q ≠ univ) ∧ 2 ≤ Q.card ∧ (border σ Q).card = 3 ∧
          ∃ c, (exits σ c Q).card = 2 ∧ ∃ S ⊆ Q,
            (S.Nonempty ∧ ideal σ c S ∧
              ∀ W : Finset ↥(vertices σ), W.Nonempty → W ⊆ S → ideal σ c W → S = W) ∧ o ∉ S) ∧
        ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P) := rfl

theorem verified_bundle :
    SpecGate.woodall_quarter_bound ∧
    SpecGate.woodall_tau_ge_9_three_dijoins ∧
    SpecGate.woodall_tau_ge_2_two_dijoins ∧
    SpecGate.rooted_tree_marginal_and_coloring ∧
    SpecGate.edmonds_branching_theorem ∧
    SpecGate.extremal_five_shores_theorem :=
  ⟨WoodallQuarter.woodall_quarter_bound,
    WoodallQuarter.woodall_tau_ge_9_three_dijoins,
    WoodallQuarter.woodall_tau_ge_2_two_dijoins,
    WoodallQuarter.rooted_tree_marginal_and_coloring,
    WoodallQuarter.edmonds_branching_theorem,
    WoodallQuarter.extremal_five_shores_theorem⟩

end WoodallQuarter.Audit

#print axioms WoodallQuarter.woodall_quarter_bound
#print axioms WoodallQuarter.woodall_tau_ge_9_three_dijoins
#print axioms WoodallQuarter.woodall_tau_ge_2_two_dijoins
#print axioms WoodallQuarter.rooted_tree_marginal_and_coloring
#print axioms WoodallQuarter.edmonds_branching_theorem
#print axioms WoodallQuarter.extremal_five_shores_theorem
#print axioms WoodallQuarter.Audit.spec_gate_woodall_quarter_bound
#print axioms WoodallQuarter.Audit.spec_gate_woodall_tau_ge_9_three_dijoins
#print axioms WoodallQuarter.Audit.spec_gate_woodall_tau_ge_2_two_dijoins
#print axioms WoodallQuarter.Audit.spec_gate_rooted_tree_marginal_and_coloring
#print axioms WoodallQuarter.Audit.spec_gate_edmonds_branching_theorem
#print axioms WoodallQuarter.Audit.spec_gate_extremal_five_shores_theorem
#print axioms WoodallQuarter.packing_iff
#print axioms WoodallQuarter.packing_le_cut
#print axioms WoodallQuarter.eligible_full_packing
#print axioms WoodallQuarter.fractional_limit
#print axioms WoodallQuarter.source_strong
#print axioms WoodallQuarter.source_iff_paths
#print axioms WoodallQuarter.minimum_exists
#print axioms WoodallQuarter.quarter_dijoins
#print axioms WoodallQuarter.Separation.alternative
#print axioms WoodallQuarter.uncross
#print axioms WoodallQuarter.count_marks
#print axioms WoodallQuarter.charge
#print axioms WoodallQuarter.tree_estimate
#print axioms WoodallQuarter.Dual.real_tree_estimate
#print axioms WoodallQuarter.Dual.duality_uncrossing
#print axioms WoodallQuarter.fractional
#print axioms WoodallQuarter.cycle_approximation
#print axioms WoodallQuarter.boundary_rounding
#print axioms WoodallQuarter.reserve_coloring
#print axioms WoodallQuarter.edmonds
#print axioms WoodallQuarter.rooted_pairing
#print axioms WoodallQuarter.mixed_two_cut
#print axioms WoodallQuarter.reduce_failure
#print axioms WoodallQuarter.two_colors
#print axioms WoodallQuarter.quarter
#print axioms WoodallQuarter.extremal
#print axioms WoodallQuarter.Audit.verified_bundle
