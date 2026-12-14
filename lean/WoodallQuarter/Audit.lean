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

theorem spec_gate_minimum_separated_five_shores :
    SpecGate.minimum_separated_five_shores =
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
          ∃ c, (exits σ c Q).card = 2 ∧ ∃ W : Finset ↥(vertices σ), W ⊂ Q ∧
            (W.Nonempty ∧ o ∉ W ∧ ideal σ c W) ∧ (exits σ c W).card = τ ∧
            ((exits σ c Q).filter fun e => left σ c e ∈ W).card = 1) ∧
        ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P) := rfl

theorem spec_gate_eight_packing_separated :
    SpecGate.eight_packing_separated =
    (∀ g : ℕ, 2 ≤ g →
    let V := Bool ⊕ (Fin g × Bool × Bool)
    let A := (Fin 7 × Option (Fin g × Option Bool)) ⊕ (Fin g × Option Bool)
    let a := fun i : Fin g => (Sum.inr (i,false,false) : V)
    let b := fun i : Fin g => (Sum.inr (i,false,true) : V)
    let c := fun i : Fin g => (Sum.inr (i,true,false) : V)
    let d := fun i : Fin g => (Sum.inr (i,true,true) : V)
    let pair : A → V × V := fun e => match e with
      | .inl (_,none) => (.inl false,.inl true)
      | .inl (_,some (i,none)) => (a i,b i)
      | .inl (_,some (i,some false)) => (b i,c i)
      | .inl (_,some (i,some true)) => (c i,d i)
      | .inr (i,none) => (a i,.inl true)
      | .inr (i,some false) => (b i,.inl true)
      | .inr (i,some true) => (.inl false,d i)
    ∃ tail head : A → V, (∀ e, (tail e,head e) = pair e) ∧
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let cross := fun (U : Finset V) e => ¬(tail e ∈ U ↔ head e ∈ U)
    let conn := fun k : ℕ => ∀ U : Finset V, (U.Nonempty ∧ U ≠ univ) →
      k ≤ (univ.filter (cross U)).card
    let minimum := fun t : ℕ => (∀ U, cut U → t ≤ (out U).card) ∧
      ∃ U, cut U ∧ (out U).card = t
    let L := fun c : Bool => if c then tail else head
    let R := fun c : Bool => if c then head else tail
    let exits := fun (c : Bool) (U : Finset V) => univ.filter fun e => L c e ∈ U ∧ R c e ∉ U
    let ideal := fun (c : Bool) (U : Finset V) => ∀ e, R c e ∈ U → L c e ∈ U
    let weak := fun o : V => ∃ F : Finset (Finset V), 5 ≤ F.card ∧
      (∀ Q ∈ F, (Q.Nonempty ∧ Q ≠ univ) ∧ 2 ≤ Q.card ∧ (univ.filter (cross Q)).card = 3 ∧
        ∃ c, (exits c Q).card = 2 ∧ ∃ S ⊆ Q,
          (S.Nonempty ∧ ideal c S ∧ ∀ W : Finset V, W.Nonempty → W ⊆ S → ideal c W → S = W) ∧ o ∉ S) ∧
      ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P
    let strong := fun (o : V) (Q : Finset V) =>
      (Q.Nonempty ∧ Q ≠ univ) ∧ 2 ≤ Q.card ∧ (univ.filter (cross Q)).card = 3 ∧
        ∃ c, (exits c Q).card = 2 ∧ ∃ W : Finset V, W ⊂ Q ∧
          (W.Nonempty ∧ o ∉ W ∧ ideal c W) ∧ (exits c W).card = 8 ∧
          ((exits c Q).filter fun e => L c e ∈ W).card = 1
    (∀ e, tail e ≠ head e) ∧ conn 3 ∧ minimum 8 ∧ pack 8 ∧ (∀ k, pack k → k ≤ 8) ∧
    (6 ≤ g → ∀ o, weak o) ∧ (∀ o : V, ∃ F : Finset (Finset V), g ≤ F.card + 1 ∧
      (∀ Q ∈ F, strong o Q) ∧ ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P)) := rfl

theorem spec_gate_eight_packing_same_tail :
    SpecGate.eight_packing_same_tail =
    (∀ g : ℕ, 2 ≤ g →
    let V := Bool ⊕ (Fin g × Bool × Bool)
    let A := (Fin 7 × Option (Fin g × Option Bool)) ⊕ (Fin g × Option Bool)
    let a := fun i : Fin g => (Sum.inr (i,false,false) : V)
    let b := fun i : Fin g => (Sum.inr (i,false,true) : V)
    let c := fun i : Fin g => (Sum.inr (i,true,false) : V)
    let d := fun i : Fin g => (Sum.inr (i,true,true) : V)
    let pair : A → V × V := fun e => match e with
      | .inl (_,none) => (.inl false,.inl true)
      | .inl (_,some (i,none)) => (a i,b i)
      | .inl (_,some (i,some false)) => (b i,c i)
      | .inl (_,some (i,some true)) => (c i,d i)
      | .inr (i,none) => (a i,.inl true)
      | .inr (i,some false) => (a i,.inl true)
      | .inr (i,some true) => (.inl false,d i)
    ∃ tail head : A → V, (∀ e, (tail e,head e) = pair e) ∧
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let cross := fun (U : Finset V) e => ¬(tail e ∈ U ↔ head e ∈ U)
    let conn := fun k : ℕ => ∀ U : Finset V, (U.Nonempty ∧ U ≠ univ) →
      k ≤ (univ.filter (cross U)).card
    let minimum := fun t : ℕ => (∀ U, cut U → t ≤ (out U).card) ∧
      ∃ U, cut U ∧ (out U).card = t
    let L := fun c : Bool => if c then tail else head
    let R := fun c : Bool => if c then head else tail
    let exits := fun (c : Bool) (U : Finset V) => univ.filter fun e => L c e ∈ U ∧ R c e ∉ U
    let ideal := fun (c : Bool) (U : Finset V) => ∀ e, R c e ∈ U → L c e ∈ U
    let weak := fun o : V => ∃ F : Finset (Finset V), 5 ≤ F.card ∧
      (∀ Q ∈ F, (Q.Nonempty ∧ Q ≠ univ) ∧ 2 ≤ Q.card ∧ (univ.filter (cross Q)).card = 3 ∧
        ∃ c, (exits c Q).card = 2 ∧ ∃ S ⊆ Q,
          (S.Nonempty ∧ ideal c S ∧ ∀ W : Finset V, W.Nonempty → W ⊆ S → ideal c W → S = W) ∧ o ∉ S) ∧
      ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P
    let strong := fun (o : V) (Q : Finset V) =>
      (Q.Nonempty ∧ Q ≠ univ) ∧ 2 ≤ Q.card ∧ (univ.filter (cross Q)).card = 3 ∧
        ∃ c, (exits c Q).card = 2 ∧ ∃ W : Finset V, W ⊂ Q ∧
          (W.Nonempty ∧ o ∉ W ∧ ideal c W) ∧ (exits c W).card = 8 ∧
          ((exits c Q).filter fun e => L c e ∈ W).card = 1
    (∀ e, tail e ≠ head e) ∧ conn 3 ∧ minimum 8 ∧ pack 8 ∧ (∀ k, pack k → k ≤ 8) ∧
    (6 ≤ g → ∀ o, weak o) ∧ (∀ o Q, ¬strong o Q) ∧
    ∀ Q, (univ.filter (cross Q)).card = 3 → ∀ z, (exits z Q).card = 2 →
      ∀ e ∈ exits z Q, ∀ f ∈ exits z Q, L z e = L z f) := rfl

theorem spec_gate_fractional_prescribed_root :
    SpecGate.fractional_prescribed_root =
    (∀ α K : ℝ, 1/4 < α →
    ∃ p : ℕ, 4 ≤ 2*p+1 ∧
    let V := Option (Bool ⊕ (Fin p × Fin p))
    let A := ((Fin p × Bool) × Fin (p+1)) ⊕ Option Bool
    ∃ tail head : A → V,
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let cross := fun (U : Finset V) e => ¬(tail e ∈ U ↔ head e ∈ U)
    let conn := fun k : ℕ => ∀ U : Finset V, (U.Nonempty ∧ U ≠ univ) →
      k ≤ (univ.filter (cross U)).card
    let minimum := fun t : ℕ => (∀ U, cut U → t ≤ (out U).card) ∧
      ∃ U, cut U ∧ (out U).card = t
    let L := fun c : Bool => if c then tail else head
    let R := fun c : Bool => if c then head else tail
    let exits := fun (c : Bool) (U : Finset V) => univ.filter fun e => L c e ∈ U ∧ R c e ∉ U
    let ideal := fun (c : Bool) (U : Finset V) => ∀ e, R c e ∈ U → L c e ∈ U
    let tree := fun T : Finset A =>
      (∀ x y : V, ∀ U : Finset V, (∀ e ∈ T, tail e ∈ U ↔ head e ∈ U) → (x ∈ U ↔ y ∈ U)) ∧
      ∀ e ∈ T, ∃ U, cross U e ∧ ∀ j ∈ T, j ≠ e → ¬cross U j
    let domain := Set.Icc (0 : Bool → A → ℝ) 1 ∩
      (fun (y : Bool → A → ℝ) e => 1 - (y true e + y false e)) ⁻¹'
        convexHull ℝ {p : A → ℝ | ∃ T, tree T ∧ p = fun e => if e ∈ T then 1 else 0}
    let rows := fun o : V => {j : Bool × Finset V // j.2.Nonempty ∧ o ∉ j.2 ∧ ideal j.1 j.2}
    let value := fun (o : V) (y : Bool → A → ℝ) (j : rows o) =>
      ∑ e ∈ exits j.val.1 j.val.2, y j.val.1 e
    (∀ e, tail e ≠ head e) ∧ conn 3 ∧ minimum (2*p+1) ∧ pack (2*p+1) ∧
    (∀ k, pack k → k ≤ 2*p+1) ∧
    let o : V := none
    ∃ h : ℝ, h < α * ((2*p+1 : ℕ) : ℝ) - K ∧
      (∃ y ∈ domain, ∀ j : rows o, h ≤ value o y j) ∧
      ∀ y ∈ domain, ∃ j : rows o, value o y j ≤ h) := rfl

theorem spec_gate_fractional_all_roots :
    SpecGate.fractional_all_roots =
    (∀ τ : ℕ, 4 ≤ τ → ∀ ε : ℝ, 0 < ε →
    ∃ n q r : ℕ, 0 < n ∧ 0 < r ∧ (q = r ∨ q = r+1) ∧ τ = q+r+2 ∧
    let V := Fin (n+1) × (Bool ⊕ (Fin q × Fin (2*n)))
    let A := ((Fin (n+1) × (Fin q ⊕ Fin r) × Fin (2*n+1)) ⊕
      (Fin (n+1) × Fin (q-r) × Fin n)) ⊕ (Fin (n+1) × Bool)
    ∃ hq : 0 < q,
    letI : NeZero q := ⟨hq.ne'⟩
    let step := fun i : Fin (n+1) =>
      if h : i.val < n then (⟨i.val+1,Nat.succ_lt_succ h⟩ : Fin (n+1)) else 0
    let position := fun (u : Fin q ⊕ Fin r) (k : ℕ) =>
      Sum.elim (fun x : Fin q => x + (if q = r then 0 else Fin.ofNat q (k/2)))
        (fun j : Fin r => Fin.ofNat q (j.val+(q-r))) u
    let loc := fun (i : Fin (n+1)) (x : Fin q) (k : ℕ) =>
      if k = 0 then ((i,Sum.inl false) : V)
      else if h : k-1 < 2*n then (i,Sum.inr (x,⟨k-1,h⟩)) else (i,Sum.inl true)
    let pair : A → V × V := fun e => match e with
      | .inl (.inl (i,u,k)) =>
        (loc i (position u k.val) k.val,loc i (position u (k.val+1)) (k.val+1))
      | .inl (.inr (i,_,j)) => (loc i 0 (2*j.val+1),loc i 0 (2*j.val+2))
      | .inr (i,_) => ((i,.inl false),(step i,.inl true))
    ∃ tail head : A → V, (∀ e, (tail e,head e) = pair e) ∧
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let cross := fun (U : Finset V) e => ¬(tail e ∈ U ↔ head e ∈ U)
    let conn := fun k : ℕ => ∀ U : Finset V, (U.Nonempty ∧ U ≠ univ) →
      k ≤ (univ.filter (cross U)).card
    let minimum := fun t : ℕ => (∀ U, cut U → t ≤ (out U).card) ∧
      ∃ U, cut U ∧ (out U).card = t
    let L := fun c : Bool => if c then tail else head
    let R := fun c : Bool => if c then head else tail
    let exits := fun (c : Bool) (U : Finset V) => univ.filter fun e => L c e ∈ U ∧ R c e ∉ U
    let ideal := fun (c : Bool) (U : Finset V) => ∀ e, R c e ∈ U → L c e ∈ U
    let tree := fun T : Finset A =>
      (∀ x y : V, ∀ U : Finset V, (∀ e ∈ T, tail e ∈ U ↔ head e ∈ U) → (x ∈ U ↔ y ∈ U)) ∧
      ∀ e ∈ T, ∃ U, cross U e ∧ ∀ j ∈ T, j ≠ e → ¬cross U j
    let domain := Set.Icc (0 : Bool → A → ℝ) 1 ∩
      (fun (y : Bool → A → ℝ) e => 1 - (y true e + y false e)) ⁻¹'
        convexHull ℝ {p : A → ℝ | ∃ T, tree T ∧ p = fun e => if e ∈ T then 1 else 0}
    let rows := fun o : V => {j : Bool × Finset V // j.2.Nonempty ∧ o ∉ j.2 ∧ ideal j.1 j.2}
    let value := fun (o : V) (y : Bool → A → ℝ) (j : rows o) =>
      ∑ e ∈ exits j.val.1 j.val.2, y j.val.1 e
    (∃ rank : V → ℕ, ∀ e, rank (tail e) < rank (head e)) ∧
    conn 3 ∧ (2 ∣ τ → conn 4) ∧ minimum τ ∧ pack τ ∧ (∀ k, pack k → k ≤ τ) ∧
    ∀ o : V, ∃ h : ℝ, (τ : ℝ)/4 < h ∧ h < (τ : ℝ)/4 + ε ∧
      (∃ y ∈ domain, ∀ j : rows o, h ≤ value o y j) ∧
      ∀ y ∈ domain, ∃ j : rows o, value o y j ≤ h) := rfl

theorem spec_gate_complete_bipartite_limit :
    SpecGate.complete_bipartite_limit =
    (∀ d k : ℕ, 2 ≤ d → (2*d-1)*k ≤ d^2 → k ≤ d/2) := rfl

theorem spec_gate_complete_bipartite_sharp :
    SpecGate.complete_bipartite_sharp =
    (∀ d : ℕ, 2 ≤ d →
    let V := Fin d ⊕ Fin d
    let A := Fin d × Fin d
    let tail := fun e : A => (Sum.inl e.1 : V)
    let head := fun e : A => (Sum.inr e.2 : V)
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let minimum := fun t : ℕ => (∀ U, cut U → t ≤ (out U).card) ∧
      ∃ U, cut U ∧ (out U).card = t
    let L := fun c : Bool => if c then tail else head
    let R := fun c : Bool => if c then head else tail
    let exits := fun (c : Bool) (U : Finset V) => univ.filter fun e => L c e ∈ U ∧ R c e ∉ U
    let ideal := fun (c : Bool) (U : Finset V) => ∀ e, R c e ∈ U → L c e ∈ U
    let matchId := fun e : A => e.2 - e.1
    let request := fun (o : V) (k : ℕ) (c : A → Bool) =>
      ∀ z (U : Finset V), (U.Nonempty ∧ o ∉ U ∧ ideal z U) →
        k ≤ ((exits z U).filter fun e => c e = z).card
    minimum d ∧ pack d ∧ (∀ k, pack k → k ≤ d) ∧
    (∀ i x : Fin d, (∃! y, matchId (x,y) = i) ∧ (∃! y, matchId (y,x) = i)) ∧
    (∀ U, cut U → ∀ i, ∃ e ∈ out U, matchId e = i) ∧
    (∀ o k c, request o k c → (2*d-1)*k ≤ d^2 ∧ k ≤ d/2) ∧
    ∀ o, request o (d/2) (fun e => decide ((matchId e).val < d/2))) := rfl

theorem spec_gate_plane_duality_three_orders :
    SpecGate.plane_duality_three_orders =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V),
    ∀ (F : Type) [Fintype F] [DecidableEq F] (left right : A → F) (_o : V) (_r : F),
    (∀ x y : V, ∀ U : Finset V, (∀ e ∈ (univ : Finset A), tail e ∈ U ↔ head e ∈ U) →
      (x ∈ U ↔ y ∈ U)) →
    (∀ x y : F, ∀ U : Finset F, (∀ e ∈ (univ : Finset A), left e ∈ U ↔ right e ∈ U) →
      (x ∈ U ↔ y ∈ U)) →
    Fintype.card V + Fintype.card F = Fintype.card A + 2 →
    (∀ v f, ∑ e, ((if tail e ∈ ({v} : Finset V) then (1 : ℝ) else 0) -
        (if head e ∈ ({v} : Finset V) then 1 else 0)) *
        ((if left e ∈ ({f} : Finset F) then (1 : ℝ) else 0) -
        (if right e ∈ ({f} : Finset F) then 1 else 0)) = 0) →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let minimum := fun t : ℕ => (∀ U, cut U → t ≤ (out U).card) ∧
      ∃ U, cut U ∧ (out U).card = t
    let live := fun B : Finset A => B.Nonempty ∧ ∀ e ∈ B, ∃ j ∈ B, right e = left j
    let circuit := fun B => live B ∧ ∀ W ⊆ B, live W → W = B
    (∀ x : A → ℝ, (∀ Y : Finset F, ∑ e, ((if left e ∈ Y then (1 : ℝ) else 0) -
        (if right e ∈ Y then 1 else 0)) * x e = 0) ↔
        ∃ p : V → ℝ, ∀ e, x e = p (tail e) - p (head e)) ∧
    (∀ k, minimum k ↔ (∀ B, circuit B → k ≤ B.card) ∧ ∃ B, circuit B ∧ B.card = k) ∧
    (∀ J : Finset A, (∀ U, cut U → ∃ e ∈ J, e ∈ out U) ↔
      ∀ B, circuit B → ∃ e ∈ J, e ∈ B) ∧
    (pack 3 ↔ ∃ p : Fin 3 → F → ℕ, (∀ i, Function.Injective (p i)) ∧
      ∀ e, 2 ≤ (univ.filter fun i => p i (left e) < p i (right e)).card)) := rfl

theorem spec_gate_planar_map_duality :
    SpecGate.planar_map_duality =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V),
    ∀ (F : Type) [Fintype F] [DecidableEq F] (left right : A → F) (_o : V) (_r : F)
      (rot : Equiv.Perm (A × Bool)),
    let v := fun d : A × Bool => if d.2 then tail d.1 else head d.1
    let f := fun d : A × Bool => if d.2 then left d.1 else right d.1
    let flip := fun d : A × Bool => (d.1,!d.2)
    (∀ L : A × Bool → Prop, (∀ d, L d → L (rot d)) → (∀ d, L d → L (flip d)) →
      ∀ d e, L d → L e) →
    Function.Surjective v → Function.Surjective f →
    (∀ d, v (rot d) = v d) → (∀ d, f (rot d) = f (flip d)) →
    Fintype.card V + Fintype.card F = Fintype.card A + 2 →
    let out := fun U : Finset V => univ.filter fun e => tail e ∈ U ∧ head e ∉ U
    let cut := fun U : Finset V => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, head e ∈ U → tail e ∈ U) ∧ (out U).Nonempty
    let pack := fun k : ℕ => ∃ c : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i
    let live := fun B : Finset A => B.Nonempty ∧ ∀ e ∈ B, ∃ j ∈ B, right e = left j
    (∀ B : Finset A, ((∃ X, cut X ∧ out X = B) ∧ (∀ X, cut X → out X ⊆ B → out X = B)) ↔
      live B ∧ ∀ W ⊆ B, live W → W = B) ∧
    (pack 3 ↔ ∃ p : Fin 3 → F → ℕ, (∀ i, Function.Injective (p i)) ∧
      ∀ e, 2 ≤ (univ.filter fun i => p i (left e) < p i (right e)).card)) := rfl

theorem spec_gate_height_two_reduction :
    SpecGate.height_two_reduction =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V),
    (∀ U : Finset (V), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : A, head e ∈ U → tail e ∈ U) →
        3 ≤ (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U).card) →
    let t := fun e : A × Fin 3 => (Sum.inl (if e.2 = 0 then tail e.1 else head e.1) : V ⊕ A)
    let h := fun e : A × Fin 3 => (Sum.inr e.1 : V ⊕ A)
    (∀ a : A, (univ.filter fun e : A × Fin 3 => e.1 = a).card = 3) ∧
    (∀ U : Finset (V ⊕ A), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : A × Fin 3, h e ∈ U → t e ∈ U) →
        3 ≤ (univ.filter fun e : A × Fin 3 => t e ∈ U ∧ h e ∉ U).card) ∧
    ((∃ c : A × Fin 3 → Fin 3, ∀ U : Finset (V ⊕ A),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, h e ∈ U → t e ∈ U) ∧
          (univ.filter fun e : A × Fin 3 => t e ∈ U ∧ h e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A × Fin 3 => t e ∈ U ∧ h e ∉ U), c e = i) →
      (∃ c : A → Fin 3, ∀ U : Finset (V),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, head e ∈ U → tail e ∈ U) ∧
          (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U), c e = i))) := rfl

theorem spec_gate_source_regularization :
    SpecGate.source_regularization =
    (∀ (S T A : Type) [Fintype S] [Fintype T] [Fintype A]
      [DecidableEq S] [DecidableEq T] [DecidableEq A] (f : A → S) (g : A → T),
    (∀ s, 0 < (univ.filter fun a => f a = s).card) →
    (∀ t, (univ.filter fun a => g a = t).card = 3) →
    let t := fun e => (Sum.inl (f e) : S ⊕ T)
    let h := fun e => (Sum.inr (g e) : S ⊕ T)
    (∀ U : Finset (S ⊕ T), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : A, h e ∈ U → t e ∈ U) →
        3 ≤ (univ.filter fun e : A => t e ∈ U ∧ h e ∉ U).card) →
    ∃ p : Equiv.Perm A, ((∀ e, f (p e) = f e) ∧ ∀ L : A → Prop, (∀ a, L a → L (p a)) →
      ∀ a b, f a = f b → L a → L b) ∧
    let E := A ⊕ (A × Fin 3)
    let W := A ⊕ (T ⊕ A)
    let u : E → A := Sum.elim id (fun z => if z.2 = 2 then p z.1 else z.1)
    let v : E → T ⊕ A := Sum.elim (fun a => .inl (g a)) (fun z => .inr z.1)
    let l := fun e => (Sum.inl (u e) : W)
    let r := fun e => (Sum.inr (v e) : W)
    (∀ s, (univ.filter fun a => u a = s).card = 4) ∧
    (∀ j, (univ.filter fun a => v a = j).card = 3) ∧
    (∀ U : Finset (W), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : E, r e ∈ U → l e ∈ U) →
        3 ≤ (univ.filter fun e : E => l e ∈ U ∧ r e ∉ U).card) ∧
    ((∃ c : E → Fin 3, ∀ U : Finset (W),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, r e ∈ U → l e ∈ U) ∧
          (univ.filter fun e : E => l e ∈ U ∧ r e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : E => l e ∈ U ∧ r e ∉ U), c e = i) →
      (∃ c : A → Fin 3, ∀ U : Finset (S ⊕ T),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, h e ∈ U → t e ∈ U) ∧
          (univ.filter fun e : A => t e ∈ U ∧ h e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A => t e ∈ U ∧ h e ∉ U), c e = i))) := rfl

theorem spec_gate_tight_dicut_gluing :
    SpecGate.tight_dicut_gluing =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V),
    (∀ U : Finset (V), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : A, head e ∈ U → tail e ∈ U) →
        3 ≤ (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U).card) →
    ∀ X : Finset V, (∀ e, head e ∈ X → tail e ∈ X) →
    (univ.filter fun e => tail e ∈ X ∧ head e ∉ X).card = 3 →
    ∀ x ∈ X, ∀ y ∈ Xᶜ,
    let π := fun (Z : Finset V) (v a : V) => if a ∈ Z then v else a
    let P := fun σ : V → V =>
      let W := ↥(univ.image σ)
      let pt := fun a => (⟨σ a,mem_image_of_mem σ (mem_univ a)⟩ : W)
      let t := fun e => pt (tail e)
      let h := fun e => pt (head e)
      (∃ c : A → Fin 3, ∀ U : Finset (W),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, h e ∈ U → t e ∈ U) ∧
          (univ.filter fun e : A => t e ∈ U ∧ h e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A => t e ∈ U ∧ h e ∉ U), c e = i)
    let connected := fun Z : Finset V => ∀ W : Finset V, W.Nonempty → W ⊂ Z →
      ∃ e, tail e ∈ Z ∧ head e ∈ Z ∧ ¬(tail e ∈ W ↔ head e ∈ W)
    connected X ∧ connected Xᶜ ∧
    (2 ≤ X.card → (univ.image (π X x)).card < Fintype.card V) ∧
    (2 ≤ (Xᶜ).card → (univ.image (π Xᶜ y)).card < Fintype.card V) ∧
    (P (π Xᶜ y) → P (π X x) →
      (∃ c : A → Fin 3, ∀ U : Finset (V),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, head e ∈ U → tail e ∈ U) ∧
          (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U), c e = i))) := rfl

theorem spec_gate_abstract_repeat_partition :
    SpecGate.abstract_repeat_partition =
    (∀ (S T A : Type) [Fintype S] [Fintype T] [Fintype A]
      [DecidableEq S] [DecidableEq T] [DecidableEq A] (f : A → S) (g : A → T),
    let ds := fun s : S => (univ.filter fun a => f a = s).card
    let dt := fun t : T => (univ.filter fun a => g a = t).card
    let d := fun (P : Finset S) s => 1 + if s ∈ P then (1 : ℕ) else 0
    let I := fun X : Finset S => @Finset.filter T
      (fun t => ∀ e ∈ (univ : Finset A), g e = t → f e ∈ X)
      (fun _ => Finset.decidableDforallFinset) univ
    let test := fun P : Finset S => ∀ X : Finset S, (X.Nonempty ∧ X ≠ univ) →
      (I X).card < X.card + (X ∩ P).card
    let out := fun U : Finset (S ⊕ T) =>
      univ.filter fun e => Sum.inl (f e) ∈ U ∧ Sum.inr (g e) ∉ U
    let cut := fun U : Finset (S ⊕ T) => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, Sum.inr (g e) ∈ U → Sum.inl (f e) ∈ U) ∧ (out U).Nonempty
    (∀ s, ds s = 3 ∨ ds s = 4) → (∀ t, dt t = 3) →
    (∀ U : Finset (S ⊕ T), (U.Nonempty ∧ U ≠ univ) →
      1 ≤ (univ.filter fun e => ¬(Sum.inl (f e) ∈ U ↔ Sum.inr (g e) ∈ U)).card) →
    (∀ U, cut U → 3 ≤ (out U).card) →
    ∃ P : Fin 3 → Finset S,
      (∀ i, Fintype.card S + (P i).card = Fintype.card T ∧ test (P i)) ∧
      ∀ s, ds s = d (P 0) s + (d (P 1) s + d (P 2) s)) := rfl

theorem spec_gate_one_color_hall :
    SpecGate.one_color_hall =
    (∀ (S T A : Type) [Fintype S] [Fintype T] [Fintype A]
      [DecidableEq S] [DecidableEq T] [DecidableEq A] (f : A → S) (g : A → T),
    let dt := fun t : T => (univ.filter fun a => g a = t).card
    let d := fun (P : Finset S) s => 1 + if s ∈ P then (1 : ℕ) else 0
    let I := fun X : Finset S => @Finset.filter T
      (fun t => ∀ e ∈ (univ : Finset A), g e = t → f e ∈ X)
      (fun _ => Finset.decidableDforallFinset) univ
    let test := fun P : Finset S => ∀ X : Finset S, (X.Nonempty ∧ X ≠ univ) →
      (I X).card < X.card + (X ∩ P).card
    let factor := fun (P : Finset S) (F : Finset A) =>
      F ⊆ univ ∧ (∀ t, (F.filter fun e => g e = t).card = 1) ∧
      ∀ s, (F.filter fun e => f e = s).card = d P s
    let out := fun U : Finset (S ⊕ T) =>
      univ.filter fun e => Sum.inl (f e) ∈ U ∧ Sum.inr (g e) ∉ U
    let cut := fun U : Finset (S ⊕ T) => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, Sum.inr (g e) ∈ U → Sum.inl (f e) ∈ U) ∧ (out U).Nonempty
    ∀ P : Finset S, (∀ t, 0 < dt t) → Fintype.card S + P.card = Fintype.card T → test P →
    ∃ F, factor P F ∧ ∀ U, cut U → ∃ e ∈ F, e ∈ out U) := rfl

theorem spec_gate_free_repeat_stars :
    SpecGate.free_repeat_stars =
    (∀ (S T A : Type) [Fintype S] [Fintype T] [Fintype A]
      [DecidableEq S] [DecidableEq T] [DecidableEq A] (f : A → S) (g : A → T),
    let ds := fun s : S => (univ.filter fun a => f a = s).card
    let dt := fun t : T => (univ.filter fun a => g a = t).card
    (∀ s, 3 ≤ ds s) → (∀ t, dt t = 3) →
    ∃ c : A → Fin 3, ∀ i, (∀ t, ((univ.filter fun e => c e = i).filter fun e => g e = t).card = 1) ∧
      ∀ s, 0 < ((univ.filter fun e => c e = i).filter fun e => f e = s).card) := rfl

theorem spec_gate_simultaneous_multigraph :
    SpecGate.simultaneous_multigraph =
    (∀ (S T A : Type) [Fintype S] [Fintype T] [Fintype A]
      [DecidableEq S] [DecidableEq T] [DecidableEq A] (f : A → S) (g : A → T),
    let ds := fun s : S => (univ.filter fun a => f a = s).card
    let dt := fun t : T => (univ.filter fun a => g a = t).card
    let d := fun (P : Finset S) s => 1 + if s ∈ P then (1 : ℕ) else 0
    let factor := fun (P : Finset S) (F : Finset A) =>
      F ⊆ univ ∧ (∀ t, (F.filter fun e => g e = t).card = 1) ∧
      ∀ s, (F.filter fun e => f e = s).card = d P s
    let I := fun X : Finset S => @Finset.filter T
      (fun t => ∀ e ∈ (univ : Finset A), g e = t → f e ∈ X)
      (fun _ => Finset.decidableDforallFinset) univ
    let test := fun P : Finset S => ∀ X : Finset S, (X.Nonempty ∧ X ≠ univ) →
      (I X).card < X.card + (X ∩ P).card
    let out := fun U : Finset (S ⊕ T) =>
      univ.filter fun e => Sum.inl (f e) ∈ U ∧ Sum.inr (g e) ∉ U
    let cut := fun U : Finset (S ⊕ T) => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, Sum.inr (g e) ∈ U → Sum.inl (f e) ∈ U) ∧ (out U).Nonempty
    let inner := fun (B : Finset A) (X : Finset S) =>
      @Finset.filter T (fun t => ∀ e ∈ B, g e = t → f e ∈ X)
        (fun _ => Finset.decidableDforallFinset) univ
    let delta := fun (B : Finset A) (X : Finset S) =>
      univ.filter fun t => t ∉ inner B X ∧ t ∉ inner B Xᶜ
    ∀ P : Fin 3 → Finset S, (∀ t, dt t = 3) →
    (∀ s, ds s = d (P 0) s + (d (P 1) s + d (P 2) s)) →
    Fintype.card S + (P 1).card = Fintype.card T →
    let stars := fun c : A → Fin 3 => ∀ i, factor (P i) (univ.filter fun e => c e = i)
    ((∃ c, stars c) ↔ ∃ F, factor (P 0) F ∧
      ∀ X : Finset S, |((X ∩ P 1).card : ℤ) - (X ∩ P 2).card| ≤ (delta (univ \ F) X).card) ∧
    (∀ c, stars c → (∀ i, test (P i)) → ∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i)) := rfl

theorem spec_gate_minimal_normalized_failure :
    SpecGate.minimal_normalized_failure =
    (∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V),
    (∀ U : Finset (V), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : A, head e ∈ U → tail e ∈ U) →
        3 ≤ (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U).card) →
    (∀ w : V,
      let m := (univ.filter fun e : A => tail e ∈ ({w} : Finset V) ∧ head e ∉ ({w} : Finset V)).card
      let n := (univ.filter fun e : A => head e ∈ ({w} : Finset V) ∧ tail e ∉ ({w} : Finset V)).card
      (3 ≤ m ∧ m ≤ 4 ∧ n = 0) ∨ (3 ≤ n ∧ n ≤ 3 ∧ m = 0)) →
    ¬(∃ c : A → Fin 3, ∀ U : Finset (V),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, head e ∈ U → tail e ∈ U) ∧
          (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A => tail e ∈ U ∧ head e ∉ U), c e = i) →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (u v : A → W),
      Fintype.card W < Fintype.card V →
      (∀ U : Finset (W), (U.Nonempty ∧ U ≠ univ) →
        (∀ e : A, v e ∈ U → u e ∈ U) →
        3 ≤ (univ.filter fun e : A => u e ∈ U ∧ v e ∉ U).card) →
      (∀ w : W,
      let m := (univ.filter fun e : A => u e ∈ ({w} : Finset W) ∧ v e ∉ ({w} : Finset W)).card
      let n := (univ.filter fun e : A => v e ∈ ({w} : Finset W) ∧ u e ∉ ({w} : Finset W)).card
      (3 ≤ m ∧ m ≤ 4 ∧ n = 0) ∨ (3 ≤ n ∧ n ≤ 3 ∧ m = 0)) →
      (∃ c : A → Fin 3, ∀ U : Finset (W),
        ((U.Nonempty ∧ U ≠ univ) ∧ (∀ e, v e ∈ U → u e ∈ U) ∧
          (univ.filter fun e : A => u e ∈ U ∧ v e ∉ U).Nonempty) →
        ∀ i, ∃ e ∈ (univ.filter fun e : A => u e ∈ U ∧ v e ∉ U), c e = i)) →
    ∀ X : Finset V, (X.Nonempty ∧ X ≠ univ) → (∀ e, head e ∈ X → tail e ∈ X) →
      (univ.filter fun e => tail e ∈ X ∧ head e ∉ X).card = 3 → X.card = 1 ∨ (Xᶜ).card = 1) := rfl

theorem spec_gate_repeat_test_equivalence :
    SpecGate.repeat_test_equivalence =
    (∀ (S T A : Type) [Fintype S] [Fintype T] [Fintype A]
      [DecidableEq S] [DecidableEq T] [DecidableEq A] (f : A → S) (g : A → T),
    let ds := fun s : S => (univ.filter fun a => f a = s).card
    let dt := fun t : T => (univ.filter fun a => g a = t).card
    let d := fun (P : Finset S) s => 1 + if s ∈ P then (1 : ℕ) else 0
    let I := fun X : Finset S => @Finset.filter T
      (fun t => ∀ e ∈ (univ : Finset A), g e = t → f e ∈ X)
      (fun _ => Finset.decidableDforallFinset) univ
    let test := fun P : Finset S => ∀ X : Finset S, (X.Nonempty ∧ X ≠ univ) →
      (I X).card < X.card + (X ∩ P).card
    let factor := fun (P : Finset S) (F : Finset A) =>
      F ⊆ univ ∧ (∀ t, (F.filter fun e => g e = t).card = 1) ∧
      ∀ s, (F.filter fun e => f e = s).card = d P s
    let out := fun U : Finset (S ⊕ T) =>
      univ.filter fun e => Sum.inl (f e) ∈ U ∧ Sum.inr (g e) ∉ U
    let cut := fun U : Finset (S ⊕ T) => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, Sum.inr (g e) ∈ U → Sum.inl (f e) ∈ U) ∧ (out U).Nonempty
    ∀ c : A → Fin 3,
    (∀ U : Finset (S ⊕ T), (U.Nonempty ∧ U ≠ univ) →
      1 ≤ (univ.filter fun e => ¬(Sum.inl (f e) ∈ U ↔ Sum.inr (g e) ∈ U)).card) →
    (∀ s, ds s = 3 ∨ ds s = 4) → (∀ t, dt t = 3) →
    ((∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i) ↔
      ∃ P : Fin 3 → Finset S, (∀ i, factor (P i) (univ.filter fun e => c e = i)) ∧
        (∀ i, Fintype.card S + (P i).card = Fintype.card T ∧ test (P i)) ∧
        ∀ s, ds s = d (P 0) s + (d (P 1) s + d (P 2) s))) := rfl

theorem spec_gate_path_exchange :
    SpecGate.path_exchange =
    (∀ (S T : Type) [Fintype T] [DecidableEq T] [DecidableEq S]
      (p : T → Fin 3 → S) (i j : Fin 3) (n : ℕ)
      (v : Fin (n+1) → S) (a : Fin n → T), Function.Injective a →
      (∀ k, p (a k) i = v k.castSucc) → (∀ k, p (a k) j = v k.succ) →
    let q := fun t k => p t (if t ∈ univ.image a then Equiv.swap i j k else k)
    let hits := fun (f : T → Fin 3 → S) (X : Finset S) (k : Fin 3) =>
      ∑ t, if f t k ∈ X then (1 : ℤ) else 0
    (∀ t, ∃ σ : Equiv.Perm (Fin 3), ∀ k, q t k = p t (σ k)) ∧
    ∀ X : Finset S,
      let delta := (if v (Fin.last n) ∈ X then (1 : ℤ) else 0) - (if v 0 ∈ X then 1 else 0)
      hits q X i - hits p X i = delta ∧ hits q X j - hits p X j = -delta ∧
      ∀ k, k ≠ i → k ≠ j → hits q X k = hits p X k) := rfl

theorem spec_gate_eriksson_fractional_separator :
    SpecGate.eriksson_fractional_separator =
    (let S := Fin 18
    let T := Fin 24
    let A := T × Fin 3
    let table : T → Fin 3 → S :=
      ![![2,5,6],![0,2,7],![0,3,8],![0,3,9],
    ![1,3,10],![1,4,5],![1,4,5],![2,4,5],
    ![8,11,12],![6,8,13],![6,9,14],![6,9,15],
    ![7,9,16],![7,10,11],![7,10,11],![8,10,11],
    ![14,17,0],![12,14,1],![12,15,2],![12,15,3],
    ![13,15,4],![13,16,17],![13,16,17],![14,16,17]]
    let f := fun e : A => table e.1 e.2
    let g := fun e : A => e.1
    let d := fun (s : S) (i : Fin 3) => 1 + if s.val / 6 = i.val then (1 : ℕ) else 0
    let fee := fun a : A => if (f a).val < 6 ∧ 16 ≤ (g a).val then (1 : ℕ) else 0
    let left := fun (s : S) (i : Fin 3) => if i.val < s.val / 6 then (1 : ℕ) else 0
    let right := fun (t : T) (i : Fin 3) => if i.val < t.val / 8 then (1 : ℕ) else 0
    let shares := fun x : A → Fin 3 → ℝ =>
      (∀ a i, 0 ≤ x a i) ∧ (∀ a, ∑ i, x a i = 1) ∧
      (∀ s i, ∑ a ∈ univ.filter (fun a => f a = s), x a i = (d s i : ℝ)) ∧
      ∀ t i, ∑ a ∈ univ.filter (fun a => g a = t), x a i = 1
    (∀ a i, right (g a) i ≤ left (f a) i + fee a) ∧
    (∑ s, ∑ i, d s i * left s i) = 18 ∧ (∑ t, ∑ i, right t i) = 24 ∧ (∑ a, fee a) = 5 ∧
    (∀ x, shares x → (6 : ℝ) ≤ 5) ∧ ¬∃ x, shares x) := rfl

theorem spec_gate_eriksson_all_source_sets :
    SpecGate.eriksson_all_source_sets =
    (let S := Fin 18
    let T := Fin 24
    let A := T × Fin 3
    let table : T → Fin 3 → S :=
      ![![2,5,6],![0,2,7],![0,3,8],![0,3,9],
    ![1,3,10],![1,4,5],![1,4,5],![2,4,5],
    ![8,11,12],![6,8,13],![6,9,14],![6,9,15],
    ![7,9,16],![7,10,11],![7,10,11],![8,10,11],
    ![14,17,0],![12,14,1],![12,15,2],![12,15,3],
    ![13,15,4],![13,16,17],![13,16,17],![14,16,17]]
    let f := fun e : A => table e.1 e.2
    let g := fun e : A => e.1
    let digits : T → Fin 3 → Fin 3 :=
      ![![2,1,0],![0,2,1],![1,0,2],![0,2,1],
    ![1,2,0],![2,1,0],![2,0,1],![0,1,2],
    ![1,0,2],![1,0,2],![2,0,1],![0,2,1],
    ![2,1,0],![0,1,2],![2,0,1],![0,2,1],
    ![1,0,2],![1,2,0],![2,0,1],![0,2,1],
    ![1,0,2],![2,1,0],![0,2,1],![0,1,2]]
    let c := fun e : A => digits e.1 e.2
    let repeatColor : S → Fin 3 := ![0,2,2,2,1,1,0,2,0,1,0,1,2,2,1,0,1,0]
    let P := fun i : Fin 3 => univ.filter fun s : S => s.val / 6 = i.val
    let Q := fun i : Fin 3 => univ.filter fun s : S => repeatColor s = i
    let ds := fun s : S => (univ.filter fun a => f a = s).card
    let dt := fun t : T => (univ.filter fun a => g a = t).card
    let d := fun (P : Finset S) s => 1 + if s ∈ P then (1 : ℕ) else 0
    let factor := fun (P : Finset S) (F : Finset A) =>
      F ⊆ univ ∧ (∀ t, (F.filter fun e => g e = t).card = 1) ∧
      ∀ s, (F.filter fun e => f e = s).card = d P s
    let I := fun X : Finset S => @Finset.filter T
      (fun t => ∀ e ∈ (univ : Finset A), g e = t → f e ∈ X)
      (fun _ => Finset.decidableDforallFinset) univ
    let test := fun P : Finset S => ∀ X : Finset S, (X.Nonempty ∧ X ≠ univ) →
      (I X).card < X.card + (X ∩ P).card
    let out := fun U : Finset (S ⊕ T) =>
      univ.filter fun e => Sum.inl (f e) ∈ U ∧ Sum.inr (g e) ∉ U
    let cut := fun U : Finset (S ⊕ T) => (U.Nonempty ∧ U ≠ univ) ∧
      (∀ e, Sum.inr (g e) ∈ U → Sum.inl (f e) ∈ U) ∧ (out U).Nonempty
    let sets := @Finset.filter (Finset S) (fun X => X.Nonempty ∧ X ≠ univ)
      (fun _ => Classical.propDecidable _) univ
    (∀ t, dt t = 3) ∧ (∀ s, ds s = 4) ∧
    sets.card = 262142 ∧ (sets.filter fun X => 3*(I X).card + 4 = 4*X.card).card = 18 ∧
    (@Finset.filter (Finset (S ⊕ T)) (fun U => cut U ∧ (out U).card = 3)
      (fun _ => Classical.propDecidable _) univ).card = 24 ∧
    (∀ U : Finset (S ⊕ T), (U.Nonempty ∧ U ≠ univ) →
      (∀ e, Sum.inr (g e) ∈ U → Sum.inl (f e) ∈ U) → 3 ≤ (out U).card) ∧
    (∀ i, test (P i)) ∧ (∀ i, test (Q i)) ∧
    (∀ X : Finset S, (X.Nonempty ∧ X ≠ univ) →
      3*(I X).card + 4 ≤ 4*X.card ∧ (3*(I X).card + 4 = 4*X.card ↔ X.card = 1)) ∧
    (∀ i, factor (Q i) (univ.filter fun e => c e = i)) ∧
    (¬∃ z : A → Fin 3, ∀ i, factor (P i) (univ.filter fun e => z e = i)) ∧
    (∀ U, cut U → ∀ i, ∃ e ∈ out U, c e = i) ∧
    (∀ U, cut U → ((out U).card = 3 ↔ ∃ t : T, U = ({Sum.inr t} : Finset (S ⊕ T))ᶜ)) ∧
    ((∀ U, cut U → 3 ≤ (out U).card) ∧ ∃ U, cut U ∧ (out U).card = 3) ∧
    ∀ k, (∃ z : A → Fin k, ∀ U, cut U → ∀ i, ∃ e ∈ out U, z e = i) → k ≤ 3) := rfl

theorem verified_bundle :
    SpecGate.woodall_quarter_bound ∧
    SpecGate.woodall_tau_ge_9_three_dijoins ∧
    SpecGate.woodall_tau_ge_2_two_dijoins ∧
    SpecGate.rooted_tree_marginal_and_coloring ∧
    SpecGate.edmonds_branching_theorem ∧
    SpecGate.extremal_five_shores_theorem ∧
    SpecGate.minimum_separated_five_shores ∧
    SpecGate.eight_packing_separated ∧
    SpecGate.eight_packing_same_tail ∧
    SpecGate.fractional_prescribed_root ∧
    SpecGate.fractional_all_roots ∧
    SpecGate.complete_bipartite_limit ∧
    SpecGate.complete_bipartite_sharp ∧
    SpecGate.plane_duality_three_orders ∧
    SpecGate.planar_map_duality ∧
    SpecGate.height_two_reduction ∧
    SpecGate.source_regularization ∧
    SpecGate.tight_dicut_gluing ∧
    SpecGate.abstract_repeat_partition ∧
    SpecGate.one_color_hall ∧
    SpecGate.free_repeat_stars ∧
    SpecGate.simultaneous_multigraph ∧
    SpecGate.minimal_normalized_failure ∧
    SpecGate.repeat_test_equivalence ∧
    SpecGate.path_exchange ∧
    SpecGate.eriksson_fractional_separator ∧
    SpecGate.eriksson_all_source_sets :=
  ⟨WoodallQuarter.woodall_quarter_bound,
    WoodallQuarter.woodall_tau_ge_9_three_dijoins,
    WoodallQuarter.woodall_tau_ge_2_two_dijoins,
    WoodallQuarter.rooted_tree_marginal_and_coloring,
    WoodallQuarter.edmonds_branching_theorem,
    WoodallQuarter.extremal_five_shores_theorem,
    WoodallQuarter.minimum_separated_five_shores,
    WoodallQuarter.eight_packing_separated,
    WoodallQuarter.eight_packing_same_tail,
    WoodallQuarter.fractional_prescribed_root,
    WoodallQuarter.fractional_all_roots,
    WoodallQuarter.complete_bipartite_limit,
    WoodallQuarter.complete_bipartite_sharp,
    WoodallQuarter.plane_duality_three_orders,
    WoodallQuarter.planar_map_duality,
    WoodallQuarter.height_two_reduction,
    WoodallQuarter.source_regularization,
    WoodallQuarter.tight_dicut_gluing,
    WoodallQuarter.abstract_repeat_partition,
    WoodallQuarter.one_color_hall,
    WoodallQuarter.free_repeat_stars,
    WoodallQuarter.simultaneous_multigraph,
    WoodallQuarter.minimal_normalized_failure,
    WoodallQuarter.repeat_test_equivalence,
    WoodallQuarter.path_exchange,
    WoodallQuarter.eriksson_fractional_separator,
    WoodallQuarter.eriksson_all_source_sets⟩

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
#print axioms WoodallQuarter.minimum_separated_five_shores
#print axioms WoodallQuarter.Audit.spec_gate_minimum_separated_five_shores
#print axioms WoodallQuarter.eight_packing_separated
#print axioms WoodallQuarter.Audit.spec_gate_eight_packing_separated
#print axioms WoodallQuarter.eight_packing_same_tail
#print axioms WoodallQuarter.Audit.spec_gate_eight_packing_same_tail
#print axioms WoodallQuarter.fractional_prescribed_root
#print axioms WoodallQuarter.Audit.spec_gate_fractional_prescribed_root
#print axioms WoodallQuarter.fractional_all_roots
#print axioms WoodallQuarter.Audit.spec_gate_fractional_all_roots
#print axioms WoodallQuarter.complete_bipartite_limit
#print axioms WoodallQuarter.Audit.spec_gate_complete_bipartite_limit
#print axioms WoodallQuarter.complete_bipartite_sharp
#print axioms WoodallQuarter.Audit.spec_gate_complete_bipartite_sharp
#print axioms WoodallQuarter.plane_duality_three_orders
#print axioms WoodallQuarter.Audit.spec_gate_plane_duality_three_orders
#print axioms WoodallQuarter.planar_map_duality
#print axioms WoodallQuarter.Audit.spec_gate_planar_map_duality
#print axioms WoodallQuarter.height_two_reduction
#print axioms WoodallQuarter.Audit.spec_gate_height_two_reduction
#print axioms WoodallQuarter.source_regularization
#print axioms WoodallQuarter.Audit.spec_gate_source_regularization
#print axioms WoodallQuarter.tight_dicut_gluing
#print axioms WoodallQuarter.Audit.spec_gate_tight_dicut_gluing
#print axioms WoodallQuarter.abstract_repeat_partition
#print axioms WoodallQuarter.Audit.spec_gate_abstract_repeat_partition
#print axioms WoodallQuarter.one_color_hall
#print axioms WoodallQuarter.Audit.spec_gate_one_color_hall
#print axioms WoodallQuarter.free_repeat_stars
#print axioms WoodallQuarter.Audit.spec_gate_free_repeat_stars
#print axioms WoodallQuarter.simultaneous_multigraph
#print axioms WoodallQuarter.Audit.spec_gate_simultaneous_multigraph
#print axioms WoodallQuarter.minimal_normalized_failure
#print axioms WoodallQuarter.Audit.spec_gate_minimal_normalized_failure
#print axioms WoodallQuarter.repeat_test_equivalence
#print axioms WoodallQuarter.Audit.spec_gate_repeat_test_equivalence
#print axioms WoodallQuarter.path_exchange
#print axioms WoodallQuarter.Audit.spec_gate_path_exchange
#print axioms WoodallQuarter.eriksson_fractional_separator
#print axioms WoodallQuarter.Audit.spec_gate_eriksson_fractional_separator
#print axioms WoodallQuarter.eriksson_all_source_sets
#print axioms WoodallQuarter.Audit.spec_gate_eriksson_all_source_sets
#print axioms WoodallQuarter.Strict.separate
#print axioms WoodallQuarter.Strict.remainder
#print axioms WoodallQuarter.Strict.strict_budget
#print axioms WoodallQuarter.Strict.strict_charge
#print axioms WoodallQuarter.Strict.strict_tree
#print axioms WoodallQuarter.Strict.strict_fractional
#print axioms WoodallQuarter.strict_extremal
#print axioms WoodallQuarter.Coexistence.qualifies
#print axioms WoodallQuarter.Coincident.same_tail
#print axioms WoodallQuarter.Coincident.no_strict
#print axioms WoodallQuarter.Coincident.family
#print axioms WoodallQuarter.Bipartite.integer_limit
#print axioms WoodallQuarter.Bipartite.perfect
#print axioms WoodallQuarter.Bipartite.sharp
#print axioms WoodallQuarter.Bipartite.upper
#print axioms WoodallQuarter.RingGraph.acyclic
#print axioms WoodallQuarter.RingGraph.full
#print axioms WoodallQuarter.RingGraph.minimum
#print axioms WoodallQuarter.RingGraph.terminal
#print axioms WoodallQuarter.RingGraph.connected
#print axioms WoodallQuarter.RingGraph.no_five
#print axioms WoodallQuarter.RingGraph.projected
#print axioms WoodallQuarter.RingGraph.available
#print axioms WoodallQuarter.RingGraph.simultaneous
#print axioms WoodallQuarter.Plane.telescope
#print axioms WoodallQuarter.Plane.tension
#print axioms WoodallQuarter.Plane.circulation
#print axioms WoodallQuarter.Plane.circuit_cut
#print axioms WoodallQuarter.Plane.cut_live
#print axioms WoodallQuarter.Plane.girth
#print axioms WoodallQuarter.Plane.feedback
#print axioms WoodallQuarter.Plane.three_orders
#print axioms WoodallQuarter.Plane.spans_map
#print axioms WoodallQuarter.Plane.from_rotation
#print axioms WoodallQuarter.Plane.minimal_iff
#print axioms WoodallQuarter.Normalize.height_wide
#print axioms WoodallQuarter.Normalize.height_project
#print axioms WoodallQuarter.Normalize.cycles
#print axioms WoodallQuarter.Normalize.degrees
#print axioms WoodallQuarter.Normalize.regular_wide
#print axioms WoodallQuarter.Normalize.regular_project
#print axioms WoodallQuarter.Normalize.normalize
#print axioms WoodallQuarter.Normalize.wide_quotient
#print axioms WoodallQuarter.Normalize.quotient_stars
#print axioms WoodallQuarter.Normalize.bipartite_stars
#print axioms WoodallQuarter.Normalize.smallest
#print axioms WoodallQuarter.Incidence.necessary
#print axioms WoodallQuarter.Incidence.packing_repeat_iff
#print axioms WoodallQuarter.Incidence.exchange
#print axioms WoodallQuarter.Normalize.internal_side
#print axioms WoodallQuarter.Normalize.smaller
#print axioms WoodallQuarter.Normalize.glue
#print axioms WoodallQuarter.Incidence.cut_count
#print axioms WoodallQuarter.Incidence.hall
#print axioms WoodallQuarter.Incidence.factor_hits
#print axioms WoodallQuarter.Incidence.individual
#print axioms WoodallQuarter.Incidence.regular_three
#print axioms WoodallQuarter.Incidence.free_stars
#print axioms WoodallQuarter.Incidence.two_ends
#print axioms WoodallQuarter.Incidence.residual_iff
#print axioms WoodallQuarter.Incidence.realization_iff
#print axioms WoodallQuarter.Incidence.realized_packing
#print axioms WoodallQuarter.Partition.whole_common
#print axioms WoodallQuarter.Partition.whole_profile
#print axioms WoodallQuarter.Partition.class_integral
#print axioms WoodallQuarter.Partition.split_base
#print axioms WoodallQuarter.Incidence.supermodular
#print axioms WoodallQuarter.Incidence.normalized_bound
#print axioms WoodallQuarter.Incidence.abstract_partition
#print axioms WoodallQuarter.Eriksson.outward
#print axioms WoodallQuarter.Eriksson.inward
#print axioms WoodallQuarter.Eriksson.local_test
#print axioms WoodallQuarter.Eriksson.all_tests
#print axioms WoodallQuarter.Eriksson.all_cuts
#print axioms WoodallQuarter.Eriksson.number_of_shores
#print axioms WoodallQuarter.Eriksson.singleton_minimizers
#print axioms WoodallQuarter.Eriksson.all_ideals
#print axioms WoodallQuarter.Eriksson.tight_count
#print axioms WoodallQuarter.Eriksson.only_stars
#print axioms WoodallQuarter.Eriksson.sees
#print axioms WoodallQuarter.Eriksson.exact_three
#print axioms WoodallQuarter.Eriksson.five_arcs
#print axioms WoodallQuarter.Eriksson.six_le_five
#print axioms WoodallQuarter.Eriksson.no_shares
#print axioms WoodallQuarter.Eriksson.no_prescribed
#print axioms WoodallQuarter.Audit.verified_bundle
