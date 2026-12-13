module

public import WoodallQuarter.DigraphCore

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Orientation

variable {V A : Type}

def Allows (D : Net V A) (E : Finset A) (c : A → Bool) (U : Finset V) (e : A) : Prop :=
  (D.tail e ∈ U ∧ D.head e ∉ U ∧ (e ∉ E ∨ c e = true)) ∨
  (D.head e ∈ U ∧ D.tail e ∉ U ∧ (e ∉ E ∨ c e = false))

def Live (D : Net V A) (E : Finset A) (c : A → Bool) : Prop :=
  ∀ U, (∀ e, ¬Allows D E c U e) → ∀ e, ¬Cross D U e

theorem obstruct [DecidableEq A] {D : Net V A} {E : Finset A} {c : A → Bool}
    (h : Live D E c) (e : A) (b : Bool)
    (hf : ¬Live D (insert e E) (Function.update c e b)) :
    ∃ U : Finset V, (D.tail e ∈ U ↔ b = false) ∧ (D.head e ∈ U ↔ b = true) ∧
      ∀ j, j ≠ e → ¬Allows D E c U j := by
  unfold Live at hf
  push Not at hf
  obtain ⟨U, hu, j, hj⟩ := hf
  have hn (f : A) (hf : f ≠ e) : ¬Allows D E c U f := by
    simpa [Allows, hf] using hu f
  have he : Allows D E c U e := by
    by_contra h'
    exact h U (fun f => if hfe : f = e then hfe.symm ▸ h' else hn f hfe) j hj
  have hb := hu e
  simp [Allows] at hb
  unfold Allows at he
  exact ⟨U, by grind, by grind, hn⟩

theorem orient [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {D : Net V A} (h : Lower D 2) (E : Finset A) : ∃ c, Live D E c := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false, fun U hu e => ?_⟩
    have := hu e
    simp only [Allows, notMem_empty, not_false_eq_true, true_or, and_true] at this
    unfold Cross
    tauto
  | @insert e E _ ih =>
    obtain ⟨c, hc⟩ := ih
    by_contra! hn
    obtain ⟨X, htx, hhx, hx⟩ := obstruct hc e false (hn _)
    obtain ⟨Y, hty, hhy, hy⟩ := obstruct hc e true (hn _)
    simp at htx hhx hty hhy
    have both (j : A) : ¬Allows D E c (X ∩ Y) j ∧ ¬Allows D E c (X ∪ Y) j := by
      by_cases hj : j = e
      · subst j
        simp [Allows, htx, hty, hhx, hhy]
      · have a := hx j hj
        have b := hy j hj
        simp only [Allows, mem_inter, mem_union] at a b ⊢
        tauto
    have hsub : boundary D X ⊆ {e} := by
      intro j hj
      rw [mem_singleton]
      by_contra hj'
      have a := hc _ (fun f => (both f).1) j
      have b := hc _ (fun f => (both f).2) j
      have d := hx j hj'
      have g := hy j hj'
      have l := mem_boundary.mp hj
      simp only [Cross, mem_inter, mem_union, Allows] at a b d g l
      cases cb : c j <;> simp only [cb] at d g <;> grind
    have he : e ∈ boundary D X := mem_boundary.mpr fun hs => hhx (hs.mp htx)
    have hs := card_le_card hsub
    rw [card_singleton] at hs
    obtain ⟨h₁, h₂⟩ := split_small h (card_pos.mpr ⟨_, he⟩) (by omega)
    have := boundary_size D X
    omega

end Orientation

theorem two_colors {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    {D : Net V A} (h : Lower D 2) : Packs D 2 := by
  classical
  obtain ⟨c, hc⟩ := Orientation.orient h univ
  refine ⟨fun e => if c e then 0 else 1, fun U hu i => ?_⟩
  obtain ⟨f, hf⟩ := hu.2.2
  have exits (X : Finset V) (hx : Cross D X f) : ∃ e, Orientation.Allows D univ c X e := by
    by_contra! hn
    exact hc X hn f hx
  have ht := mem_out.mp hf
  fin_cases i
  · obtain ⟨e, he⟩ := exits U (fun ha => ht.2 (ha.mp ht.1))
    simp only [Orientation.Allows, mem_univ, not_true_eq_false, false_or] at he
    rcases he with ⟨a, b, d⟩|⟨a, b, _⟩
    · exact ⟨e, mem_out.mpr ⟨a, b⟩, by simp [d]⟩
    · exact False.elim (b (hu.2.1 e a))
  · obtain ⟨e, he⟩ := exits Uᶜ (by simp [Cross, ht.1, ht.2])
    simp only [Orientation.Allows, mem_compl, not_not, mem_univ, not_true_eq_false, false_or] at he
    rcases he with ⟨a, b, _⟩|⟨a, b, d⟩
    · exact False.elim (a (hu.2.1 e b))
    · exact ⟨e, mem_out.mpr ⟨b, a⟩, by simp [d]⟩

end WoodallQuarter
