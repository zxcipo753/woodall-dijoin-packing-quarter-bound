module

public import WoodallQuarter.Gluing

@[expose] public section

noncomputable section

set_option maxHeartbeats 2200000

open Finset
open scoped Classical

namespace WoodallQuarter.Normalize

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
  {D : Net V A} {X : Finset V}

-- As in the component reductions, an arc made into a loop keeps its
-- index. Neither star counts it. Only non-loop indices can belong to a cut.
def Stars (D : Net V A) (a b : ℕ) : Prop :=
  ∀ v,
    let m := (outEdges D {v}).card
    let n := (outEdges D.rev {v}).card
    (3 ≤ m ∧ m ≤ a ∧ n = 0) ∨ (3 ≤ n ∧ n ≤ b ∧ m = 0)

omit [Fintype V] in
theorem reverse_stars {a b : ℕ} (h : Stars D a b) : Stars D.rev b a :=
  fun v => (h v).symm

theorem wide_quotient (h : Wide D) (π : V → V) : Wide (reduced D π) := by
  intro U hu hi
  let P := univ.filter fun v => point π v ∈ U
  have mem (v) : v ∈ P ↔ point π v ∈ U := by simp [P]
  have hs : Shore P := by
    obtain ⟨x,hx⟩ := hu.1
    obtain ⟨v,hv⟩ := point_onto π x
    refine ⟨⟨v,(mem v).mpr (hv.symm ▸ hx)⟩,fun he => hu.2 ?_⟩
    apply eq_univ_of_forall
    intro j
    obtain ⟨w,rfl⟩ := point_onto π j
    exact (mem w).mp (by rw [he]; exact mem_univ w)
  have ideal : Ideal D P := fun e ha => (mem _).mpr (hi e ((mem _).mp ha))
  have eq : outEdges (reduced D π) U = outEdges D P := by
    ext e; simp only [mem_out,reduced,project,Function.comp_apply,mem]
  rw [eq]; exact h P hs ideal

theorem quotient_stars {a b : ℕ} (ha : 3 ≤ a) (hs : Stars D a b)
    (hi : Ideal D X) (ht : (outEdges D X).card = 3) {x : V} (hx : x ∈ X) :
    Stars (reduced D (collapse X x)) a b := by
  let π := collapse X x
  intro z
  obtain ⟨v,rfl⟩ := point_onto π z
  have pull (N : Net V A) (W : Finset V) (h : ∀ u, point π u = point π v ↔ u ∈ W) :
      outEdges (reduced N π) {point π v} = outEdges N W := by
    ext e
    simp only [mem_out,reduced,project,Function.comp_apply,mem_singleton,h]
  by_cases hv : v ∈ X
  · have eq (u) : point π u = point π v ↔ u ∈ X := by
      constructor
      · intro he
        rcases fiber hx u v he with rfl|h
        · exact hv
        exact h.1
      intro hu
      apply Subtype.ext
      change collapse X x u = collapse X x v
      simp [collapse,hu,hv]
    have h₁ := (congrArg card (pull D X eq)).trans ht
    have h₂ := (congrArg card (pull D.rev X eq)).trans (ideal_iff.mp hi)
    exact .inl ⟨h₁.ge,h₁.le.trans ha,h₂⟩
  have eq (u) : point π u = point π v ↔ u ∈ ({v} : Finset V) := by
    rw [mem_singleton]
    exact ⟨fun he => (fiber hx u v he).resolve_right (fun h => hv h.2),congrArg (point π)⟩
  change (3 ≤ (outEdges (reduced D π) {point π v}).card ∧
      (outEdges (reduced D π) {point π v}).card ≤ a ∧
      (outEdges (reduced D.rev π) {point π v}).card = 0) ∨
    (3 ≤ (outEdges (reduced D.rev π) {point π v}).card ∧
      (outEdges (reduced D.rev π) {point π v}).card ≤ b ∧
      (outEdges (reduced D π) {point π v}).card = 0)
  rw [pull D {v} eq,pull D.rev {v} eq]
  exact hs v

theorem bipartite_stars {S T : Type} [DecidableEq S] [DecidableEq T]
    {f : A → S} {g : A → T} (hs : ∀ s, Incidence.deg f univ s = 3 ∨ Incidence.deg f univ s = 4)
    (ht : ∀ t, Incidence.deg g univ t = 3) : Stars (Incidence.graph f g) 4 3 := by
  rintro (s|t)
  · have e : outEdges (Incidence.graph f g) {Sum.inl s} = univ.filter fun i => f i = s := by
      ext; simp [Incidence.graph]
    have a : Ideal (Incidence.graph f g) {Sum.inl s} := by intro i; simp [Incidence.graph]
    have b : (outEdges (Incidence.graph f g) {Sum.inl s}).card = Incidence.deg f univ s := congrArg card e
    have := hs s
    exact .inl ⟨by omega,by omega,ideal_iff.mp a⟩
  have e : outEdges (Incidence.graph f g).rev {Sum.inr t} = univ.filter fun i => g i = t := by
    ext; simp [Incidence.graph,Net.rev]
  have a : Ideal (Incidence.graph f g).rev {Sum.inr t} := by intro i; simp [Incidence.graph,Net.rev]
  have b := (congrArg card e).trans (ht t)
  exact .inr ⟨b.ge,b.le,ideal_iff.mp a⟩

theorem smallest (hw : Wide D) (hs : Stars D 4 3) (hn : ¬Packs D 3)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (N : Net W A),
      Fintype.card W < Fintype.card V → Wide N → Stars N 4 3 → Packs N 3)
    (X : Finset V) (hx : IsDicut D X) (ht : (outEdges D X).card = 3) :
    X.card = 1 ∨ (Xᶜ).card = 1 := by
  obtain ⟨e,he⟩ := hx.2.2
  obtain ⟨ha,hb⟩ := mem_out.mp he
  have hc := mem_compl.mpr hb
  by_contra! h
  have a := card_pos.mpr (show X.Nonempty from ⟨_,ha⟩)
  have b := card_pos.mpr (show Xᶜ.Nonempty from ⟨_,hc⟩)
  have l := quotient_stars (by decide : 3 ≤ 4) hs hx.2.1 ht ha
  have hr := dicut_rev (D := D.rev) hx
  have ht' : (outEdges D.rev Xᶜ).card = 3 := by rw [out_compl]; exact ht
  have r := reverse_stars (quotient_stars le_rfl (reverse_stars hs) hr.2.1 ht' hc)
  apply hn
  apply glue hw hx ht ha hc
  · exact hmin _ _ (smaller (D.head e) (X := Xᶜ) (by omega)) (wide_quotient hw _) r
  exact hmin _ _ (smaller (D.tail e) (X := X) (by omega)) (wide_quotient hw _) l

end WoodallQuarter.Normalize
