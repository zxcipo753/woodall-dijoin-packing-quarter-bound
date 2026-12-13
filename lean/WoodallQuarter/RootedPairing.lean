module

public import WoodallQuarter.EdmondsBranching

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A : Type}

-- The inactive reverse slots are loops and can never witness an entering arc.
def auxiliary (D : Net V A) (k : ℕ) (r : A → Prop) : Net V ((Fin k × A) ⊕ A) where
  tail := Sum.elim (fun z => D.tail z.2) D.head
  head := Sum.elim (fun z => D.head z.2) (fun e => if r e then D.tail e else D.head e)

variable [Fintype V] [Fintype A] [DecidableEq V]

theorem one_side (D : Net V A) (o : V) (k : ℕ) (r : A → Prop) [DecidablePred r]
    (h : ∀ U, Row D o U → k ≤ ((outEdges D U).filter r).card) :
    ∃ J : Fin k → Finset A, (∀ i, ∀ e ∈ J i, r e) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i U, Row D o U → ∃ e ∈ J i, e ∈ outEdges D U := by
  let G := auxiliary D k r
  have cap : ∀ X : Finset V, X.Nonempty → o ∉ X →
      k ≤ (univ.filter (Enters G X)).card := by
    intro X hn ho
    by_cases hi : Ideal D X
    · refine (h X ⟨hn, ho, hi⟩).trans (card_le_card_of_injOn (Sum.inr : A → (Fin k × A) ⊕ A) ?_ Sum.inr_injective.injOn)
      intro e he
      obtain ⟨hx, hr⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_univ _, by simpa [Enters, G, auxiliary, hr] using mem_out.mp hx⟩
    · unfold Ideal at hi
      push Not at hi
      obtain ⟨e, hh, ht⟩ := hi
      let f : Fin k → (Fin k × A) ⊕ A := fun i => .inl (i, e)
      have hf : Function.Injective f := by
        intro i j hij
        exact congrArg Prod.fst (Sum.inl.inj hij)
      have hm : Set.MapsTo f (univ : Finset (Fin k)) (univ.filter (Enters G X)) :=
        fun i _ => mem_filter.mpr ⟨mem_univ _, hh, ht⟩
      simpa using card_le_card_of_injOn f hm hf.injOn
  obtain ⟨T, hT, hd⟩ := (edmonds G o k).mp cap
  let J := fun i => univ.filter fun e => r e ∧ Sum.inr e ∈ T i
  refine ⟨J, fun _ _ he => (mem_filter.mp he).2.1, ?_, ?_⟩
  · exact fun i j hn => disjoint_left.mpr fun e he hf =>
      disjoint_left.mp (hd i j hn) (mem_filter.mp he).2.2 (mem_filter.mp hf).2.2
  · intro i U hu
    obtain ⟨z, hz, hz'⟩ := (hT i).2 U hu.1 hu.2.1
    cases z with
    | inl z => exact False.elim (hz'.2 (hu.2.2 z.2 hz'.1))
    | inr e =>
      by_cases hr : r e
      · refine ⟨e, mem_filter.mpr ⟨mem_univ _, hr, hz⟩, ?_⟩
        simpa [Enters, G, auxiliary, hr] using hz'
      · simp [Enters, G, auxiliary, hr] at hz'

theorem rooted_pairing {D : Net V A} {o : V} {k : ℕ} (hk : 0 < k)
    {col : A → Bool} (hc : Requests D o k col) : Packs D k := by
  classical
  obtain ⟨R, hr, dr, ar⟩ := one_side D o k (fun e => col e = true) (hc true)
  obtain ⟨B, hb, db, ab⟩ := one_side D.rev o k (fun e => col e = false) (hc false)
  apply (packing_iff hk).mpr
  refine ⟨fun i => R i ∪ B i, ?_, ?_⟩
  · intro i U hu
    by_cases ho : o ∈ U
    · obtain ⟨e, he⟩ := hu.2.2
      have hi : Ideal D.rev Uᶜ := by
        intro f
        simp only [mem_compl]
        exact mt (hu.2.1 f)
      obtain ⟨f, hf, hf'⟩ := ab i Uᶜ
        ⟨⟨_, mem_compl.mpr (mem_out.mp he).2⟩, by simp [ho], hi⟩
      rw [out_compl] at hf'
      exact ⟨f, mem_union_right _ hf, hf'⟩
    · obtain ⟨e, he, he'⟩ := ar i U ⟨hu.1.1, ho, hu.2.1⟩
      exact ⟨e, mem_union_left _ he, he'⟩
  · intro i j hn
    apply disjoint_left.mpr
    intro e he hf
    rcases mem_union.mp he with h₁|h₁ <;> rcases mem_union.mp hf with h₂|h₂
    · exact disjoint_left.mp (dr i j hn) h₁ h₂
    · exact Bool.noConfusion ((hr _ _ h₁).symm.trans (hb _ _ h₂))
    · exact Bool.noConfusion ((hb _ _ h₁).symm.trans (hr _ _ h₂))
    · exact disjoint_left.mp (db i j hn) h₁ h₂

end WoodallQuarter
