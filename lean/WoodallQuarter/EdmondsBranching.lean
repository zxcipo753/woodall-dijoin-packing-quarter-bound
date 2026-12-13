module

public import WoodallQuarter.DigraphCore

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Extension

variable {V A I : Type} [Fintype I]

def miss (R X : Finset V) : ℕ := if Disjoint R X then 1 else 0

def need (R : I → Finset V) (X : Finset V) : ℕ := ∑ i, miss (R i) X

def cap (D : Net V A) (E : Finset A) (X : Finset V) : ℕ :=
  ∑ e ∈ E, if Enters D X e then 1 else 0

def Feasible (D : Net V A) (E : Finset A) (R : I → Finset V) : Prop :=
  ∀ X : Finset V, X.Nonempty → need R X ≤ cap D E X

theorem cap_filter (D : Net V A) (E : Finset A) (X : Finset V) :
    cap D E X = (E.filter (Enters D X)).card := by simp [cap]

variable [DecidableEq V]

theorem submod (D : Net V A) (E : Finset A) (X Z : Finset V) :
    cap D E (X ∩ Z) + cap D E (X ∪ Z) ≤ cap D E X + cap D E Z := by
  unfold cap
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [Enters, mem_inter, mem_union]
  split_ifs <;> grind

theorem supermod (P X Z : Finset V) :
    miss P X + miss P Z ≤ miss P (X ∩ Z) + miss P (X ∪ Z) := by
  have h₁ : Disjoint P (X ∪ Z) ↔ Disjoint P X ∧ Disjoint P Z := disjoint_union_right
  have h₂ : Disjoint P X ∨ Disjoint P Z → Disjoint P (X ∩ Z) := by
    rintro (h|h)
    · exact h.mono_right inter_subset_left
    · exact h.mono_right inter_subset_right
  unfold miss
  split_ifs <;> grind

theorem tight_inter {D : Net V A} {E : Finset A} {R : I → Finset V}
    (h : Feasible D E R) (i : I) (X Z : Finset V)
    (hne : (X ∩ Z).Nonempty) (hx : need R X = cap D E X)
    (hz : need R Z = cap D E Z) (hix : ¬Disjoint (R i) X) (hiz : ¬Disjoint (R i) Z) :
    need R (X ∩ Z) = cap D E (X ∩ Z) ∧ ¬Disjoint (R i) (X ∩ Z) := by
  have a := h _ hne
  have b := h (X ∪ Z) (hne.mono (inter_subset_left.trans subset_union_left))
  have c := submod D E X Z
  have d : need R X + need R Z ≤ need R (X ∩ Z) + need R (X ∪ Z) := by
    unfold need
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => supermod _ _ _
  refine ⟨by omega, fun hi => ?_⟩
  have ds : need R X + need R Z < need R (X ∩ Z) + need R (X ∪ Z) := by
    unfold need
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_lt_sum (fun _ _ => supermod _ _ _)
    refine ⟨i, mem_univ _, ?_⟩
    unfold miss
    rw [ite_eq_right hix, ite_eq_right hiz, ite_eq_left hi]
    omega
  omega

theorem gain (R : I → Finset V) (i : I) (X : Finset V) (hx : ¬Disjoint (R i) X) :
    need R X < need R (X \ R i) := by
  apply sum_lt_sum
  · intro j _
    have : Disjoint (R j) X → Disjoint (R j) (X \ R i) :=
      fun h => h.mono_right sdiff_subset
    unfold miss
    split_ifs <;> grind
  · have hd : Disjoint (R i) (X \ R i) :=
      disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
    refine ⟨i, mem_univ _, ?_⟩
    unfold miss
    rw [ite_eq_right hx,ite_eq_left hd]
    decide

def grow [DecidableEq I] (R : I → Finset V) (i : I) (v : V) : I → Finset V :=
  Function.update R i (insert v (R i))

theorem grow_eq [DecidableEq I] (R : I → Finset V) (i : I) (v : V) (Z : Finset V) :
    need (grow R i v) Z + (if v ∈ Z ∧ Disjoint (R i) Z then 1 else 0) = need R Z := by
  unfold need
  have ha : (if v ∈ Z ∧ Disjoint (R i) Z then 1 else 0 : ℕ) =
      ∑ j : I, if i = j then (if v ∈ Z ∧ Disjoint (R i) Z then 1 else 0) else 0 := by simp
  rw [ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : i = j
  · subst j
    simp only [grow, Function.update_self, miss, disjoint_insert_left]
    split_ifs <;> grind
  · simp [grow, hj, Ne.symm hj]

omit [DecidableEq V] in
theorem cap_erase [DecidableEq A] (D : Net V A) (E : Finset A) {e : A} (he : e ∈ E)
    (Z : Finset V) :
    cap D (E.erase e) Z + (if Enters D Z e then 1 else 0) = cap D E Z :=
  sum_erase_add _ (fun j => if Enters D Z j then 1 else 0) he

variable [Fintype V] [DecidableEq I] [DecidableEq A]

theorem step {D : Net V A} {E : Finset A} {R : I → Finset V}
    (h : Feasible D E R) (hr : ∀ j, (R j).Nonempty) (i : I) (hi : R i ≠ univ) :
    ∃ e ∈ E, D.tail e ∈ R i ∧ D.head e ∉ R i ∧
      Feasible D (E.erase e) (grow R i (D.head e)) := by
  let good := fun X => need R X = cap D E X ∧ ¬Disjoint (R i) X ∧ (X \ R i).Nonempty
  have hu : good univ := by
    have hm : ∀ j, ¬Disjoint (R j) univ := by
      intro j
      obtain ⟨v, hv⟩ := hr j
      exact fun hh => disjoint_left.mp hh hv (mem_univ v)
    have hz (j) : miss (R j) univ = 0 := ite_eq_right (hm j)
    refine ⟨by simp [need, hz, cap, Enters], hm i, ?_⟩
    exact sdiff_nonempty_of_card_lt_card (card_lt_card ⟨subset_univ _, fun hh =>
      hi (Subset.antisymm (subset_univ _) hh)⟩)
  obtain ⟨X, hx, hmin⟩ := (univ.filter good).exists_min_image card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  obtain ⟨ht, hm, hn⟩ := (mem_filter.mp hx).2
  have hc := (gain R i X hm).trans_le (h _ hn)
  rw [ht, cap_filter, cap_filter] at hc
  obtain ⟨e, hey, hex⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨he, hev, heu⟩ := mem_filter.mp hey
  obtain ⟨hv, hv'⟩ := mem_sdiff.mp hev
  have hu' : D.tail e ∈ X := by
    by_contra h'
    exact hex (mem_filter.mpr ⟨he, hv, h'⟩)
  have huR : D.tail e ∈ R i := by
    by_contra h'
    exact heu (mem_sdiff.mpr ⟨hu', h'⟩)
  refine ⟨e, he, huR, hv', fun Z hz => ?_⟩
  have a := grow_eq R i (D.head e) Z
  have b := cap_erase D E he Z
  have d := h Z hz
  by_contra! hf
  have het : Enters D Z e := by
    by_contra h'
    rw [ite_eq_right h'] at b
    omega
  rw [ite_eq_left het] at b
  have hzm : ¬Disjoint (R i) Z := by
    intro hd
    rw [ite_eq_left (show D.head e ∈ Z ∧ Disjoint (R i) Z from ⟨het.1, hd⟩)] at a
    omega
  have hzt : need R Z = cap D E Z := by omega
  obtain ⟨hit, him⟩ := tight_inter h i X Z ⟨_, mem_inter.mpr ⟨hv, het.1⟩⟩ ht hzt hm hzm
  have hsmall : good (X ∩ Z) :=
    ⟨hit, him, _, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv, het.1⟩, hv'⟩⟩
  exact (card_lt_card (show X ∩ Z ⊂ X from
    ⟨inter_subset_left, fun hs => het.2 (mem_inter.mp (hs hu')).2⟩)).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_univ _, hsmall⟩))

def Completion (D : Net V A) (E : Finset A) (R : I → Finset V) : Prop :=
  ∃ T : I → Finset A, (∀ j, T j ⊆ E) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ j, (T j).card + (R j).card = Fintype.card V) ∧
    ∀ j (X : Finset V), X.Nonempty → Disjoint (R j) X → ∃ e ∈ T j, Enters D X e

theorem complete (D : Net V A) (E : Finset A) (R : I → Finset V)
    (hr : ∀ j, (R j).Nonempty) (h : Feasible D E R) : Completion D E R := by
  induction E using Finset.strongInductionOn generalizing R with
  | _ E ih =>
    by_cases hf : ∀ i, R i = univ
    · refine ⟨fun _ => ∅, fun _ => empty_subset _, by simp, by simp [hf], ?_⟩
      rintro i X ⟨v, hv⟩ hd
      exact False.elim (disjoint_left.mp hd (by rw [hf]; exact mem_univ v) hv)
    push Not at hf
    obtain ⟨i, hi⟩ := hf
    obtain ⟨e, he, ht, hh, hg⟩ := step h hr i hi
    have sub : ∀ j, R j ⊆ grow R i (D.head e) j := by
      intro j
      by_cases hj : j = i
      · subst j; simp [grow]
      · simp [grow, hj]
    obtain ⟨T, hT, hd, hc, ha⟩ :=
      ih _ (erase_ssubset he) _ (fun j => (hr j).mono (sub j)) hg
    have hn : ∀ j, e ∉ T j := fun j hj => (mem_erase.mp (hT j hj)).1 rfl
    let B := fun j => if j = i then insert e (T j) else T j
    have htB (j : I) (f : A) : f ∈ B j ↔ (j = i ∧ f = e) ∨ f ∈ T j := by
      by_cases hj : j = i <;> simp [B, hj]
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro j f h'
      rcases (htB j f).mp h' with ⟨_, rfl⟩ | h''
      · exact he
      · exact (mem_erase.mp (hT j h'')).2
    · intro j k hjk
      refine disjoint_left.mpr fun f a b => ?_
      have h₁ := (htB j f).mp a
      have h₂ := (htB k f).mp b
      rcases h₁ with ⟨hji,hfe⟩|hfj <;> rcases h₂ with ⟨hki,hfe'⟩|hfk
      · exact hjk (hji.trans hki.symm)
      · exact hn k (hfe ▸ hfk)
      · exact hn j (hfe' ▸ hfj)
      · exact disjoint_left.mp (hd j k hjk) hfj hfk
    · intro j
      have a := hc j
      by_cases hj : j = i
      · subst j
        simp [grow, card_insert_of_notMem hh] at a
        simp [B, card_insert_of_notMem (hn i)]
        omega
      · simpa [B, grow, hj] using a
    · intro j X hx hm
      by_cases hm' : Disjoint (grow R i (D.head e) j) X
      · obtain ⟨f, hf, hfe⟩ := ha j X hx hm'
        exact ⟨f, (htB j f).mpr (.inr hf), hfe⟩
      have hji : j = i := by
        by_contra hj
        exact hm' (by simpa [grow, hj] using hm)
      subst j
      have hv : D.head e ∈ X := by
        by_contra hn'
        exact hm' (by simp [grow, disjoint_insert_left, hn', hm])
      exact ⟨e, (htB i e).mpr (.inl ⟨rfl, rfl⟩), hv, disjoint_left.mp hm ht⟩

end Extension

variable {V A : Type} [Fintype V] [Fintype A]

theorem edmonds (D : Net V A) (o : V) (k : ℕ) :
    (∀ X : Finset V, X.Nonempty → o ∉ X → k ≤ (univ.filter (Enters D X)).card) ↔
    ∃ T : Fin k → Finset A, (∀ i, Branch D o (T i)) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  classical
  constructor
  · intro h
    let R : Fin k → Finset V := fun _ => {o}
    have hR : Extension.Feasible D univ R := by
      intro X hx
      rw [Extension.cap_filter]
      by_cases ho : o ∈ X
      · simp [Extension.need, R, Extension.miss, ho]
      · simpa [Extension.need, R, Extension.miss, ho] using h X hx ho
    obtain ⟨T, _, hd, hc, ha⟩ := Extension.complete D univ R (by simp [R]) hR
    exact ⟨T, fun i => ⟨by simpa [R] using hc i, fun X hx ho =>
      ha i X hx (by simp [R, ho])⟩, hd⟩
  · rintro ⟨T, ht, hd⟩ X hx ho
    choose f hf he using fun i => (ht i).2 X hx ho
    have hi : Function.Injective f := by
      intro i j hij
      by_contra h'
      exact disjoint_left.mp (hd i j h') (hf i) (hij.symm ▸ hf j)
    simpa using card_le_card_of_injOn f
      (show Set.MapsTo f (univ : Finset (Fin k)) (univ.filter (Enters D X)) from
        fun i _ => mem_filter.mpr ⟨mem_univ _, he i⟩) hi.injOn

end WoodallQuarter
