module

public import WoodallQuarter.Components
public import WoodallQuarter.DualityUncrossing

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

abbrev Event (V : Type) := ℕ × Finset V

variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A]

def AtLevel (D : Net V A) (w : A → ℕ) (q : Event V) : Prop :=
  q.2 ∈ parts D (light w q.1)

def RedEvent (D : Net V A) (w : A → ℕ) (q : Event V) : Prop :=
  AtLevel D w q ∧ (outEdges D q.2).card = 2 ∧ (outEdges D.rev q.2).card = 1

theorem level_nest {D : Net V A} {w : A → ℕ} {q p : Event V}
    (hq : AtLevel D w q) (hp : AtLevel D w p) (hle : q.1 ≤ p.1)
    {x : V} (hx : x ∈ q.2) (hy : x ∈ p.2) : q.2 ⊆ p.2 :=
  part_nested (fun _ he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.trans hle⟩)
    hq hp hx hy

theorem level_unique {D : Net V A} {w : A → ℕ} {q p : Event V}
    (hq : AtLevel D w q) (hp : AtLevel D w p) (he : q.1 = p.1)
    {x : V} (hx : x ∈ q.2) (hy : x ∈ p.2) : q = p :=
  Prod.ext he (Subset.antisymm (level_nest hq hp he.le hx hy) (level_nest hp hq he.ge hy hx))

def Preferred (D : Net V A) (F : Finset I) (R : I → Finset V) (Q : Finset V) (f : A) : Prop :=
  f ∈ outEdges D Q ∧ ∀ i ∈ F, f ∈ outEdges D (R i) →
    ∀ g ∈ outEdges D Q, D.head g ∉ R i

omit [Fintype V] in
theorem preferred_exit {D : Net V A} {F : Finset I} {R : I → Finset V} {o : V}
    (hc : Clean D o F R) {Q : Finset V} (h : (outEdges D Q).card = 2) :
    ∃ f, Preferred D F R Q f := by
  classical
  obtain ⟨f,g,_,he⟩ := card_eq_two.mp h
  have hf : f ∈ outEdges D Q := by rw [he]; simp
  have hg : g ∈ outEdges D Q := by rw [he]; simp
  by_cases ha : ∀ i ∈ F, f ∈ outEdges D (R i) → D.head g ∉ R i
  · refine ⟨f,hf, fun i hi hm j hj => ?_⟩
    rw [he, mem_insert, mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact (mem_out.mp hm).2
    · exact ha i hi hm
  push Not at ha
  obtain ⟨i, hi, hfi, hgi⟩ := ha
  refine ⟨g,hg, fun j hj hgj e he' => ?_⟩
  rw [he, mem_insert, mem_singleton] at he'
  rcases he' with rfl|rfl
  · have hm : ¬Disjoint (R i) (R j) := fun hd =>
      disjoint_left.mp hd ((hc.1 i hi).1.2.2 g hgi) (mem_out.mp hgj).1
    rcases hc.2 i hi j hj hm with h'|h'
    · exact False.elim ((mem_out.mp hgj).2 (h' hgi))
    exact fun h'' => (mem_out.mp hfi).2 (h' h'')
  exact (mem_out.mp hgj).2

def Marked (D : Net V A) (w : A → ℕ) (U : Finset V) (f : Event V → A)
    (q : Event V) : Prop :=
  RedEvent D w q ∧ f q ∈ outEdges D q.2 ∧ f q ∈ outEdges D U ∧
    ∀ g ∈ outEdges D q.2, D.head g ∉ U

def Apart (D : Net V A) (f : Event V → A) (S : Finset (Event V)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → D.tail (f q) ∉ p.2

theorem second_arc {D : Net V A} {w : A → ℕ} {U : Finset V} {f : Event V → A}
    {q : Event V} (hm : Marked D w U f q) (hu : Ideal D U) :
    ∃ g ∈ outEdges D U, D.tail g ∈ q.2 ∧ g ≠ f q := by
  have ht := (mem_out.mp hm.2.1).1
  have hx := (mem_out.mp hm.2.2.1).1
  by_cases hq : q.2 ⊆ U
  · obtain ⟨g,hg,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({f q} : Finset A).card < (outEdges D q.2).card by rw [hm.1.2.1, card_singleton]; decide)
    exact ⟨g, mem_out.mpr ⟨hq (mem_out.mp hg).1, hm.2.2.2 g hg⟩,
      (mem_out.mp hg).1, fun he => hne (mem_singleton.mpr he)⟩
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hq
  obtain ⟨g,_,ha,hb,hg⟩ := part_split hm.1.1 ht hv hx hv'
  refine ⟨g, ?_, ha, fun he => (mem_out.mp hm.2.1).2 (he ▸ hb)⟩
  rw [out_eq_boundary hu, mem_boundary]
  exact hg

theorem count_marks {D : Net V A} {w : A → ℕ} {U : Finset V} {f : Event V → A}
    {o : V} {t : ℕ} (hc : EdgeConn D 3) (hl : Lower D t)
    (hu : Row D o U) (hi : Internal D U) (S : Finset (Event V))
    (hm : ∀ q ∈ S, Marked D w U f q) (ha : Apart D f S)
    (hn : ∀ q ∈ S, ¬U ⊆ q.2) : t + S.card ≤ (outEdges D U).card := by
  classical
  let B := outEdges D U
  let W := U.filter fun v => ∀ q ∈ S, v ∉ q.2
  have tail (q) (hq : q ∈ S) := (mem_out.mp (hm q hq).2.1).1
  have label (q) (hq : q ∈ S) : f q ∈ B := (hm q hq).2.2.1
  have same (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hx : D.tail (f p) ∈ q.2)
      (hy : D.tail (f q) ∈ p.2) : p = q := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact (ha p hp q hq h hy).elim
    · exact level_unique (hm _ hp).1.1 (hm _ hq).1.1 h (tail _ hp) hx
    exact (ha q hq p hp h hx).elim
  have inj : Set.InjOn f S := by
    intro p hp q hq he
    exact same p hp q hq (by rw [he]; exact tail _ hq) (by rw [← he]; exact tail _ hp)
  have closed (q) (hq : q ∈ S) (e : A) (h : D.head e ∈ U) (ht : D.tail e ∈ q.2) :
      D.head e ∈ q.2 := by
    by_contra hh
    exact (hm q hq).2.2.2 e (mem_out.mpr ⟨ht,hh⟩) h
  have hw : Row D o W := by
    refine ⟨?_, fun ho => hu.2.1 (mem_filter.mp ho).1, fun e hh => ?_⟩
    · rcases S.eq_empty_or_nonempty with hs|hs
      · simpa [W,hs] using hu.1
      obtain ⟨q,hq,hmax⟩ := S.exists_max_image Prod.fst hs
      have hn' : U ∩ q.2 ⊂ U :=
        ⟨inter_subset_left, fun h => hn q hq (h.trans inter_subset_right)⟩
      have he : (U ∩ q.2).Nonempty :=
        ⟨_, mem_inter.mpr ⟨(mem_out.mp (label q hq)).1, tail _ hq⟩⟩
      obtain ⟨e, ht, hh, hc'⟩ := hi _ he hn'
      have he' : D.head e ∈ q.2 ∧ D.tail e ∉ q.2 := by
        have a := closed q hq e hh
        simp only [Cross, mem_inter, ht, hh] at hc'
        tauto
      refine ⟨_, mem_filter.mpr ⟨ht, fun p hp hy => ?_⟩⟩
      exact he'.2 (level_nest (hm p hp).1.1 (hm q hq).1.1 (hmax p hp)
        (closed p hp e hh hy) he'.1 hy)
    · obtain ⟨hh', hb⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hu.2.2 e hh', fun q hq ht => hb q hq (closed q hq e hh' ht)⟩
  -- Reserve one unused old boundary arc for every new crossing.
  have spare (q) (hq : q ∈ S) : ∃ g ∈ B, D.tail g ∈ q.2 ∧ g ∉ S.image f := by
    let C := S.filter fun p => p.2 ⊆ q.2
    obtain ⟨p,hp,hmin⟩ := C.exists_min_image Prod.fst
      ⟨q, mem_filter.mpr ⟨hq, Subset.refl _⟩⟩
    obtain ⟨hp',hpq⟩ := mem_filter.mp hp
    obtain ⟨g,hg,hgt,hgn⟩ := second_arc (hm p hp') hu.2.2
    refine ⟨g,hg,hpq hgt, fun hg' => ?_⟩
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hg'
    have hle : r.1 ≤ p.1 := le_of_not_gt fun h => ha p hp' r hr h hgt
    have hrp := level_nest (hm r hr).1.1 (hm p hp').1.1 hle (tail r hr) hgt
    have hge := hmin r (mem_filter.mpr ⟨hr,hrp.trans hpq⟩)
    exact hgn (congrArg f (level_unique (hm r hr).1.1 (hm p hp').1.1
      (le_antisymm hle hge) (tail r hr) hgt))
  let L := B \ S.image f
  have assign (e : A) (he : e ∈ outEdges D W) :
      ∃ g ∈ L, (g = e ∧ D.tail g ∈ W) ∨
        ∃ q ∈ S, D.head e ∈ q.2 ∧ D.tail g ∈ q.2 := by
    obtain ⟨ht,hh⟩ := mem_out.mp he
    by_cases hh' : D.head e ∈ U
    · have h' : ¬∀ q ∈ S, D.head e ∉ q.2 := fun h => hh (mem_filter.mpr ⟨hh',h⟩)
      push Not at h'
      obtain ⟨q,hq,heq⟩ := h'
      obtain ⟨g,hg,hg',hg''⟩ := spare q hq
      exact ⟨g,mem_sdiff.mpr ⟨hg,hg''⟩, .inr ⟨q,hq,heq,hg'⟩⟩
    · refine ⟨e, mem_sdiff.mpr ⟨mem_out.mpr ⟨(mem_filter.mp ht).1,hh'⟩, ?_⟩, .inl ⟨rfl,ht⟩⟩
      intro h'
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
      exact (mem_filter.mp ht).2 q hq (tail _ hq)
  have unique (e j : A) (he : e ∈ outEdges D W) (hj : j ∈ outEdges D W)
      (p q : Event V) (_hp : p ∈ S) (hq : q ∈ S)
      (hx : D.head e ∈ p.2) (hy : D.head j ∈ q.2) (hs : p.2 ⊆ q.2) : e = j := by
    have he' : e ∈ outEdges D.rev q.2 :=
      mem_out.mpr ⟨hs hx, (mem_filter.mp (mem_out.mp he).1).2 q hq⟩
    have hj' : j ∈ outEdges D.rev q.2 :=
      mem_out.mpr ⟨hy, (mem_filter.mp (mem_out.mp hj).1).2 q hq⟩
    exact card_le_one.mp (hm q hq).1.2.2.le _ he' _ hj'
  have le : (outEdges D W).card ≤ L.card := by
    have choose' : ∀ e : ↥(outEdges D W), ∃ g : ↥L, (g.val = e.val ∧ D.tail g.val ∈ W) ∨
        ∃ q ∈ S, D.head e.val ∈ q.2 ∧ D.tail g.val ∈ q.2 := by
      intro e
      obtain ⟨g,hg,h⟩ := assign e e.property
      exact ⟨⟨g,hg⟩, h⟩
    choose a ha' using choose'
    have hia : Function.Injective a := by
      intro e j heq
      have h₁ := ha' e
      rw [heq] at h₁
      apply Subtype.ext
      rcases h₁ with ⟨h₁,h₂⟩|⟨p,hp,h₁,h₂⟩ <;>
        rcases ha' j with ⟨h₃,h₄⟩|⟨q,hq,h₃,h₄⟩
      · exact h₁.symm.trans h₃
      · exact ((mem_filter.mp h₂).2 q hq h₄).elim
      · exact ((mem_filter.mp h₄).2 p hp h₂).elim
      rcases le_total p.1 q.1 with h|h
      · exact unique _ _ e.property j.property p q hp hq h₁ h₃
          (level_nest (hm p hp).1.1 (hm q hq).1.1 h h₂ h₄)
      exact (unique _ _ j.property e.property q p hq hp h₃ h₁
          (level_nest (hm q hq).1.1 (hm p hp).1.1 h h₄ h₂)).symm
    have hcard := Fintype.card_le_of_injective a hia
    rwa [Fintype.card_coe, Fintype.card_coe] at hcard
  have hs : S.image f ⊆ B := image_subset_iff.mpr label
  have hL : L.card + S.card = B.card := by
    rw [← card_image_of_injOn inj]
    exact card_sdiff_add_card_eq_card hs
  exact (Nat.add_le_add_right ((hl W (row_cut hw hc)).trans le) _).trans hL.le

end WoodallQuarter
