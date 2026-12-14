module

public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter.Strict

variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A]

def EligibleAt (D : Net V A) (o : V) (t : ℕ) (Q : Finset V) : Prop :=
  Shore Q ∧ 2 ≤ Q.card ∧ (boundary D Q).card = 3 ∧
    ∃ c, (outEdges (D.dir c) Q).card = 2 ∧ ∃ W : Finset V, W ⊂ Q ∧
      Row (D.dir c) o W ∧ (outEdges (D.dir c) W).card = t ∧
      ((outEdges (D.dir c) Q).filter fun e => (D.dir c).tail e ∈ W).card = 1

def FiveAt (D : Net V A) (o : V) (t : ℕ) : Prop :=
  ∃ F : Finset (Finset V), 5 ≤ F.card ∧ (∀ Q ∈ F, EligibleAt D o t Q) ∧
    ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P

theorem weak {D : Net V A} {t : ℕ} {o : V} {Q : Finset V}
    (h : EligibleAt D o t Q) : Eligible D o Q := by
  obtain ⟨hs,hq,hb,c,he,W,hw,hr,_⟩ := h
  obtain ⟨S,hS,hi⟩ := source_inside hr.1 hr.2.2
  exact ⟨hs,hq,hb,c,he,S,hS.trans hw.1,hi,fun ho => hr.2.1 (hS ho)⟩

-- If both exits start in W, Q ∖ W is a filter. Its entering arcs
-- fit into the entrance of Q and the non-exit part of the smaller cut.
theorem separate {D : Net V A} {Q W : Finset V} {t : ℕ}
    (hl : Lower D t) (hi : Ideal D W) (hw : W ⊆ Q) (ht : (outEdges D W).card = t)
    (he : (outEdges D Q).card = 2) (ha : (outEdges D.rev Q).card = 1)
    (hn : ∃ e ∈ outEdges D Q, D.tail e ∈ W) :
    ((outEdges D Q).filter fun e => D.tail e ∈ W).card = 1 := by
  classical
  obtain ⟨a,h₁,h₂⟩ := hn
  have pos : 0 < ((outEdges D Q).filter fun e => D.tail e ∈ W).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨h₁,h₂⟩⟩
  by_contra bad
  have hall (e) (h : e ∈ outEdges D Q) : D.tail e ∈ W := by
    have eq := eq_of_subset_of_card_le (filter_subset (fun e => D.tail e ∈ W) (outEdges D Q))
      (by omega)
    exact (mem_filter.mp (show e ∈ (outEdges D Q).filter fun e => D.tail e ∈ W by
      rw [eq]; exact h)).2
  have sub : outEdges D Q ⊆ outEdges D W :=
    fun e h => mem_out.mpr ⟨hall e h,fun hu => (mem_out.mp h).2 (hw hu)⟩
  have hf : Ideal D.rev (Q \ W) := by
    intro e h
    obtain ⟨hx,hy⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨Classical.byContradiction fun hh =>
      hy (hall e (mem_out.mpr ⟨hx,hh⟩)),fun hh => hy (hi e hh)⟩
  have near : outEdges D.rev Q ⊆ outEdges D.rev (Q \ W) := by
    intro e h
    obtain ⟨hx,hy⟩ := mem_out.mp h
    exact mem_out.mpr ⟨mem_sdiff.mpr ⟨hx,fun hh => hy (hw (hi e hh))⟩,
      fun hh => hy (mem_sdiff.mp hh).1⟩
  have low := lower_rev hl _ (dicut_of_out hf
    ((card_pos.mp (show 0 < (outEdges D.rev Q).card by omega)).mono near))
  have cover : outEdges D.rev (Q \ W) ⊆ outEdges D.rev Q ∪ (outEdges D W \ outEdges D Q) := by
    intro e h
    obtain ⟨hx,hy⟩ := mem_out.mp h
    obtain ⟨hq,hnw⟩ := mem_sdiff.mp hx
    by_cases hh : D.tail e ∈ Q
    · have hm : D.tail e ∈ W := Classical.byContradiction fun hn' => hy (mem_sdiff.mpr ⟨hh,hn'⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_out.mpr ⟨hm,hnw⟩,fun h' => (mem_out.mp h').2 hq⟩)
    exact mem_union_left _ (mem_out.mpr ⟨hq,hh⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card sub
  omega

-- Retain the residual ideal in the injection from the original mark count.
theorem remainder {D : Net V A} {w : A → ℕ} {U : Finset V} {f : Event V → A}
    {o : V}
    (hu : Row D o U) (hi : Internal D U) (S : Finset (Event V))
    (hm : ∀ q ∈ S, Marked D w U f q) (ha : Apart D f S)
    (hn : ∀ q ∈ S, ¬U ⊆ q.2) :
    let W := U.filter fun v => ∀ q ∈ S, v ∉ q.2
    Row D o W ∧ (outEdges D W).card + S.card ≤ (outEdges D U).card := by
  classical
  intro W
  let B := outEdges D U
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

  exact ⟨hw,(Nat.add_le_add_right le _).trans hL.le⟩

def exempt (D : Net V A) (o : V) (t : ℕ) (q : Event V) : Prop :=
  0 < q.1 ∧ EligibleAt D o t q.2

theorem strict_budget {D : Net V A} {w : A → ℕ} {o : V} {t : ℕ}
    {F : Finset I} {R : I → Finset V} (h : Clean D o F R)
    (hc : EdgeConn D 3) (hl : Lower D t) (hw : ∀ e, load D F R e ≤ w e)
    (i : I) (hi : i ∈ F) (S : Finset (Event V)) (f : Event V → A)
    (hm : ∀ q ∈ S, Marked D w (R i) f q ∧ ¬exempt D o t q)
    (ha : Apart D f S) : t + S.card ≤ (outEdges D (R i)).card := by
  classical
  let H := S.filter fun q => R i ⊆ q.2
  let K := S.filter fun q => ¬R i ⊆ q.2
  let W := (R i).filter fun v => ∀ q ∈ K, v ∉ q.2
  have hs : H.card + K.card = S.card := card_filter_add_card_filter_not _
  have hsmall : H.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp',hs⟩ := mem_filter.mp hp
    obtain ⟨hq',ht⟩ := mem_filter.mp hq
    have hx := (mem_out.mp (hm p hp').1.2.2.1).1
    have hy := (mem_out.mp (hm q hq').1.2.2.1).1
    rcases lt_trichotomy p.1 q.1 with he|he|he
    · exact (ha p hp' q hq' he (hs hy)).elim
    · exact level_unique (hm p hp').1.1.1 (hm q hq').1.1.1 he (hs hx) (ht hx)
    exact (ha q hq' p hp' he (ht hx)).elim

  obtain ⟨hrow,hle⟩ := remainder (h.1 i hi).1 (h.1 i hi).2 K (f := f) (w := w)
    (fun q hq => (hm q (mem_filter.mp hq).1).1)
    (fun p hp q hq => ha p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2)
  change Row D o W at hrow
  change (outEdges D W).card + K.card ≤ _ at hle
  have hmin := hl W (row_cut hrow hc)
  by_contra! bad
  have eq : (outEdges D W).card = t := by omega
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨hq',sub⟩ := mem_filter.mp hq
  obtain ⟨mark,hn⟩ := hm q hq'
  obtain ⟨pos,shore,size,border,_⟩ := exceptional hi (h.1 i hi).1 hw mark.1 sub
  have incl : W ⊆ q.2 := (filter_subset _ _).trans sub
  have markedTail : D.tail (f q) ∈ W := by
    refine mem_filter.mpr ⟨(mem_out.mp mark.2.2.1).1,fun p hp ht => ?_⟩
    obtain ⟨hp',hns⟩ := mem_filter.mp hp
    rcases lt_or_ge p.1 q.1 with he|he
    · exact ha p hp' q hq' he ht
    exact hns (sub.trans (level_nest mark.1.1 (hm p hp').1.1.1 he (mem_out.mp mark.2.1).1 ht))
  have proper : W ⊂ q.2 := by
    refine ⟨incl,fun rev => ?_⟩
    have he := Subset.antisymm incl rev
    have hh := ideal_iff.mp hrow.2.2
    rw [he,mark.1.2.2] at hh
    contradiction
  exact hn ⟨pos,shore,size,border,true,mark.1.2.1,W,proper,hrow,eq,
    separate hl hrow.2.2 incl eq mark.1.2.1 mark.1.2.2 ⟨_,mark.2.1,markedTail⟩⟩

theorem strict_charge [Nonempty I] [Nonempty A] {D : Net V A} {w : A → ℕ} {o : V} {t : ℕ}
    {F : Finset I} {R : I → Finset V} (h : Clean D o F R)
    (hc : EdgeConn D 3) (hl : Lower D t) (hw : ∀ e, load D F R e ≤ w e)
    (S : Finset (Event V)) (hs : ∀ q ∈ S, RedEvent D w q ∧ ¬exempt D o t q) :
    t * F.card + S.card ≤ (∑ e, w e) := by
  classical
  have exits : ∀ q : Event V, ∃ f : A, q ∈ S → Preferred D F R q.2 f := by
    intro q
    by_cases hq : q ∈ S
    · obtain ⟨f,hf⟩ := preferred_exit h (hs q hq).1.2.1
      exact ⟨f, fun _ => hf⟩
    exact ⟨Classical.arbitrary A, fun hm => (hq hm).elim⟩
  choose f hf using exits
  let paid := fun q : Event V => q.1 < load D F R (f q)
  let P := S.filter paid
  let N := S.filter fun q => ¬paid q
  obtain ⟨a,ha,hap⟩ := marking P f F R (D := D) (w := w)
    (fun q hq => ⟨(hs q (mem_filter.mp hq).1).1.1,
      (hf q (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
  have budget (i : I) (hi : i ∈ F) :
      t + (P.filter fun q => a q = i).card ≤ (outEdges D (R i)).card := by
    apply strict_budget h hc hl hw i hi _ f
    · intro q hq
      obtain ⟨hq',he⟩ := mem_filter.mp hq
      have hqS := (mem_filter.mp hq').1
      have hg : f q ∈ outEdges D (R i) := he ▸ (ha q hq').2
      exact ⟨⟨(hs q hqS).1, (hf q hqS).1, hg, (hf q hqS).2 i hi hg⟩, (hs q hqS).2⟩
    · intro p hp q hq hl' hx
      exact hap p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hl' hx
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have pay := sum_le_sum budget
  rw [sum_add_distrib,
    ← card_eq_sum_card_fiberwise (show Set.MapsTo a P F from fun q hq => (ha q hq).1),
    ← load_sum D F R] at pay
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at pay
  have unpaid (e : A) (_ : e ∈ (univ : Finset A)) :
      load D F R e + (N.filter fun q => f q = e).card ≤ w e := by
    let G := N.filter fun q => f q = e
    have he (q) (hq : q ∈ G) :
        AtLevel D w q ∧ D.tail e ∈ q.2 ∧ q.1 ∈ Ico (load D F R e) (w e) := by
      obtain ⟨hn,he⟩ := mem_filter.mp hq
      obtain ⟨hq',hp⟩ := mem_filter.mp hn
      have ht := (hs q hq').1.1
      have hout := (hf q hq').1
      rw [← he]
      exact ⟨ht,(mem_out.mp hout).1,mem_Ico.mpr ⟨le_of_not_gt hp, event_heavy ht hout⟩⟩
    have inj : Set.InjOn Prod.fst G := fun p hp q hq hij =>
      level_unique (he p hp).1 (he q hq).1 hij (he p hp).2.1 (he q hq).2.1
    have hn := card_le_card_of_injOn Prod.fst (show Set.MapsTo Prod.fst G
      (Ico (load D F R e) (w e)) from fun q hq => (he q hq).2.2) inj
    rw [Nat.card_Ico] at hn
    have := hw e
    change load D F R e + G.card ≤ w e
    omega
  have unp := sum_le_sum unpaid
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise
    (show Set.MapsTo f N (univ : Finset A) from fun _ _ => mem_univ _)] at unp
  have hz : P.card + N.card = S.card := card_filter_add_card_filter_not paid
  rw [mul_comm t]
  omega

end WoodallQuarter.Strict
