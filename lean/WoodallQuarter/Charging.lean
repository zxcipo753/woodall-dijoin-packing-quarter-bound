module

public import WoodallQuarter.MarkCounting

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A]

theorem event_heavy {D : Net V A} {w : A → ℕ} {q : Event V} (hq : AtLevel D w q)
    {e : A} (he : e ∈ outEdges D q.2) : q.1 < w e := by
  by_contra! h
  have a := part_closed hq e (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (mem_out.mp he).2 (a.mp (mem_out.mp he).1)

theorem marking [Nonempty I] {D : Net V A} {w : A → ℕ} (P : Finset (Event V))
    (f : Event V → A) (F : Finset I) (R : I → Finset V)
    (h : ∀ q ∈ P, AtLevel D w q ∧ f q ∈ outEdges D q.2 ∧ q.1 < load D F R (f q)) :
    ∃ a : Event V → I, (∀ q ∈ P, a q ∈ F ∧ f q ∈ outEdges D (R (a q))) ∧
      ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → D.tail (f q) ∈ p.2 → a p ≠ a q := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|hp
    · exact ⟨fun _ => Classical.arbitrary I, by simp⟩
    obtain ⟨q,hq,hmax⟩ := P.exists_max_image Prod.fst hp
    let B := P.erase q
    obtain ⟨a,ha,hb⟩ := ih B (erase_ssubset hq) (fun p hp => h p (mem_erase.mp hp).2)
    let H := B.filter fun p => D.tail (f q) ∈ p.2
    have inj : Set.InjOn Prod.fst (H : Set (Event V)) := by
      intro p hp r hr he
      obtain ⟨hp',hx⟩ := mem_filter.mp hp
      obtain ⟨hr',hy⟩ := mem_filter.mp hr
      exact level_unique (h p (mem_erase.mp hp').2).1 (h r (mem_erase.mp hr').2).1 he hx hy
    have bound : H.card ≤ q.1 := by
      have m : Set.MapsTo Prod.fst (H : Set (Event V)) (range q.1 : Set ℕ) := by
        intro p hp
        obtain ⟨hp',hx⟩ := mem_filter.mp hp
        obtain ⟨hn,hm⟩ := mem_erase.mp hp'
        exact mem_range.mpr (lt_of_le_of_ne (hmax p hm) fun he =>
          hn (level_unique (h p hm).1 (h q hq).1 he hx (mem_out.mp (h q hq).2.1).1))
      simpa using card_le_card_of_injOn Prod.fst m inj
    have lt := (card_image_le (s := H) (f := a)).trans bound
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (lt.trans_lt (h q hq).2.2)
    refine ⟨Function.update a q i, fun p hp => ?_, fun p hp r hr hl hx => ?_⟩
    · by_cases he : p = q
      · subst p
        simpa only [Function.update_self] using mem_filter.mp hi
      simpa only [Function.update_of_ne he] using ha p (mem_erase.mpr ⟨he,hp⟩)
    · have hne : p ≠ q := fun he => (hmax r hr).not_gt (he ▸ hl)
      rw [Function.update_of_ne hne]
      have hpb : p ∈ B := mem_erase.mpr ⟨hne,hp⟩
      by_cases he : r = q
      · subst r
        rw [Function.update_self]
        exact fun he' => hn (mem_image.mpr ⟨p,mem_filter.mpr ⟨hpb,hx⟩,he'⟩)
      rw [Function.update_of_ne he]
      exact hb p hpb r (mem_erase.mpr ⟨he,hr⟩) hl hx

def Skip (D : Net V A) (o : V) (b : ℕ) (q : Event V) : Prop :=
  b = 0 ∧ 0 < q.1 ∧ Eligible D o q.2

theorem exceptional {D : Net V A} {w : A → ℕ} {q : Event V} {o : V}
    {F : Finset I} {R : I → Finset V} {i : I} (hi : i ∈ F) (hr : Row D o (R i))
    (hw : ∀ e, load D F R e ≤ w e) (hq : RedEvent D w q) (hs : R i ⊆ q.2) :
    0 < q.1 ∧ Eligible D o q.2 := by
  obtain ⟨e,he⟩ := card_pos.mp (by rw [hq.2.2]; decide : 0 < (outEdges D.rev q.2).card)
  obtain ⟨hy,hx⟩ := mem_out.mp he
  have hn : D.head e ∉ R i := fun h => hx (hs (hr.2.2 e h))
  obtain ⟨x,hxi⟩ := hr.1
  obtain ⟨f,hf,_,_,hg⟩ := part_split hq.1 (hs hxi) hy hxi hn
  have hp : 0 < load D F R f := by
    apply card_pos.mpr
    exact ⟨i, mem_filter.mpr ⟨hi, by rw [out_eq_boundary hr.2.2]; exact mem_boundary.mpr hg⟩⟩
  obtain ⟨S,hsub,hsrc⟩ := source_inside hr.1 hr.2.2
  refine ⟨hp.trans_le ((hw f).trans (mem_filter.mp hf).2), shore_of_out
    (D := D) (card_pos.mp (by rw [hq.2.1]; decide)), ?_, ?_, true, hq.2.1, S,
    hsub.trans hs, hsrc, fun ho => hr.2.1 (hsub ho)⟩
  · exact one_lt_card.mpr ⟨x, hs hxi, D.head e, hy, fun he' => hn (he' ▸ hxi)⟩
  · rw [boundary_size,hq.2.1,hq.2.2]

theorem row_budget {D : Net V A} {w : A → ℕ} {o : V} {t b : ℕ}
    {F : Finset I} {R : I → Finset V} (h : Clean D o F R)
    (hc : EdgeConn D 3) (hl : Lower D t) (hw : ∀ e, load D F R e ≤ w e)
    (i : I) (hi : i ∈ F) (S : Finset (Event V)) (f : Event V → A)
    (hm : ∀ q ∈ S, Marked D w (R i) f q ∧ ¬Skip D o b q)
    (ha : Apart D f S) : t + S.card ≤ (outEdges D (R i)).card + b := by
  have hb : (S.filter fun q => R i ⊆ q.2).card ≤ b := by
    by_cases h₀ : b = 0
    · subst b
      apply le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hq',hs⟩ := mem_filter.mp hq
      exact (hm q hq').2 ⟨rfl, exceptional hi (h.1 i hi).1 hw (hm q hq').1.1 hs⟩
    apply le_trans _ (show 1 ≤ b by omega)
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
  have hd := count_marks hc hl (h.1 i hi).1 (h.1 i hi).2
    (S.filter fun q => ¬R i ⊆ q.2) (f := f) (w := w)
    (fun q hq => (hm q (mem_filter.mp hq).1).1)
    (fun p hp q hq => ha p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2)
  have := card_filter_add_card_filter_not (s := S) (fun q => R i ⊆ q.2)
  omega

omit [Fintype V] in
theorem load_sum (D : Net V A) (F : Finset I) (R : I → Finset V) :
    ∑ e, load D F R e = ∑ i ∈ F, (outEdges D (R i)).card := by
  calc
    _ = ∑ e : A, ∑ i ∈ F, if e ∈ outEdges D (R i) then 1 else 0 := by simp [load]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by
        rw [sum_boole,Nat.cast_id,filter_mem_eq_of_subset (subset_univ _)]

theorem charge [Nonempty I] [Nonempty A] {D : Net V A} {w : A → ℕ} {o : V} {t b : ℕ}
    {F : Finset I} {R : I → Finset V} (h : Clean D o F R)
    (hc : EdgeConn D 3) (hl : Lower D t) (hw : ∀ e, load D F R e ≤ w e)
    (S : Finset (Event V)) (hs : ∀ q ∈ S, RedEvent D w q ∧ ¬Skip D o b q) :
    t * F.card + S.card ≤ (∑ e, w e) + b * F.card := by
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
      t + (P.filter fun q => a q = i).card ≤ (outEdges D (R i)).card + b := by
    apply row_budget h hc hl hw i hi _ f
    · intro q hq
      obtain ⟨hq',he⟩ := mem_filter.mp hq
      have hqS := (mem_filter.mp hq').1
      have hg : f q ∈ outEdges D (R i) := he ▸ (ha q hq').2
      exact ⟨⟨(hs q hqS).1, (hf q hqS).1, hg, (hf q hqS).2 i hi hg⟩, (hs q hqS).2⟩
    · intro p hp q hq hl' hx
      exact hap p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hl' hx
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have pay := sum_le_sum budget
  rw [sum_add_distrib, sum_add_distrib,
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
  rw [mul_comm t, mul_comm b]
  omega

end WoodallQuarter
