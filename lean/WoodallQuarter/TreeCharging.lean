module

public import WoodallQuarter.Charging

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A]

omit [Fintype A] in
theorem parts_rev (D : Net V A) (E : Finset A) : parts D.rev E = parts D E := by
  have he : block D.rev E = block D E := by
    ext x y
    rw [mem_block,mem_block]
    exact ⟨fun h U hu => h U fun e he => (hu e he).symm,
      fun h U hu => h U fun e he => (hu e he).symm⟩
  unfold parts
  rw [he]

theorem eligible_rev (D : Net V A) (o : V) (Q : Finset V) :
    Eligible D.rev o Q ↔ Eligible D o Q := by
  unfold Eligible
  rw [boundary_rev]
  have he (c : Bool) : D.rev.dir (!c) = D.dir c := by cases c <;> rfl
  have he' (c : Bool) : D.dir (!c) = D.rev.dir c := by cases c <;> rfl
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,h⟩
    exact ⟨!c, by rw [he']; exact h⟩
  · rintro ⟨c,h⟩
    exact ⟨!c, by rw [he]; exact h⟩

def owed (D : Net V A) (w : A → ℕ) (o : V) (b n : ℕ) : Finset (Finset V) :=
  (parts D (light w n)).filter fun Q =>
    (outEdges D Q).card = 2 ∧ (outEdges D.rev Q).card = 1 ∧ ¬Skip D o b (n,Q)

theorem charge_levels [Nonempty I] [Nonempty A] {D : Net V A} {w : A → ℕ} {o : V}
    {t b : ℕ} {F : Finset I} {R : I → Finset V} (h : Clean D o F R)
    (hc : EdgeConn D 3) (hl : Lower D t) (hw : ∀ e, load D F R e ≤ w e) (M : ℕ) :
    t * F.card + (∑ n ∈ range M, (owed D w o b n).card) ≤ (∑ e, w e) + b * F.card := by
  let S := ((range M) ×ˢ (univ : Finset (Finset V))).filter fun q => q.2 ∈ owed D w o b q.1
  have hS : ∀ q ∈ S, RedEvent D w q ∧ ¬Skip D o b q := by
    intro q hq
    obtain ⟨ha,hb,hd,he⟩ := mem_filter.mp (mem_filter.mp hq).2
    exact ⟨⟨ha,hb,hd⟩,he⟩
  have he : S.card = ∑ n ∈ range M, (owed D w o b n).card := by
    calc
      _ = ∑ q ∈ (range M) ×ˢ (univ : Finset (Finset V)),
          if q.2 ∈ owed D w o b q.1 then 1 else 0 := by simp [S]
      _ = _ := by
        rw [sum_product]
        exact sum_congr rfl fun _ _ => by
          dsimp only
          rw [sum_boole,Nat.cast_id,filter_mem_eq_of_subset (subset_univ _)]
  rw [← he]
  exact charge h hc hl hw S hS

theorem endpoints (D : Net V A) (w : A → ℕ) (n : ℕ) :
    ∑ Q ∈ parts D (light w n), (boundary D Q).card ≤ 2 * (heavy w n univ).card := by
  let P := parts D (light w n)
  have he (e : A) (_ : e ∈ (univ : Finset A)) :
      (P.filter fun Q => e ∈ boundary D Q).card ≤ if n < w e then 2 else 0 := by
    split
    · have hs : (P.filter fun Q => e ∈ boundary D Q) ⊆
          {block D (light w n) (D.tail e), block D (light w n) (D.head e)} := by
        intro Q hq
        obtain ⟨hp,hb⟩ := mem_filter.mp hq
        have h := mem_boundary.mp hb
        rw [mem_insert,mem_singleton]
        by_cases ht : D.tail e ∈ Q
        · exact .inl (part_eq hp ht).symm
        have hh : D.head e ∈ Q := by unfold Cross at h; tauto
        exact .inr (part_eq hp hh).symm
      have h2 : ({block D (light w n) (D.tail e), block D (light w n) (D.head e)} :
          Finset (Finset V)).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      exact (card_le_card hs).trans h2
    · rename_i h
      apply le_of_eq
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun Q hq => ?_
      obtain ⟨hp,hb⟩ := mem_filter.mp hq
      exact mem_boundary.mp hb (part_closed hp _ (mem_filter.mpr ⟨mem_univ _,le_of_not_gt h⟩))
  calc
    _ = ∑ Q ∈ P, ∑ e : A, if e ∈ boundary D Q then 1 else 0 := by
      apply sum_congr rfl
      intro Q _
      rw [sum_boole,Nat.cast_id,filter_mem_eq_of_subset (subset_univ _)]
    _ = ∑ e : A, (P.filter fun Q => e ∈ boundary D Q).card := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id]
    _ ≤ _ := (sum_le_sum he).trans (by
      have h' : (∑ e : A, if n < w e then 2 else 0 : ℕ) =
          2 * (∑ e : A, if n < w e then 1 else 0 : ℕ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by split <;> simp
      rw [h']
      simp [heavy])

theorem threshold {D : Net V A} {o : V} {t b : ℕ} (hc : EdgeConn D 3) (hl : Lower D t)
    (ht : 4 ≤ t) (hn : b = 0 → ¬Five D o) (w : A → ℕ) (T : Finset A) (n : ℕ)
    (ha : (heavy w n T).card + 1 ≤ (parts D (light w n)).card)
    (hm : ∃ e, n < w e) :
    4 * (heavy w n T).card + (if b = 0 ∧ n ≠ 0 then 0 else 2) ≤
      2 * (heavy w n univ).card + (owed D w o b n).card + (owed D.rev w o b n).card := by
  let P := parts D (light w n)
  by_cases hu : univ ∈ P
  · have he : P.card ≤ 1 := by
      apply card_le_one_iff_subset_singleton.mpr
      refine ⟨univ, fun Q hq => mem_singleton.mpr ?_⟩
      obtain ⟨x,hx⟩ := part_ne hq
      exact (part_eq hq hx).symm.trans (part_eq hu (mem_univ _))
    obtain ⟨e,he'⟩ := hm
    have hp : 0 < (heavy w n univ).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he'⟩⟩
    change (heavy w n T).card + 1 ≤ P.card at ha
    have hi : (if b = 0 ∧ n ≠ 0 then 0 else 2) ≤ 2 := by split <;> omega
    omega
  let J := P.filter fun Q => Skip D o b (n,Q)
  have hj : J.card + (if b = 0 ∧ n ≠ 0 then 0 else 2) ≤ 4 := by
    split
    · rename_i h
      by_contra! h'
      refine hn h.1 ⟨J, by omega, fun _ hq => (mem_filter.mp hq).2.2.2, ?_⟩
      intro Q hq U hu' hne
      refine disjoint_left.mpr fun x hx hy => hne ?_
      exact (part_eq (mem_filter.mp hq).1 hx).symm.trans (part_eq (mem_filter.mp hu').1 hy)
    · rename_i h
      have hz : J = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Q hq
        have a := (mem_filter.mp hq).2
        exact h ⟨a.1, a.2.1.ne'⟩
      simp [hz]
  let R := owed D w o b n
  let B := owed D.rev w o b n
  have a (Q) (hq : Q ∈ P) : 4 ≤ (boundary D Q).card +
      (if Q ∈ R then 1 else 0) + (if Q ∈ B then 1 else 0) + (if Q ∈ J then 1 else 0) := by
    have h3 := hc Q ⟨part_ne hq,fun he => hu (he ▸ hq)⟩
    by_cases h4 : 4 ≤ (boundary D Q).card
    · omega
    obtain ⟨h₁,h₂⟩ := split_small hl (Q := Q) (by omega) (by omega)
    have hd := boundary_size D Q
    by_cases hs : Skip D o b (n,Q)
    · rw [ite_eq_left (show Q ∈ J from mem_filter.mpr ⟨hq,hs⟩)]
      omega
    by_cases he : (outEdges D Q).card = 2
    · have hr : Q ∈ R := mem_filter.mpr ⟨hq,he,by omega,hs⟩
      rw [ite_eq_left hr]
      omega
    have hb : Q ∈ B := by
      have hq' : Q ∈ parts D.rev (light w n) := by rw [parts_rev]; exact hq
      have hs' : ¬Skip D.rev o b (n,Q) := by simpa only [Skip,eligible_rev] using hs
      have hh : (outEdges D Q).card = 1 := by omega
      exact mem_filter.mpr ⟨hq',by omega,hh,hs'⟩
    rw [ite_eq_left hb]
    omega
  have sum := sum_le_sum a
  have eq (X : Finset (Finset V)) (hx : X ⊆ P) : P.filter (· ∈ X) = X := by
    ext Q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hx h))
  have sub : B ⊆ P := by unfold B owed; rw [parts_rev]; exact filter_subset _ _
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, Nat.cast_id,
    eq R (filter_subset _ _),eq B sub,eq J (filter_subset _ _)] at sum
  have e := endpoints D w n
  dsimp only [P,R,B] at sum
  omega

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem layers (w : A → ℕ) (M : ℕ) (hm : ∀ e, w e ≤ M) (T : Finset A) :
    (∑ n ∈ range M, (heavy w n T).card) = ∑ e ∈ T, w e := by
  calc
    _ = ∑ n ∈ range M, ∑ e ∈ T, if n < w e then 1 else 0 := by simp [heavy]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      have he : (range M).filter (fun n => n < w e) = range (w e) := by
        ext n
        simp only [mem_filter,mem_range]
        exact and_iff_right_of_imp fun h => h.trans_le (hm e)
      rw [sum_boole, he, card_range, Nat.cast_id]

theorem tree_estimate [DecidableEq A] [Nonempty I] [Nonempty A] {D : Net V A} {o : V} {t b : ℕ}
    (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t) (hn : b = 0 → ¬Five D o)
    {F G : Finset I} {R B : I → Finset V} (hr : Clean D o F R) (hb : Clean D.rev o G B)
    (w : A → ℕ) (hw : ∀ e, load D F R e ≤ w e) (hw' : ∀ e, load D.rev G B e ≤ w e)
    (hpos : ∃ e, 0 < w e) :
    ∃ T, Tree D T ∧ t * (F.card + G.card) + 2 +
      (if b = 0 then 0 else 2 * ((univ.image w).max' (univ_nonempty.image w) - 1)) ≤
      4 * (∑ e ∈ univ \ T, w e) + b * (F.card + G.card) := by
  classical
  let M := (univ.image w).max' (univ_nonempty.image w)
  have hm (e) : w e ≤ M := le_max' _ _ (mem_image_of_mem w (mem_univ e))
  obtain ⟨j,_,hj⟩ := mem_image.mp (max'_mem _ (univ_nonempty.image w))
  have hj' : w j = M := hj
  obtain ⟨e, he⟩ := hpos
  have hp : 0 < M := he.trans_le (hm e)
  obtain ⟨T, hT, ha⟩ := cheap_tree hc w o
  have hsum := sum_le_sum (s := range M) (fun n h => threshold hc hl ht hn w T n (ha n)
    ⟨j, by rw [hj']; exact mem_range.mp h⟩)
  simp only [sum_add_distrib, ← mul_sum, layers w M hm] at hsum
  have heq : (∑ n ∈ range M, if b = 0 ∧ n ≠ 0 then 0 else 2 : ℕ) =
      2 + (if b = 0 then 0 else 2 * (M - 1)) := by
    by_cases hz : b = 0
    · rw [show (fun n : ℕ => (if b = 0 ∧ n ≠ 0 then 0 else 2 : ℕ)) =
          (fun n => if n = 0 then 2 else 0) by funext n; by_cases h : n = 0 <;> simp [hz,h]]
      rw [sum_ite_eq' _ 0 (fun _ => (2 : ℕ)),ite_eq_left (mem_range.mpr hp),ite_eq_left hz,add_zero]
    simp only [hz, false_and, ite_false, sum_const, nsmul_eq_mul, card_range, Nat.cast_id]
    have hM : M - 1 + 1 = M := Nat.sub_add_cancel hp
    nth_rw 1 [← hM]
    ring
  have h₁ := charge_levels (b := b) hr hc hl hw M
  have h₂ := charge_levels (b := b) hb (conn_dir hc false) (lower_rev hl) hw' M
  have h₃ := sum_sdiff (subset_univ T) (f := w)
  refine ⟨T,hT,?_⟩
  rw [mul_add, mul_add b]
  change t * F.card + t * G.card + 2 + (if b = 0 then 0 else 2 * (M-1)) ≤ _
  omega

end WoodallQuarter
