module

public import WoodallQuarter.StrictMarks

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter.Strict

variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A]

theorem eligibleAt_rev (D : Net V A) (o : V) (t : ℕ) (Q : Finset V) :
    EligibleAt D.rev o t Q ↔ EligibleAt D o t Q := by
  unfold EligibleAt
  rw [boundary_rev]
  have he (c : Bool) : D.rev.dir (!c) = D.dir c := by cases c <;> rfl
  have he' (c : Bool) : D.dir (!c) = D.rev.dir c := by cases c <;> rfl
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,h⟩
    exact ⟨!c, by rw [he']; exact h⟩
  · rintro ⟨c,h⟩
    exact ⟨!c, by rw [he]; exact h⟩

def debt (D : Net V A) (w : A → ℕ) (o : V) (t n : ℕ) : Finset (Finset V) :=
  (parts D (light w n)).filter fun Q =>
    (outEdges D Q).card = 2 ∧ (outEdges D.rev Q).card = 1 ∧ ¬exempt D o t (n,Q)

theorem strict_levels [Nonempty I] [Nonempty A] {D : Net V A} {w : A → ℕ} {o : V}
    {t : ℕ} {F : Finset I} {R : I → Finset V} (h : Clean D o F R)
    (hc : EdgeConn D 3) (hl : Lower D t) (hw : ∀ e, load D F R e ≤ w e) (M : ℕ) :
    t * F.card + (∑ n ∈ range M, (debt D w o t n).card) ≤ (∑ e, w e) := by
  let S := ((range M) ×ˢ (univ : Finset (Finset V))).filter fun q => q.2 ∈ debt D w o t q.1
  have hS : ∀ q ∈ S, RedEvent D w q ∧ ¬exempt D o t q := by
    intro q hq
    obtain ⟨ha,hb,hd,he⟩ := mem_filter.mp (mem_filter.mp hq).2
    exact ⟨⟨ha,hb,hd⟩,he⟩
  have he : S.card = ∑ n ∈ range M, (debt D w o t n).card := by
    calc
      _ = ∑ q ∈ (range M) ×ˢ (univ : Finset (Finset V)),
          if q.2 ∈ debt D w o t q.1 then 1 else 0 := by simp [S]
      _ = _ := by
        rw [sum_product]
        exact sum_congr rfl fun _ _ => by
          dsimp only
          rw [sum_boole,Nat.cast_id,filter_mem_eq_of_subset (subset_univ _)]
  rw [← he]
  exact strict_charge h hc hl hw S hS

theorem strict_threshold {D : Net V A} {o : V} {t : ℕ} (hc : EdgeConn D 3) (hl : Lower D t)
    (ht : 4 ≤ t) (hn : ¬FiveAt D o t) (w : A → ℕ) (T : Finset A) (n : ℕ)
    (ha : (heavy w n T).card + 1 ≤ (parts D (light w n)).card)
    (hm : ∃ e, n < w e) :
    4 * (heavy w n T).card + (if n ≠ 0 then 0 else 2) ≤
      2 * (heavy w n univ).card + (debt D w o t n).card + (debt D.rev w o t n).card := by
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
    have hi : (if n ≠ 0 then 0 else 2) ≤ 2 := by split <;> omega
    omega
  let J := P.filter fun Q => exempt D o t (n,Q)
  have hj : J.card + (if n ≠ 0 then 0 else 2) ≤ 4 := by
    split
    · by_contra! h'
      refine hn ⟨J, by omega, fun _ hq => (mem_filter.mp hq).2.2, ?_⟩
      intro Q hq U hu' hne
      refine disjoint_left.mpr fun x hx hy => hne ?_
      exact (part_eq (mem_filter.mp hq).1 hx).symm.trans (part_eq (mem_filter.mp hu').1 hy)
    · rename_i h
      have hz : J = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Q hq
        have a := (mem_filter.mp hq).2
        exact h a.1.ne'
      simp [hz]
  let R := debt D w o t n
  let B := debt D.rev w o t n
  have a (Q) (hq : Q ∈ P) : 4 ≤ (boundary D Q).card +
      (if Q ∈ R then 1 else 0) + (if Q ∈ B then 1 else 0) + (if Q ∈ J then 1 else 0) := by
    have h3 := hc Q ⟨part_ne hq,fun he => hu (he ▸ hq)⟩
    by_cases h4 : 4 ≤ (boundary D Q).card
    · omega
    obtain ⟨h₁,h₂⟩ := split_small hl (Q := Q) (by omega) (by omega)
    have hd := boundary_size D Q
    by_cases hs : exempt D o t (n,Q)
    · rw [ite_eq_left (show Q ∈ J from mem_filter.mpr ⟨hq,hs⟩)]
      omega
    by_cases he : (outEdges D Q).card = 2
    · have hr : Q ∈ R := mem_filter.mpr ⟨hq,he,by omega,hs⟩
      rw [ite_eq_left hr]
      omega
    have hb : Q ∈ B := by
      have hq' : Q ∈ parts D.rev (light w n) := by rw [parts_rev]; exact hq
      have hs' : ¬exempt D.rev o t (n,Q) := by simpa only [exempt,eligibleAt_rev] using hs
      have hh : (outEdges D Q).card = 1 := by omega
      exact mem_filter.mpr ⟨hq',by omega,hh,hs'⟩
    rw [ite_eq_left hb]
    omega
  have sum := sum_le_sum a
  have eq (X : Finset (Finset V)) (hx : X ⊆ P) : P.filter (· ∈ X) = X := by
    ext Q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hx h))
  have sub : B ⊆ P := by unfold B debt; rw [parts_rev]; exact filter_subset _ _
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, Nat.cast_id,
    eq R (filter_subset _ _),eq B sub,eq J (filter_subset _ _)] at sum
  have e := endpoints D w n
  dsimp only [P,R,B] at sum
  omega

theorem strict_tree [DecidableEq A] [Nonempty I] [Nonempty A] {D : Net V A} {o : V} {t : ℕ}
    (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t) (hn : ¬FiveAt D o t)
    {F G : Finset I} {R B : I → Finset V} (hr : Clean D o F R) (hb : Clean D.rev o G B)
    (w : A → ℕ) (hw : ∀ e, load D F R e ≤ w e) (hw' : ∀ e, load D.rev G B e ≤ w e)
    (hpos : ∃ e, 0 < w e) :
    ∃ T, Tree D T ∧ t * (F.card + G.card) + 2 ≤
      4 * (∑ e ∈ univ \ T, w e) := by
  classical
  let M := (univ.image w).max' (univ_nonempty.image w)
  have hm (e) : w e ≤ M := le_max' _ _ (mem_image_of_mem w (mem_univ e))
  obtain ⟨j,_,hj⟩ := mem_image.mp (max'_mem _ (univ_nonempty.image w))
  have hj' : w j = M := hj
  obtain ⟨e, he⟩ := hpos
  have hp : 0 < M := he.trans_le (hm e)
  obtain ⟨T, hT, ha⟩ := cheap_tree hc w o
  have hsum := sum_le_sum (s := range M) (fun n h => strict_threshold hc hl ht hn w T n (ha n)
    ⟨j, by rw [hj']; exact mem_range.mp h⟩)
  simp only [sum_add_distrib, ← mul_sum, layers w M hm] at hsum

  have eq : (∑ n ∈ range M, if n ≠ 0 then 0 else 2 : ℕ) = 2 := by
    rw [show (fun n : ℕ => (if n ≠ 0 then 0 else 2 : ℕ)) =
          (fun n => if n = 0 then 2 else 0) by funext n; by_cases h : n = 0 <;> simp [h]]
    rw [sum_ite_eq' _ 0 (fun _ => (2 : ℕ)),ite_eq_left (mem_range.mpr hp)]
  have h₁ := strict_levels hr hc hl hw M
  have h₂ := strict_levels hb (conn_dir hc false) (lower_rev hl) hw' M
  have h₃ := sum_sdiff (subset_univ T) (f := w)
  refine ⟨T,hT,?_⟩
  rw [mul_add]
  omega

variable [DecidableEq A]

theorem strict_wins [Fintype I] [Nonempty I] (D : Net V A) (o : V) {t : ℕ}
    (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t) (hn : ¬FiveAt D o t)
    (d : I → Bool) (R : I → Finset V) (hr : ∀ i, Row (D.dir (d i)) o (R i)) :
    ∃ z : Plan D, (0 < ∑ i, ticket D t (d i) (R i) z) := by
  classical
  let F := univ.filter fun i => d i = true
  let G := univ.filter fun i => d i = false
  have hF (i) (hi : i ∈ F) : Row D o (R i) := by
    have := hr i
    rw [(mem_filter.mp hi).2] at this
    exact this
  have hG (i) (hi : i ∈ G) : Row D.rev o (R i) := by
    have := hr i
    rw [(mem_filter.mp hi).2] at this
    exact this
  let r := load D F R
  let u := load D.rev G R
  let w := fun e => max (r e) (u e)
  have hp : ∃ e, 0 < w e := by
    let i := Classical.arbitrary I
    obtain ⟨e,he⟩ := (row_cut (hr i) (conn_dir hc _)).2.2
    refine ⟨e,?_⟩
    cases hd : d i
    · rw [hd] at he
      exact lt_of_lt_of_le (show 0 < u e from card_pos.mpr
        ⟨i, by simp only [mem_filter, G, mem_univ, true_and]; exact ⟨hd, he⟩⟩) (le_max_right _ _)
    · rw [hd] at he
      exact lt_of_lt_of_le (show 0 < r e from card_pos.mpr
        ⟨i, by simp only [mem_filter, F, mem_univ, true_and]; exact ⟨hd, he⟩⟩) (le_max_left _ _)
  let : Nonempty A := ⟨hp.choose⟩
  obtain ⟨X,hx,hx'⟩ := uncross D o F R hF
  obtain ⟨Y,hy,hy'⟩ := uncross D.rev o G R hG
  obtain ⟨T,hT,he⟩ := strict_tree hc hl ht hn hx hy w
    (fun e => (hx' e).trans (le_max_left _ _)) (fun e => (hy' e).trans (le_max_right _ _)) hp
  let col := fun e => decide (u e ≤ r e)
  let z : Plan D := ⟨(T,col),hT⟩
  refine ⟨z,?_⟩
  have hcol (e) : (if col e then r e else u e) = w e := by
    by_cases h : u e ≤ r e
    · simp [col,h,w]
    · simp [col,h,w,max_eq_right (le_of_not_ge h)]
  have hi := income D T col d R
  change (∑ i, ((outEdges (D.dir (d i)) (R i)).filter
    fun e => e ∉ T ∧ col e = d i).card) = ∑ e ∈ univ \ T, if col e then r e else u e at hi
  simp_rw [hcol] at hi
  have hc' : F.card + G.card = Fintype.card I := by
    simpa [F,G] using card_filter_add_card_filter_not (s := univ) (fun i => d i = true)
  rw [hc'] at he

  have hh : t * Fintype.card I < 4 * (∑ e ∈ univ \ T, w e) := by omega
  have htot : (∑ i, ticket D t (d i) (R i) z) =
      4 * ((∑ e ∈ univ \ T, w e : ℕ) : ℤ) - (t : ℤ) * Fintype.card I := by
    unfold ticket
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm (Fintype.card I : ℤ)]
    rw [← hi]
  rw [htot]

  exact sub_pos.mpr (by exact_mod_cast hh)

theorem strict_fractional {D : Net V A} {o : V} {t : ℕ}
    (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t) (hn : ¬FiveAt D o t)
    (hd : ∃ U, IsDicut D U) : ∃ p a, Reserve D o t p a := by
  classical
  let L := ((univ : Finset (Bool × Finset V)).filter fun z => Row (D.dir z.1) o z.2)
  let g := fun z : Bool × Finset V => ticket D t z.1 z.2
  have hne : L.Nonempty := by
    obtain ⟨U,hu⟩ := hd
    by_cases ho : o ∈ U
    · obtain ⟨e,he⟩ := hu.2.2
      refine ⟨(false,Uᶜ), mem_filter.mpr ⟨mem_univ _,⟨_, mem_compl.mpr (mem_out.mp he).2⟩,
        by simp [ho],?_⟩⟩
      intro j
      simp only [mem_compl]
      exact mt (hu.2.1 j)
    exact ⟨(true,U),mem_filter.mpr ⟨mem_univ _,hu.1.1,ho,hu.2.1⟩⟩
  have win : ∀ (J : Type) [Fintype J] [Nonempty J] (u : J → Plan D → ℤ),
      (∀ j, u j ∈ L.image g) → ∃ s, 0 < ∑ j, u j s := by
    intro J _ _ u hu
    choose f hf he using fun j => mem_image.mp (hu j)
    obtain ⟨s,hs⟩ := strict_wins D o hc hl ht hn (fun j => (f j).1) (fun j => (f j).2)
      (fun j => (mem_filter.mp (hf j)).2)
    exact ⟨s,by simp_rw [← he]; exact hs⟩
  obtain ⟨coeff,hp,hs,hw⟩ := Separation.alternative _ (hne.image g) win
  let v := fun (z : Plan D) (e : A) => if e ∈ z.1.1 then (1 : ℝ) else 0
  let p := ∑ z, coeff z • v z
  let a := fun c e => ∑ z : Plan D, if e ∉ z.1.1 ∧ z.1.2 e = c then coeff z else 0
  refine ⟨p,a,mem_convexHull_of_exists_fintype coeff v hp hs (fun z => ⟨_,z.2,rfl⟩) rfl,
    fun c e => sum_nonneg fun z _ => by split; exact hp z; exact le_rfl, fun e => ?_, ?_⟩
  · apply eq_sub_of_add_eq
    unfold p a
    rw [Finset.sum_apply,← sum_add_distrib,← sum_add_distrib,← hs]
    apply sum_congr rfl
    intro z _
    cases z.1.2 e <;> by_cases he : e ∈ z.1.1 <;> simp [v,he]
  · intro c U hu
    have hg := hw _ (mem_image_of_mem g (show (c,U) ∈ L from mem_filter.mpr ⟨mem_univ _,hu⟩))
    let E := outEdges (D.dir c) U
    let h := fun z : Plan D => ((E.filter fun e => e ∉ z.1.1 ∧ z.1.2 e = c).card : ℝ)
    have hv : (∑ e ∈ E, a c e) = ∑ z, coeff z * h z := by
      unfold a h
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
    rw [hv]
    have he : Separation.evalRows univ coeff (g (c,U)) =
        4 * (∑ z, coeff z * h z) - (t : ℝ) := by
      calc
        _ = ∑ z, (4 * (coeff z * h z) - coeff z * (t : ℝ)) := by
          apply sum_congr rfl
          intro z _
          dsimp only [g,ticket,h,E]
          push_cast
          ring
        _ = _ := by rw [sum_sub_distrib,← mul_sum,← sum_mul,hs,one_mul]
    linarith

end WoodallQuarter.Strict

namespace WoodallQuarter

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]

theorem strict_extremal {D : Net V A} {t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    (hn : ¬Packs D (t/4+1)) :
    ∃ r σ, MinimumCut (reduced D (start D r)) t ∧ Relation.ReflTransGen (Step D) (start D r) σ ∧
      EdgeConn (reduced D σ) 3 ∧ MinimumCut (reduced D σ) t ∧ ∀ o, Strict.FiveAt (reduced D σ) o t := by
  classical
  have hk : 0 < t/4+1 := by omega
  obtain ⟨r,σ,h₁,hs,hc,h₂,hmin⟩ := failing_component ht hl hk hn
  have h₃ := sharp_component (project_lower hl (point (start D r))) h₁
  refine ⟨r,σ,h₃,hs,hc,hmin h₃,fun o => ?_⟩
  by_contra hf
  obtain ⟨p,a,ha⟩ := Strict.strict_fractional hc (project_lower hl (point σ)) ht hf (dicut_of_failure hk h₂)
  obtain ⟨col,hcol⟩ := reserve_coloring ha
  exact h₂ (rooted_pairing hk hcol)

end WoodallQuarter
