module

public import WoodallQuarter.TreeCharging

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

def Reserve (D : Net V A) (o : V) (s : ℕ) (p : A → ℝ) (a : Bool → A → ℝ) : Prop :=
  p ∈ TreePoly D ∧ (∀ c e, 0 ≤ a c e) ∧ (∀ e, a true e + a false e = 1 - p e) ∧
    ∀ c U, Row (D.dir c) o U → (s : ℝ) / 4 < ∑ e ∈ outEdges (D.dir c) U, a c e

abbrev Plan (D : Net V A) := {z : Finset A × (A → Bool) // Tree D z.1}

def ticket (D : Net V A) (s : ℕ) (c : Bool) (U : Finset V) (z : Plan D) : ℤ :=
  4 * (((outEdges (D.dir c) U).filter fun e => e ∉ z.1.1 ∧ z.1.2 e = c).card : ℤ) - s

omit [Fintype V] in
theorem income [Fintype I] (D : Net V A) (T : Finset A) (col : A → Bool)
    (d : I → Bool) (R : I → Finset V) :
    let F := univ.filter fun i => d i = true
    let G := univ.filter fun i => d i = false
    (∑ i, ((outEdges (D.dir (d i)) (R i)).filter fun e => e ∉ T ∧ col e = d i).card) =
      ∑ e ∈ univ \ T, if col e then load D F R e else load D.rev G R e := by
  intro F G
  let pay := fun (i : I) (e : A) => e ∈ outEdges (D.dir (d i)) (R i) ∧ col e = d i
  calc
    _ = ∑ i, ∑ e ∈ univ \ T, if pay i e then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_boole,Nat.cast_id]
      apply congrArg card
      ext e
      simp only [mem_filter,mem_sdiff,mem_univ,pay]
      tauto
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_boole,Nat.cast_id]
      by_cases he : col e = true
      · simp only [he, ite_true, load]
        apply congrArg card
        ext i
        cases hd : d i <;> simp [pay, F, he, hd, Net.dir]
      · have hf : col e = false := Bool.eq_false_iff.mpr he
        simp only [he, load]
        apply congrArg card
        ext i
        cases hd : d i <;> simp [pay, G, hf, hd, Net.dir, Net.rev]

theorem wins [Fintype I] [Nonempty I] (D : Net V A) (o : V) {t b : ℕ}
    (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t) (hb : b ≤ 1) (hn : b = 0 → ¬Five D o)
    (d : I → Bool) (R : I → Finset V) (hr : ∀ i, Row (D.dir (d i)) o (R i)) :
    ∃ z : Plan D, (0 < ∑ i, ticket D (t-b) (d i) (R i) z) ∧
      ∀ e c, b = 1 → 2 * (∑ i, if d i = c ∧ e ∈ outEdges (D.dir (d i)) (R i)
        then (1 : ℤ) else 0) ≤ ∑ i, ticket D (t-b) (d i) (R i) z := by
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
  obtain ⟨T,hT,he⟩ := tree_estimate hc hl ht hn hx hy w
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
  have hh : (t-b) * Fintype.card I < 4 * (∑ e ∈ univ \ T, w e) := by
    have hh' := Nat.mul_le_mul_right (Fintype.card I) (show b ≤ t by omega)
    rw [Nat.sub_mul]
    omega
  have htot : (∑ i, ticket D (t-b) (d i) (R i) z) =
      4 * ((∑ e ∈ univ \ T, w e : ℕ) : ℤ) - ((t-b : ℕ) : ℤ) * Fintype.card I := by
    unfold ticket
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm (Fintype.card I : ℤ)]
    rw [← hi]
  rw [htot]
  refine ⟨sub_pos.mpr (by exact_mod_cast hh),fun e c hb' => ?_⟩
  rw [sum_boole]
  let J := univ.filter fun i => d i = c ∧ e ∈ outEdges (D.dir (d i)) (R i)
  have hJ : J.card ≤ w e := by
    cases c
    · apply le_trans _ (le_max_right _ _)
      apply card_le_card
      intro i h
      obtain ⟨_, hd', hx'⟩ := mem_filter.mp h
      rw [hd'] at hx'
      simp only [mem_filter, G, mem_univ, true_and]
      exact ⟨hd', hx'⟩
    · apply le_trans _ (le_max_left _ _)
      apply card_le_card
      intro i h
      obtain ⟨_, hd', hx'⟩ := mem_filter.mp h
      rw [hd'] at hx'
      simp only [mem_filter, F, mem_univ, true_and]
      exact ⟨hd', hx'⟩
  have hm := le_max' (univ.image w) (w e) (mem_image_of_mem w (mem_univ e))
  have le : 2 * J.card + (t-b) * Fintype.card I ≤ 4 * (∑ e ∈ univ \ T, w e) := by
    subst b
    rw [Nat.sub_mul,one_mul]
    simp only [one_ne_zero,ite_false,one_mul] at he
    have := Nat.mul_le_mul_right (Fintype.card I) (show 1 ≤ t by omega)
    omega
  apply le_sub_iff_add_le.mpr
  exact_mod_cast le

theorem fractional {D : Net V A} {o : V} {t b : ℕ}
    (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t) (hb : b ≤ 1) (hn : b = 0 → ¬Five D o)
    (hd : ∃ U, IsDicut D U) : ∃ p a, Reserve D o (t-b) p a := by
  classical
  let L := ((univ : Finset (Bool × Finset V)).filter fun z => Row (D.dir z.1) o z.2)
  let g := fun z : Bool × Finset V => ticket D (t-b) z.1 z.2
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
    obtain ⟨s,hs⟩ := wins D o hc hl ht hb hn (fun j => (f j).1) (fun j => (f j).2)
      (fun j => (mem_filter.mp (hf j)).2)
    exact ⟨s,by simp_rw [← he]; exact hs.1⟩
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
        4 * (∑ z, coeff z * h z) - ((t-b : ℕ) : ℝ) := by
      calc
        _ = ∑ z, (4 * (coeff z * h z) - coeff z * ((t-b : ℕ) : ℝ)) := by
          apply sum_congr rfl
          intro z _
          dsimp only [g,ticket,h,E]
          push_cast
          ring
        _ = _ := by rw [sum_sub_distrib,← mul_sum,← sum_mul,hs,one_mul]
    linarith

end WoodallQuarter
