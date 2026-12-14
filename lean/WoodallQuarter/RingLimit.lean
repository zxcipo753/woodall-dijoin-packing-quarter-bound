module

public import WoodallQuarter.RingCuts

@[expose] public section

noncomputable section

set_option maxHeartbeats 3200000

open Finset
open scoped Classical

namespace WoodallQuarter.RingGraph

open WoodallQuarter.Dual

variable {n q r m : ℕ}

def links (n q r m : ℕ) : Finset (Edge n q r m) :=
  univ.image Sum.inr

def sectionAt (i : Fin (n+1)) (c : Bool) (k : Fin (2*m+1)) : Finset (Vtx n q m) :=
  univ.filter fun v => v.1 = i ∧ (level v ≤ k.val ↔ c = true)

theorem next_inj : Function.Injective (nextBlock (n := n)) := by
  intro i j h
  have he := congrArg Fin.val h
  apply Fin.ext
  unfold nextBlock at he
  split_ifs at he <;> (dsimp at he; omega)

variable [NeZero q]

theorem section_row {o : Vtx n q m} {i : Fin (n+1)} (hi : i ≠ o.1)
    (c : Bool) (k : Fin (2*m+1)) : Row ((graph n q r m).dir c) o (sectionAt i c k) := by
  refine ⟨?_,fun ho => hi (mem_filter.mp ho).2.1.symm,?_⟩
  · cases c
    · exact ⟨snk i,mem_filter.mpr ⟨mem_univ _,rfl,iff_of_false (Nat.not_le.mpr k.isLt) (by decide)⟩⟩
    exact ⟨src i,mem_filter.mpr ⟨mem_univ _,rfl,iff_of_true (Nat.zero_le _) rfl⟩⟩
  intro a
  rcases a with e|⟨j,b⟩
  · obtain ⟨ht,hh,la,lb⟩ := internal e
    cases c
    · change (graph n q r m).tail (.inl e) ∈ sectionAt i false k →
        (graph n q r m).head (.inl e) ∈ sectionAt i false k
      intro h
      obtain ⟨_,ho,he⟩ := mem_filter.mp h
      rw [ht] at ho
      rw [la] at he
      refine mem_filter.mpr ⟨mem_univ _,hh.trans ho,?_⟩
      rw [lb]
      exact ⟨fun z => he.mp (Nat.le_of_succ_le z),fun z => (Bool.false_ne_true z).elim⟩
    change (graph n q r m).head (.inl e) ∈ sectionAt i true k →
      (graph n q r m).tail (.inl e) ∈ sectionAt i true k
    intro h
    obtain ⟨_,ho,he⟩ := mem_filter.mp h
    rw [hh] at ho
    rw [lb] at he
    refine mem_filter.mpr ⟨mem_univ _,ht.trans ho,?_⟩
    rw [la]
    exact ⟨fun _ => rfl,fun z => Nat.le_of_succ_le (he.mpr z)⟩
  cases c
  · intro h
    change src j ∈ sectionAt i false k at h
    exact (Bool.false_ne_true ((mem_filter.mp h).2.2.mp (Nat.zero_le _))).elim
  intro h
  change snk (nextBlock j) ∈ sectionAt i true k at h
  exact (Nat.not_le.mpr k.isLt ((mem_filter.mp h).2.2.mpr rfl)).elim

theorem at_stage (e : StepArc n q r m ⊕ Extra n q r m) (i : Fin (n+1))
    (c : Bool) (k : Fin (2*m+1))
    (h : Sum.inl e ∈ outEdges ((graph n q r m).dir c) (sectionAt i c k)) : stage e = k.val := by
  obtain ⟨_,_,la,lb⟩ := internal e
  obtain ⟨hu,hv⟩ := mem_out.mp h
  have hn : ¬((graph n q r m).tail (.inl e) ∈ sectionAt i c k ↔
      (graph n q r m).head (.inl e) ∈ sectionAt i c k) := by
    cases c
    · exact fun he => hv (he.mpr hu)
    exact fun he => hv (he.mp hu)
  obtain ⟨ht,hh,_⟩ := internal e
  simp only [sectionAt,mem_filter,mem_univ,true_and,ht,hh,la,lb] at hn
  by_contra he
  have heq : stage e ≤ k.val ↔ stage e + 1 ≤ k.val := by omega
  exact hn (and_congr Iff.rfl (iff_congr heq Iff.rfl))

-- All blocks are counted for the upper estimate on internal edges.
-- An omitted block can only make the estimate smaller.
def price (n q r m : ℕ) (e : Edge n q r m) : ℝ :=
  1 + if e ∈ links n q r m then 2*(m : ℝ) else 0

theorem price_bound (o : Vtx n q m) (c : Bool) (a : Edge n q r m) :
    (∑ k : Fin (2*m+1), ∑ i ∈ univ.erase o.1,
      if a ∈ outEdges ((graph n q r m).dir c) (sectionAt i c k) then (1 : ℝ) else 0) ≤
      price n q r m a := by
  let E := fun (k : Fin (2*m+1)) i => outEdges ((graph n q r m).dir c) (sectionAt i c k)
  let F := univ.erase o.1
  have cap (k : Fin (2*m+1)) :
      (∑ i ∈ F, if a ∈ E k i then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_boole]
    have he : (F.filter fun i => a ∈ E k i).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have h₁ := (mem_filter.mp (mem_out.mp (mem_filter.mp hi).2).1).2.1
      have h₂ := (mem_filter.mp (mem_out.mp (mem_filter.mp hj).2).1).2.1
      exact h₁.symm.trans h₂
    exact_mod_cast he
  rcases a with e|b
  · have bound (k : Fin (2*m+1)) (_ : k ∈ univ) :
        (∑ i ∈ F, if Sum.inl e ∈ E k i then (1 : ℝ) else 0) ≤
          if stage e = k.val then 1 else 0 := by
      split
      · exact cap k
      rename_i hn
      apply le_of_eq
      apply sum_eq_zero
      exact fun i _ => ite_eq_right fun h => hn (at_stage e i c k h)
    apply (sum_le_sum bound).trans
    rw [sum_boole]
    have small : (univ.filter fun k : Fin (2*m+1) => stage e = k.val).card ≤ 1 :=
      card_le_one.mpr fun _ ha _ hb => Fin.ext ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    simp [price,links]
    exact_mod_cast small
  have bound := sum_le_sum (s := univ) (fun k _ => cap k)
  apply bound.trans
  simp [price,links,nsmul_eq_mul]
  linarith

theorem row_sum (o : Vtx n q m) (y : Bool → Edge n q r m → ℝ)
    (hy : y ∈ domain (graph n q r m)) (h : ℝ)
    (hr : ∀ i : Index (graph n q r m) o, h ≤ value y i) (c : Bool) :
    (2*(m : ℝ)+1)*n*h ≤ ∑ e, price n q r m e * y c e := by
  let F := univ.erase o.1
  let E := fun (k : Fin (2*m+1)) i => outEdges ((graph n q r m).dir c) (sectionAt i c k)
  have hf : F.card = n := by simp [F]
  have low (k : Fin (2*m+1)) (_ : k ∈ univ) : (n : ℝ)*h ≤
      ∑ e, (∑ i ∈ F, if e ∈ E k i then (1 : ℝ) else 0) * y c e := by
    simp_rw [sum_mul]
    rw [sum_comm]
    have he : (n : ℝ)*h = ∑ _i ∈ F, h := by rw [sum_const,hf,nsmul_eq_mul]
    rw [he]
    refine sum_le_sum fun i hi => ?_
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_of_subset (subset_univ _)]
    exact hr ⟨(c,sectionAt i c k),section_row (mem_erase.mp hi).1 c k⟩
  have bound := sum_le_sum low
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at bound
  push_cast at bound
  rw [mul_assoc]
  apply bound.trans
  refine sum_le_sum fun e _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (price_bound o c e) (hy.1.1 c e)

theorem projected {T : Finset (Edge n q r m)} (ht : Tree (graph n q r m) T) :
    n ≤ (T ∩ links n q r m).card := by
  let D := graph n q r m
  let L := links n q r m
  let P : Net (Fin (n+1)) (Edge n q r m) := ⟨fun e => (D.tail e).1,fun e => (D.head e).1⟩
  have span : Spans P (T ∩ L) := by
    intro i j W hw
    let U := univ.filter fun v : Vtx n q m => v.1 ∈ W
    have hu : ClosedOn D T U := by
      intro e he
      simp only [U,mem_filter,mem_univ,true_and]
      rcases e with a|b
      · change ((graph n q r m).tail (.inl a)).1 ∈ W ↔ ((graph n q r m).head (.inl a)).1 ∈ W
        rw [(internal a).1,(internal a).2.1]
      exact hw _ (mem_inter.mpr ⟨he,mem_image_of_mem Sum.inr (mem_univ b)⟩)
    simpa only [U,mem_filter,mem_univ,true_and,src] using ht.1 (src i) (src j) U hu
  have := spanning_size span 0
  rw [Fintype.card_fin] at this
  exact Nat.le_of_succ_le_succ this

theorem available (y : Bool → Edge n q r m → ℝ) (hy : y ∈ domain (graph n q r m))
    (hr : r ≤ q) :
    (∑ e, price n q r m e * (y true e + y false e)) ≤
      ((n : ℝ)+1)*((q : ℝ)+r)*((m : ℝ)+1)+1+2*m*((n : ℝ)+2) := by
  let D := graph n q r m
  let L := links n q r m
  let z := residual y
  have hz : z ∈ TreePoly D := hy.2
  obtain ⟨T,hT,hm⟩ := min_tree hz (fun _ => 1)
  simp only [one_mul,sum_boole,filter_mem_eq_of_subset (subset_univ T)] at hm
  have hs := spanning_size (mem_trees.mp hT).1 (src 0)
  have hv : Fintype.card (Vtx n q m) = (n+1)*(2+q*(2*m)) := by simp [Vtx]
  have ha : Fintype.card (Edge n q r m) =
      (n+1)*((q+r)*(2*m+1))+(n+1)*((q-r)*m)+(n+1)*2 := by
    simp [Edge,StepArc,Extra,Track,Link]
  rw [hv] at hs
  have hs' : ((n : ℝ)+1)*(2+q*(2*(m : ℝ))) ≤ T.card + (1 : ℝ) := by exact_mod_cast hs
  have total : (∑ e, (y true e + y false e)) ≤ ((n : ℝ)+1)*((q : ℝ)+r)*((m : ℝ)+1)+1 := by
    change (T.card : ℝ) ≤ ∑ e, (1 - (y true e + y false e)) at hm
    rw [sum_sub_distrib,sum_const,card_univ,ha,nsmul_eq_mul,mul_one] at hm
    push_cast [Nat.cast_sub hr] at hm
    linarith only [hs',hm]
  obtain ⟨K,hK,hb⟩ := min_tree hz (fun e => if e ∈ L then 1 else 0)
  have hc : L.card = (n+1)*2 := by
    unfold L links
    rw [card_image_of_injective _ Sum.inr_injective]
    simp [Link]
  have hp := projected (mem_trees.mp hK)
  have eq : (L.filter fun e => e ∈ K) = K ∩ L := by ext; simp [and_comm]
  simp only [ite_mul,one_mul,zero_mul] at hb
  rw [← sum_filter,filter_mem_eq_of_subset (subset_univ L),sum_boole,eq,
    ← sum_filter,filter_mem_eq_of_subset (subset_univ L)] at hb
  have cap : (∑ e ∈ L, (y true e + y false e)) ≤ (n : ℝ)+2 := by
    have hp' : (n : ℝ) ≤ (K ∩ L).card := by exact_mod_cast hp
    change ((K ∩ L).card : ℝ) ≤ ∑ e ∈ L, (1 - (y true e + y false e)) at hb
    rw [sum_sub_distrib,sum_const,hc,nsmul_eq_mul,mul_one] at hb
    push_cast at hb
    linarith only [hp',hb]
  unfold price
  simp only [add_mul,one_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_of_subset (subset_univ L),← mul_sum]
  have hmul : 2 * (m : ℝ) * ∑ e ∈ L, (y true e + y false e) ≤ 2 * (m : ℝ) * ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left cap (by positivity)
  linarith only [total,hmul]

theorem simultaneous {N : ℕ} (hn : 0 < N) (hr : 0 < r) (ht : q = r ∨ q = r+1)
    (ε : ℝ) (hN : ((q : ℝ)+r+2) < (N : ℝ)*ε)
    (o : Vtx N q N) :
    ∃ h : ℝ, ((q+r+2 : ℕ) : ℝ)/4 < h ∧ h < ((q+r+2 : ℕ) : ℝ)/4 + ε ∧
      (∃ y ∈ domain (graph N q r N), ∀ i : Index (graph N q r N) o, h ≤ value y i) ∧
      ∀ y ∈ domain (graph N q r N), ∃ i : Index (graph N q r N) o, value y i ≤ h := by
  have hc := (connected N q r N hr ht).1
  obtain ⟨hl,U,hu,_⟩ := minimum N q r N
  have hd : 4 ≤ q+r+2 := by omega
  obtain ⟨h,y,_,_,hy,hw,_,_,_,_,_,best⟩ := duality_uncrossing hd hl ⟨U,hu⟩ hc o
  refine ⟨h,?_,?_,⟨y,hy,hw⟩,best⟩
  · obtain ⟨p,x,hx⟩ := fractional hc hl hd (o := o) (b := 0) (by decide)
      (fun _ => no_five hr o) ⟨U,hu⟩
    obtain ⟨j,hj⟩ := best x (in_domain hx)
    exact lt_of_lt_of_le (hx.2.2.2 j.val.1 j.val.2 j.property) hj
  have cap := available y hy (by omega)
  have rows := add_le_add (row_sum o y hy h hw true) (row_sum o y hy h hw false)
  have eq : (∑ e, price N q r N e * y true e) + (∑ e, price N q r N e * y false e) =
      ∑ e, price N q r N e * (y true e + y false e) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm
  have both := (rows.trans_eq eq).trans cap
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  push_cast
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(2*(N : ℝ)+1)*N by positivity)
  have aux := mul_lt_mul_of_pos_left hN (show 0 < 4*(N : ℝ)+2 by positivity)
  have pos : 0 ≤ (q : ℝ)+r+2 := by positivity
  linarith only [both,aux,pos,mul_nonneg hn'.le pos]

end WoodallQuarter.RingGraph
