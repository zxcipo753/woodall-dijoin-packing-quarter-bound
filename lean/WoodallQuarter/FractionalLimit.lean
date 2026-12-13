module

public import WoodallQuarter.DualCertificate
public import WoodallQuarter.LayeredExample

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

-- The root bit and the set of crossing tree edges determine a vertex set.
theorem spanning_size {V A : Type} [Fintype V] [DecidableEq V] {D : Net V A} {T : Finset A}
    (h : Spans D T) (r : V) : Fintype.card V ≤ T.card + 1 := by
  let f := fun U : Finset V => ((fun e : ↥T => decide (Cross D U e.val)),decide (r ∈ U))
  have inj : Function.Injective f := by
    intro U W he
    have he' : (r ∈ U ↔ r ∈ W) := by simpa [f] using congrArg Prod.snd he
    let S := univ.filter fun x => (x ∈ U ↔ x ∈ W)
    have mem (v) : v ∈ S ↔ (v ∈ U ↔ v ∈ W) := by simp [S]
    have hc : ClosedOn D T S := by
      intro e heT
      have eq : Cross D U e ↔ Cross D W e := by
        simpa [f] using congrFun (congrArg Prod.fst he) ⟨e,heT⟩
      unfold Cross at eq
      rw [mem,mem]
      tauto
    ext v
    exact (mem v).mp ((h r v S hc).mp ((mem _).mpr he'))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  simpa [Fintype.card_fun,pow_succ] using Fintype.card_le_of_injective f inj

namespace Layers

open WoodallQuarter.Dual

variable {p : ℕ}

def request (b : Bool) (j : Fin (p+1)) : Index (graph p) o := ⟨(b,shore b j),row b j⟩

theorem budget (y : Bool → Arc p → ℝ) (hy : y ∈ domain (graph p)) :
    (∑ e, (y true e + y false e)) ≤ ((p : ℝ)+1)^2 := by
  obtain ⟨T,hT,hm⟩ := min_tree (show residual y ∈ TreePoly (graph p) from hy.2) (fun _ => 1)
  simp only [one_mul,sum_boole,filter_mem_eq_of_subset (subset_univ T)] at hm
  have hs := spanning_size (mem_trees.mp hT).1 o
  have hv : Fintype.card (Vertex p) = 2+p*p+1 := by simp [Vertex]
  have ha : Fintype.card (Arc p) = p*2*(p+1)+3 := by simp [Arc,Lane]
  rw [hv] at hs
  have ht : 2 + (p : ℝ)*p + 1 ≤ T.card + (1 : ℝ) := by exact_mod_cast hs
  unfold Dual.residual at hm
  rw [sum_sub_distrib,sum_const,card_univ,ha,nsmul_eq_mul,mul_one] at hm
  push_cast at hm
  linarith

def extra (p : ℕ) : Arc p → ℝ
  | .inl _ => 0
  | .inr _ => (p : ℝ)+1

theorem total_extra (p : ℕ) : (∑ e, extra p e) = 3 * ((p : ℝ)+1) := by
  rw [Fintype.sum_sum_type]
  simp [extra]
  ring

theorem side_budget (y : Bool → Arc p → ℝ) (hy : y ∈ domain (graph p)) (b : Bool) :
    (∑ j : Fin (p+1), value y (request b j)) ≤ (∑ e, y b e) + 3 * ((p : ℝ)+1) := by
  let E := fun j : Fin (p+1) => outEdges ((graph p).dir b) (shore b j)
  change (∑ j, ∑ e ∈ E j, y b e) ≤ _
  have formula (j) : (∑ e ∈ E j, y b e) = ∑ e, if e ∈ E j then y b e else 0 := by
    rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _)]
  simp_rw [formula]
  rw [sum_comm,← total_extra p,← sum_add_distrib]
  apply sum_le_sum
  rintro (⟨l,k⟩|c) _
  · simp only [E, in_row, extra, add_zero, sum_ite_eq, mem_univ, ite_true, le_refl]
  · have le (j : Fin (p+1)) (_ : j ∈ univ) :
        (if Sum.inr c ∈ E j then y b (.inr c) else 0) ≤ 1 := by
      split
      · exact hy.1.2 b _
      exact zero_le_one
    have h := sum_le_sum le
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,
      Nat.cast_one] at h
    exact h.trans (le_add_of_nonneg_left (hy.1.1 b _))

theorem upper_bound (y : Bool → Arc p → ℝ) (hy : y ∈ domain (graph p)) (h : ℝ)
    (hr : ∀ i : Index (graph p) o, h ≤ value y i) : h ≤ ((p : ℝ)+7)/2 := by
  have lb (b) : ((p : ℝ)+1) * h ≤ (∑ e, y b e) + 3 * ((p : ℝ)+1) := by
    have he := (sum_le_sum (s := univ) (fun j _ => hr (request b j))).trans (side_budget y hy b)
    simpa [nsmul_eq_mul] using he
  have ht := budget y hy
  rw [sum_add_distrib] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ)+1 by positivity)
  linarith [lb true,lb false]

end Layers

open Layers WoodallQuarter.Dual in
theorem fractional_limit (α K : ℝ) (ha : 1/4 < α) :
    ∃ p : ℕ, 4 ≤ 2*p+1 ∧ (∀ e, (graph p).tail e ≠ (graph p).head e) ∧
      EdgeConn (graph p) 3 ∧ MinimumCut (graph p) (2*p+1) ∧
      Packs (graph p) (2*p+1) ∧ (∀ k, Packs (graph p) k → k ≤ 2*p+1) ∧
      ∃ h : ℝ, h < α * ((2*p+1 : ℕ) : ℝ) - K ∧
        (∃ y ∈ domain (graph p), ∀ i : Index (graph p) o, h ≤ value y i) ∧
        ∀ y ∈ domain (graph p), ∃ i : Index (graph p) o, value y i ≤ h := by
  have hd : 0 < 2*α - 1/2 := by linarith
  obtain ⟨p,hp⟩ := exists_nat_gt (max 2 ((K+4)/(2*α-1/2)))
  have hp' : 2 < p := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hp)
  have hm := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hp)
  have hmin := Layers.minimum (by omega : 0 < p)
  have hc := Layers.connected (by omega : 0 < p)
  obtain ⟨U,hu,he⟩ := hmin.2
  have ht : 4 ≤ 2*p+1 := by omega
  obtain ⟨h,y,_,_,hy,hr,_,_,_,_,_,hl⟩ := duality_uncrossing ht hmin.1 ⟨U,hu⟩ hc o
  refine ⟨p,ht,Layers.loopless,hc,hmin,Layers.full p,
    fun _ hk => (packing_le_cut hk _ hu).trans_eq he,h,?_,⟨y,hy,hr⟩,hl⟩
  push_cast
  linarith [upper_bound y hy h hr]

end WoodallQuarter
