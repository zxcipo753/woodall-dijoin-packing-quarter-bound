module

public import WoodallQuarter.Flows

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

open Real Filter Topology

variable {V A : Type} [Fintype A] [DecidableEq A]

def chip (T : Finset A) (e : A) : ℝ := if e ∈ T then 1 else 0

def score (p : A → ℝ) (δ : ℝ) (t : A → ℝ) (T : Finset A) : ℝ :=
  ∑ i, t i * (p i + δ - chip T i)

def partition (D : Net V A) (p : A → ℝ) (δ : ℝ) (t : A → ℝ) : ℝ :=
  ∑ T ∈ trees D, Real.exp (score p δ t T)

theorem min_tree {D : Net V A} {p : A → ℝ} (hp : p ∈ TreePoly D) (t : A → ℝ) :
    ∃ T ∈ trees D, (∑ i, t i * (if i ∈ T then (1 : ℝ) else 0)) ≤ ∑ i, t i * p i := by
  obtain ⟨J,hJ,f,x,hf,hs,hx,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
  have hne : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨j,_,hm⟩ := univ.exists_min_image (fun j => ∑ i, t i * x j i) hne
  obtain ⟨T,hT,he⟩ := hx j
  refine ⟨T,mem_trees.mpr hT,?_⟩
  have he' : (∑ i, t i * (if i ∈ T then (1 : ℝ) else 0)) = ∑ i, t i * x j i := by rw [he]
  rw [he']
  calc
    _ = ∑ k, f k * (∑ i, t i * x j i) := by rw [← sum_mul,hs,one_mul]
    _ ≤ ∑ k, f k * (∑ i, t i * x k i) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hm k hk) (hf k)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_apply, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

theorem coercive_partition {D : Net V A} {p : A → ℝ} (hp : p ∈ TreePoly D)
    {δ : ℝ} (hd : 0 < δ) {t : A → ℝ} (ht : 0 ≤ t) (e : A) :
    δ * t e ≤ partition D p δ t := by
  obtain ⟨T,hT,hm⟩ := min_tree hp t
  have he : score p δ t T = (∑ i, t i * p i) + δ * (∑ i, t i) - ∑ i, t i * chip T i := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have ha := single_le_sum (f := t) (fun i _ => ht i) (mem_univ e)
  have hb := single_le_sum (f := fun U => exp (score p δ t U))
    (fun _ _ => (exp_pos _).le) hT
  apply le_trans _ hb
  change (∑ i, t i * chip T i) ≤ _ at hm
  linarith [mul_le_mul_of_nonneg_left ha hd.le,add_one_le_exp (score p δ t T)]

theorem weights {D : Net V A} {p : A → ℝ} (hp : p ∈ TreePoly D) (δ : ℝ) (hd : 0 < δ) :
    ∃ t : A → ℝ, ∀ i,
      (∑ T ∈ trees D, exp (score p δ t T) * chip T i) ≤ partition D p δ t * (p i + δ) := by
  let H := partition D p δ
  let B := H 0 / δ
  have h₀ : (0 : A → ℝ) ∈ Set.Icc 0 (fun _ => B) :=
    ⟨le_rfl,fun _ => div_nonneg (show 0 ≤ H 0 from sum_nonneg fun _ _ => (exp_pos _).le) hd.le⟩
  have hcont : Continuous H := by unfold H partition score; fun_prop
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,h₀⟩ hcont.continuousOn
  have hmin (x : A → ℝ) (hx : 0 ≤ x) : H t ≤ H x := by
    by_cases hl : H x ≤ H 0
    · apply hm
      exact ⟨hx, fun i => (le_div_iff₀ hd).mpr (by
        rw [mul_comm]
        exact (coercive_partition hp hd hx i).trans hl)⟩
    exact (hm h₀).trans (le_of_not_ge hl)
  refine ⟨t,fun i => ?_⟩
  let d := fun T => p i + δ - chip T i
  let f := fun r : ℝ => ∑ T ∈ trees D, exp (score p δ t T + r * d T)
  have hf : HasDerivAt f (∑ T ∈ trees D, exp (score p δ t T) * d T) 0 := by
    unfold f
    apply HasDerivAt.fun_sum
    intro T _
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d T)).const_add (score p δ t T)).exp
  have hge (r : ℝ) (hr : 0 < r) : f 0 ≤ f r := by
    let x := fun e => t e + if e = i then r else 0
    have hx : 0 ≤ x := fun e => add_nonneg (ht.1 e) (by split; exact hr.le; exact le_rfl)
    have he (T : Finset A) : score p δ x T = score p δ t T + r * d T := by
      simp [score,x,d,add_mul,sum_add_distrib]
    simpa only [H,partition,he,f,zero_mul,add_zero] using hmin x hx
  have hpos : 0 ≤ ∑ T ∈ trees D, exp (score p δ t T) * d T := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with r hr
    rw [slope_def_field,sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hge r hr)) (le_of_lt hr)
  unfold d at hpos
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hpos
  exact sub_nonneg.mp hpos

variable [Fintype V] [DecidableEq V]

theorem weighted_swap (D : Net V A) (p : A → ℝ) (δ : ℝ) (t : A → ℝ) (i j : A) :
    (∑ T ∈ trees D, exp (score p δ t T) * exp (t j) * path D T i j) =
      ∑ T ∈ trees D, exp (score p δ t T) * exp (t i) * path D T j i := by
  let F := fun a b => (trees D).filter fun T => path D T a b ≠ 0
  have swap (a b : A) (T : Finset A) (h : T ∈ F a b) :
      exchange a b T ∈ F b a ∧ exchange b a (exchange a b T) = T ∧
      path D (exchange a b T) b a = path D T a b := by
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    obtain ⟨_,hk,he,hs⟩ := pivot (mem_trees.mp ht) hp
    exact ⟨mem_filter.mpr ⟨mem_trees.mpr hk,by rw [hs]; exact hp⟩,he,hs⟩
  have cut (a b : A) :
      (∑ T ∈ F a b, exp (score p δ t T) * exp (t b) * path D T a b) =
      ∑ T ∈ trees D, exp (score p δ t T) * exp (t b) * path D T a b := by
    apply sum_subset (filter_subset _ _)
    intro T ht hn
    have hz : path D T a b = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    rw [hz,mul_zero]
  rw [← cut i j,← cut j i]
  refine sum_bij' (fun T _ => exchange i j T) (fun T _ => exchange j i T)
    (fun T h => (swap i j T h).1) (fun T h => (swap j i T h).1)
    (fun T h => (swap i j T h).2.1) (fun T h => (swap j i T h).2.1) ?_
  intro T h
  obtain ⟨_,hb,hs⟩ := swap i j T h
  have hj := (pivot (mem_trees.mp (mem_filter.mp h).1) (mem_filter.mp h).2).1
  rw [hs,← Real.exp_add,← Real.exp_add]
  by_cases hij : i = j
  · subst i; simp [exchange,insert_erase hj]
  have hi : i ∉ T := by
    by_contra hin
    have : i ∈ exchange j i (exchange i j T) := hb.symm ▸ hin
    simp [exchange,hij] at this
  have he : score p δ t (exchange i j T) + t i = score p δ t T + t j := by
    have u (a : A) : t a = ∑ e : A, if e = a then t e else 0 := by simp
    unfold score
    conv_lhs => rhs; rw [u i]
    conv_rhs => rhs; rw [u j]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e = i
    · subst e; simp [exchange,chip,hi,hij]; ring
    by_cases he' : e = j
    · subst e; simp [exchange,chip,hj,Ne.symm hij]; ring
    simp [exchange,chip,he,he']
  rw [he]

end WoodallQuarter
