module

public import WoodallQuarter.TreeWeights

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

open Real Filter Topology

variable {V A : Type} [DecidableEq V] [Fintype A]

theorem integral_closed (D : Net V A) : IsClosed {x | Integral D x} := by
  unfold Integral
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro U
  exact Real.isClosed_range_intCast.preimage (show Continuous (flux D U) by unfold flux; fun_prop)

def energy (w c x : A → ℝ) : ℝ := ∑ i, w i * (x i - c i)^2

theorem nearest (D : Net V A) (c w : A → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ x, Integral D x ∧ ∀ y, Integral D y → energy w c x ≤ energy w c y := by
  let B := fun i => energy w c 0 / w i + 1 + |c i|
  have bound (x) (hx : energy w c x ≤ energy w c 0) : x ∈ Set.Icc (-B) B := by
    have he (i : A) : |x i| ≤ B i := by
      have h₁ := (single_le_sum (s := univ) (f := fun j => w j * (x j - c j)^2)
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i)).trans hx
      have h₂ : (x i - c i)^2 ≤ energy w c 0 / w i :=
        (le_div_iff₀ (hw i)).mpr (by rw [mul_comm]; exact h₁)
      unfold B
      apply abs_le.mpr
      constructor <;> nlinarith [le_abs_self (c i),neg_le_abs (c i),sq_nonneg (x i-c i+1),
        sq_nonneg (x i-c i-1)]
    exact ⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩
  have hz : Integral D 0 := fun _ => ⟨0,by simp [flux]⟩
  have hs : IsCompact (Set.Icc (-B) B ∩ {x | Integral D x}) :=
    isCompact_Icc.inter_right (integral_closed D)
  have hcont : Continuous (energy w c) := by unfold energy; fun_prop
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn ⟨0,bound 0 le_rfl,hz⟩ hcont.continuousOn
  refine ⟨x,hx.2,fun y hy => ?_⟩
  rcases le_total (energy w c y) (energy w c 0) with h|h
  · exact hmin ⟨bound y h,hy⟩
  exact (hmin ⟨bound 0 le_rfl,hz⟩).trans h

theorem perturb (w c x y : A → ℝ) (r : ℝ) :
    energy w c (fun e => x e + r * y e) = energy w c x +
      2 * r * (∑ e, w e * (x e - c e) * y e) + r^2 * (∑ e, w e * y e ^ 2) := by
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem orthogonal {D : Net V A} {w c x : A → ℝ} (hx : Integral D x)
    (hm : ∀ y, Integral D y → energy w c x ≤ energy w c y)
    (z : A → ℝ) (hz : ∀ U, flux D U z = 0) :
    ∑ e, w e * (x e - c e) * z e = 0 := by
  let a := ∑ e, w e * (x e - c e) * z e
  let b := ∑ e, w e * z e ^ 2
  have h (r : ℝ) : 0 ≤ 2 * r * a + r^2 * b := by
    have h₁ := hm (fun e => x e + r * z e)
      (fun U => by rw [flux_add,hz,mul_zero,add_zero]; exact hx U)
    rw [perturb] at h₁
    unfold a b
    linarith
  have h₀ : IsLocalMin (fun r : ℝ => 2 * r * a + r^2 * b) 0 :=
    Eventually.of_forall fun r => by simpa using h r
  have hder : HasDerivAt (fun r : ℝ => 2 * r * a + r^2 * b) (2*a) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const a).fun_add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const b))
  change a = 0
  linarith [h₀.hasDerivAt_eq_zero hder]

variable [DecidableEq A]

theorem distance_bound {D : Net V A} {w c x : A → ℝ} (hx : Integral D x)
    (hm : ∀ y, Integral D y → energy w c x ≤ energy w c y) (i : A)
    (y : A → ℝ) (hy : ∀ U, flux D U y = signAt D U i) :
    w i * (2 * |x i - c i|) ≤ ∑ j, w j * y j ^ 2 := by
  have hor := orthogonal hx hm (fun e => y e + (-1) * unitArc i e)
    (fun U => by rw [flux_add,hy,flux_unit]; ring)
  have he : (∑ e, w e * (x e - c e) * y e) = w i * (x i - c i) := by
    have hu : (∑ e, w e * (x e - c e) * ((-1) * unitArc i e)) = -(w i * (x i - c i)) := by
      rw [sum_eq_single i]
      · simp [unitArc]
      · intro j _ hj
        simp [unitArc,hj]
      · simp
    simp only [mul_add,sum_add_distrib,hu] at hor
    linarith
  have h (z : ℤ) := hm _ (toggle_integral hx i hy z)
  have ha := h 1
  have hb := h (-1)
  rw [perturb,he] at ha hb
  norm_num at ha hb
  rcases le_total 0 (x i - c i) with h'|h'
  · rw [abs_of_nonneg h']; nlinarith
  rw [abs_of_nonpos h']; nlinarith

variable [Fintype V]

-- Each tree routes a unit demand. Reindexing the trees by a single exchange
-- makes the weighted transfer matrix symmetric.
theorem current {D : Net V A} {p : A → ℝ} (hp : p ∈ TreePoly D) {δ : ℝ} (_hd : 0 < δ)
    (t : A → ℝ) (i : A) (hb : (∑ T ∈ trees D, exp (score p δ t T) * chip T i) ≤
      partition D p δ t * (p i + δ)) :
    ∃ y : A → ℝ, (∀ U, flux D U y = signAt D U i) ∧
      (∑ j, exp (t j) * y j ^ 2) ≤ exp (t i) * (p i + δ) := by
  let m := fun T => exp (score p δ t T)
  let Z := partition D p δ t
  have hz : 0 < Z := by
    obtain ⟨T,hT,_⟩ := min_tree hp t
    exact sum_pos (fun _ _ => exp_pos _) ⟨T,hT⟩
  let y := fun j => (∑ T ∈ trees D, m T * path D T i j) / Z
  have hy (U : Finset V) : flux D U y = signAt D U i := by
    unfold flux y
    simp only [← mul_div_assoc,← sum_div,mul_sum]
    apply (div_eq_iff hz.ne').mpr
    rw [sum_comm]
    change _ = signAt D U i * ∑ T ∈ trees D, m T
    rw [mul_sum]
    apply sum_congr rfl
    intro T hT
    have h := (path_routes (mem_trees.mp hT) i).2 U
    rw [← h,flux,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have reci (j) : exp (t j) * y j =
      exp (t i) * (∑ T ∈ trees D, m T * path D T j i) / Z := by
    unfold y
    rw [← mul_div_assoc,mul_sum,mul_sum]
    congr 1
    simpa only [mul_left_comm, mul_assoc, mul_comm,m] using weighted_swap D p δ t i j
  have inner (T) (hT : T ∈ trees D) :
      ∑ j, path D T j i * y j = chip T i := by
    by_cases hi : i ∈ T
    · obtain ⟨U,hu,hh⟩ := (mem_trees.mp hT).2 i hi
      have hp' (j) := route_unique_cut (path_routes (mem_trees.mp hT) j) hu hh
      calc
        _ = flux D U y * signAt D U i := by
          rw [flux,sum_mul]
          exact sum_congr rfl fun j _ => by rw [hp']; ring
        _ = _ := by rw [hy,sign_sq hu,chip,ite_eq_left hi]
    · have hp' (j) := (path_routes (mem_trees.mp hT) j).1 i hi
      simp [hp',chip,hi]
  refine ⟨y,hy,?_⟩
  calc
    _ = ∑ j, (exp (t i) * (∑ T ∈ trees D, m T * path D T j i) / Z) * y j := by
      exact sum_congr rfl fun j _ => by rw [sq,← mul_assoc,reci]
    _ = exp (t i) * (∑ T ∈ trees D, m T * chip T i) / Z := by
      simp only [div_mul_eq_mul_div,← sum_div,mul_assoc,← mul_sum]
      congr 2
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro T hT
      rw [← inner T hT,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hz).mpr
      have h := mul_le_mul_of_nonneg_left hb (exp_pos (t i)).le
      unfold m Z
      linarith

theorem cycle_approximation {D : Net V A} {p : A → ℝ} (hp : p ∈ TreePoly D) (c : A → ℝ) :
    ∃ x, Integral D x ∧ ∀ i, |x i - c i| ≤ p i / 2 := by
  let K := fun δ : ℝ => {x : A → ℝ | Integral D x ∧ ∀ i, 2 * |x i - c i| ≤ p i + δ}
  have hex (δ : ℝ) (hd : 0 < δ) : (K δ).Nonempty := by
    obtain ⟨t,ht⟩ := weights hp δ hd
    obtain ⟨x,hx,hm⟩ := nearest D c (fun i => exp (t i)) (fun _ => exp_pos _)
    refine ⟨x,hx,fun i => ?_⟩
    obtain ⟨y,hy,he⟩ := current hp hd t i (ht i)
    exact le_of_mul_le_mul_left ((distance_bound hx hm i y hy).trans he) (exp_pos _)
  have hc (δ) : IsClosed (K δ) := by
    unfold K
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (integral_closed D).inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have hcompact : IsCompact (K 1) := by
    refine isCompact_Icc.of_isClosed_subset (hc _) (show K 1 ⊆
      Set.Icc (fun i => c i - (p i+1)) (fun i => c i + (p i+1)) from ?_)
    intro x hx
    constructor <;> intro i <;> have ha := hx.2 i <;>
      linarith [le_abs_self (x i-c i), neg_le_abs (x i-c i), abs_nonneg (x i-c i)]
  let J := {δ : ℝ // 0 < δ}
  let F := fun d : J => K d.val
  have mono (a b : ℝ) (hab : a ≤ b) : K a ⊆ K b :=
    fun _ h => ⟨h.1,fun i => (h.2 i).trans (by linarith)⟩
  have hne : (K 1 ∩ ⋂ d : J, F d).Nonempty := by
    apply hcompact.inter_iInter_nonempty F (fun d => hc d.val)
    intro S
    let one : J := ⟨1,one_pos⟩
    obtain ⟨d,_,hd⟩ := (insert one S).exists_min_image Subtype.val ⟨one,mem_insert_self _ _⟩
    obtain ⟨x,hx⟩ := hex d.val d.property
    exact ⟨x,mono _ _ (hd one (mem_insert_self _ _)) hx,
      Set.mem_iInter₂.mpr fun j hj => mono _ _ (hd j (mem_insert_of_mem hj)) hx⟩
  obtain ⟨x,hx,h⟩ := hne
  refine ⟨x,hx.1,fun i => ?_⟩
  have hb : 2 * |x i - c i| ≤ p i :=
    le_of_forall_pos_le_add fun δ hδ => (Set.mem_iInter.mp h (⟨δ,hδ⟩ : J)).2 i
  linarith

end WoodallQuarter
