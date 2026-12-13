module

public import WoodallQuarter.RealDuality

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Dual

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : Net V A} {o : V}

def mass (m : Index D o → ℝ) (c : Bool) (e : A) : ℝ :=
  ∑ i, if i.val.1 = c ∧ e ∈ outEdges (D.dir i.val.1) i.val.2 then m i else 0

def weight (m : Index D o → ℝ) (e : A) := max (mass m true e) (mass m false e)

def complement (m : Index D o → ℝ) (T : Finset A) : ℝ :=
  (∑ e, weight m e) - ∑ e, weight m e * chip T e

theorem expand (m : Index D o → ℝ) (x : Bool → A → ℝ) :
    game m x = ∑ e, (mass m true e * x true e + mass m false e * x false e) := by
  unfold game value mass
  simp only [sum_mul,← sum_add_distrib]
  rw [sum_comm (s := (univ : Finset A))]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  let E := outEdges (D.dir i.val.1) i.val.2
  have ht : univ.filter (· ∈ E) = E := by ext; simp
  change (∑ e ∈ E, m i * x i.val.1 e) = _
  conv_lhs => rw [← ht,sum_filter]
  apply sum_congr rfl
  intro e _
  unfold E
  cases i.val.1 <;> simp

theorem upper (m : Index D o → ℝ) (x : Bool → A → ℝ) (hx : x ∈ domain D) :
    ∃ T, Tree D T ∧ game m x ≤ complement m T := by
  obtain ⟨T,hT,he⟩ := min_tree (show residual x ∈ TreePoly D from hx.2) (weight m)
  refine ⟨T,mem_trees.mp hT,?_⟩
  unfold complement
  refine le_trans (b := (∑ e, weight m e) - ∑ e, weight m e * residual x e) ?_
    (sub_le_sub_left he _)
  rw [expand,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  have hr : 0 ≤ x true e := hx.1.1 true e
  have hb : 0 ≤ x false e := hx.1.1 false e
  have ht : mass m true e ≤ weight m e := le_max_left _ _
  have hf : mass m false e ≤ weight m e := le_max_right _ _
  unfold residual
  linarith [mul_le_mul_of_nonneg_right ht hr,mul_le_mul_of_nonneg_right hf hb]

theorem attain (m : Index D o → ℝ) (T : Finset A) (ht : Tree D T) :
    ∃ x ∈ domain D, game m x = complement m T := by
  let x := fun (c : Bool) e =>
    if e ∈ T then (0 : ℝ) else if c = decide (mass m false e ≤ mass m true e) then 1 else 0
  have h (c e) : 0 ≤ x c e ∧ x c e ≤ 1 := by unfold x; split_ifs <;> simp
  have hc : residual x = chip T := by
    funext e
    unfold residual x chip
    cases decide (mass m false e ≤ mass m true e) <;> by_cases he : e ∈ T <;> simp [he]
  refine ⟨x,⟨⟨fun c e => (h c e).1,fun c e => (h c e).2⟩,?_⟩,?_⟩
  · change residual x ∈ TreePoly D
    rw [hc]
    exact subset_convexHull ℝ _ ⟨T,ht,rfl⟩
  rw [expand,complement,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ T
  · simp [x,chip,he]
  by_cases hb : mass m false e ≤ mass m true e
  · simp [x,chip,weight,he,hb]
  simp [x,chip,weight,he,hb,max_eq_right (le_of_not_ge hb)]

omit [DecidableEq A] in
theorem avg_lower (m : Index D o → ℝ) (hm : m ∈ prob _) (x : Bool → A → ℝ)
    (h : ℝ) (hl : ∀ i : Index D o, h ≤ value x i) : h ≤ game m x := by
  calc
    h = ∑ i, m i * h := by rw [← sum_mul,hm.2,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hm.1 i)

omit [Fintype V] in
theorem in_domain {p : A → ℝ} {x : Bool → A → ℝ} {s : ℕ}
    (h : Reserve D o s p x) : x ∈ domain D := by
  have hi : residual x = p := funext fun e => by unfold residual; linarith [h.2.2.1 e]
  refine ⟨⟨fun c e => h.2.1 c e,fun c e => ?_⟩,show residual x ∈ TreePoly D from hi.symm ▸ h.1⟩
  obtain ⟨T,_,ht⟩ := min_tree h.1 (unitArc e)
  have htest (f : A → ℝ) : (∑ i, unitArc e i * f i) = f e := by simp [unitArc]
  rw [htest,htest] at ht
  have hn : 0 ≤ p e := le_trans (by split <;> simp) ht
  change x c e ≤ 1
  cases c <;> linarith [h.2.2.1 e,h.2.1 true e,h.2.1 false e]

-- h is simultaneously the attained primal minimum row value and the attained
-- dual minimum of the largest tree-complement value.
theorem duality_uncrossing {t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    (hd : ∃ U, IsDicut D U) (hc : EdgeConn D 3) (root : V) :
    ∃ (h : ℝ) (x : Bool → A → ℝ) (m : Index D root → ℝ),
      0 < h ∧ x ∈ domain D ∧ (∀ j : Index D root, h ≤ value x j) ∧ m ∈ prob _ ∧ Laminar m ∧
      (∀ T, Tree D T → complement m T ≤ h) ∧
      (∃ T, Tree D T ∧ complement m T = h) ∧
      (∀ n : Index D root → ℝ, n ∈ prob _ → ∃ T, Tree D T ∧ h ≤ complement n T) ∧
      ∀ y ∈ domain D, ∃ j : Index D root, value y j ≤ h := by
  obtain ⟨p,a,ha⟩ := fractional hc hl ht (b := 1) (o := root) le_rfl (by simp) hd
  have hi : Nonempty (Index D root) := by
    obtain ⟨U,hu⟩ := hd
    by_cases ho : root ∈ U
    · obtain ⟨e,he⟩ := hu.2.2
      refine ⟨⟨(false,Uᶜ),⟨_,mem_compl.mpr (mem_out.mp he).2⟩,by simp [ho],?_⟩⟩
      intro j
      simp only [mem_compl]
      exact mt (hu.2.1 j)
    exact ⟨⟨(true,U),hu.1.1,ho,hu.2.1⟩⟩
  obtain ⟨h,⟨x,hx,hx'⟩,hne⟩ := saddle hi ⟨a,in_domain ha⟩
  obtain ⟨m,hm,hm'⟩ := real_uncross hne
  have hu (T) (hT : Tree D T) : complement m T ≤ h := by
    obtain ⟨y,hy,he⟩ := attain m T hT
    rw [← he]
    exact hm.2 y hy
  have lo (n : Index D root → ℝ) (hn : n ∈ prob _) : ∃ T, Tree D T ∧ h ≤ complement n T := by
    obtain ⟨T,hT,hb⟩ := upper n x hx
    exact ⟨T,hT,(avg_lower n hn x h hx').trans hb⟩
  obtain ⟨T,hT,hT'⟩ := lo m hm.1
  refine ⟨h,x,m,?_,hx,hx',hm.1,hm',hu,⟨T,hT,(hu T hT).antisymm hT'⟩,lo,?_⟩
  · have hb := avg_lower m hm.1 a (((t-1 : ℕ) : ℝ)/4)
      (fun j => (ha.2.2.2 j.val.1 j.val.2 j.property).le)
    have hp : 0 < ((t-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t-1)
    exact lt_of_lt_of_le (div_pos hp (by norm_num)) (hb.trans (hm.2 a (in_domain ha)))
  · intro y hy
    by_contra! hz
    obtain ⟨j,_,hj⟩ := univ.exists_min_image (value (D := D) (o := root) y)
      ⟨hi.some,mem_univ _⟩
    exact (hz j).not_ge ((avg_lower m hm.1 y (value y j) (fun i => hj i (mem_univ _))).trans (hm.2 y hy))

end Dual
end WoodallQuarter
