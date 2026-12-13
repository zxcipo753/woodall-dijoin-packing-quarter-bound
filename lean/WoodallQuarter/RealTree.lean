module

public import WoodallQuarter.DualCertificate

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

-- A strict finite family of linear inequalities survives scaling and flooring.
theorem copy_limit {I S : Type} [Fintype I] [Fintype S] [Nonempty S] (u : I → S → ℝ)
    (h : ∀ (J : Type) [Fintype J] [Nonempty J] (f : J → I), ∃ s, 0 ≤ ∑ j, u (f j) s)
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) : ∃ s, 0 ≤ ∑ i, m i * u i s := by
  classical
  by_contra! hn
  let d := fun s => ∑ i, m i * u i s
  let c := fun s => ∑ i, |u i s|
  obtain ⟨s,_,hs⟩ := univ.exists_max_image (fun s => c s / -d s) univ_nonempty
  obtain ⟨N,hN⟩ := exists_nat_gt (c s / -d s)
  let n := fun i => ⌊(N : ℝ) * m i⌋₊
  have bad (z) : (∑ i, (n i : ℝ) * u i z) < 0 := by
    have h₁ : c z / -d z < N := lt_of_le_of_lt (hs z (mem_univ _)) hN
    have h₂ := (div_lt_iff₀ (neg_pos.mpr (hn z))).mp h₁
    have he (i) (_ : i ∈ (univ : Finset I)) :
        (n i : ℝ) * u i z ≤ N * (m i * u i z) + |u i z| := by
      have h₃ : (n i : ℝ) ≤ N * m i := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hm i))
      have h₄ : (N : ℝ) * m i < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
      rcases le_total 0 (u i z) with hv|hv
      · linarith [mul_le_mul_of_nonneg_right h₃ hv,abs_nonneg (u i z)]
      linarith [mul_le_mul_of_nonpos_right h₄.le hv,neg_le_abs (u i z)]
    have hb := sum_le_sum he
    rw [sum_add_distrib,← mul_sum] at hb
    change _ ≤ (N : ℝ) * d z + c z at hb
    linarith
  let J := Σ i, Fin (n i)
  have hb (z) : (∑ j : J, u j.1 z) < 0 := by
    simpa [J,Fintype.sum_sigma,nsmul_eq_mul] using bad z
  rcases isEmpty_or_nonempty J with he|he
  · have := hb s
    simp at this
  obtain ⟨z,hz⟩ := h J Sigma.fst
  exact (hb z).not_ge hz

namespace Dual

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : Net V A} {o : V}

def allocation (z : Plan D) (c : Bool) (e : A) : ℝ :=
  if e ∉ z.val.1 ∧ z.val.2 e = c then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem allocated (z : Plan D) : allocation z ∈ domain D := by
  have h (c e) : 0 ≤ allocation z c e ∧ allocation z c e ≤ 1 := by
    unfold allocation
    split <;> simp
  refine ⟨⟨fun c e => (h c e).1,fun c e => (h c e).2⟩,?_⟩
  change residual (allocation z) ∈ TreePoly D
  apply subset_convexHull
  refine ⟨z.val.1,z.property,?_⟩
  funext e
  cases he : z.val.2 e <;> by_cases hj : e ∈ z.val.1 <;> simp [residual,allocation,he,hj]

-- The maximizing edge can be chosen after seeing the masses.
theorem real_tree_estimate {t : ℕ} (hc : EdgeConn D 3) (hl : Lower D t) (ht : 4 ≤ t)
    (m : Index D o → ℝ) (hm : ∀ i, 0 ≤ m i) (e : A) :
    ∃ T, Tree D T ∧ ((t : ℝ) - 1) * (∑ i, m i) + 2 * weight m e ≤ 4 * complement m T := by
  classical
  obtain ⟨T,hT,_⟩ := cheap_tree hc (fun _ => 0) o
  let : Nonempty (Plan D) := ⟨⟨(T,fun _ => true),hT⟩⟩
  obtain ⟨c,hc'⟩ : ∃ c, weight m e = mass m c e := by
    rcases le_total (mass m true e) (mass m false e) with h|h
    · exact ⟨false,max_eq_right h⟩
    · exact ⟨true,max_eq_left h⟩
  let hit := fun i : Index D o => i.val.1 = c ∧ e ∈ outEdges (D.dir i.val.1) i.val.2
  let u := fun (i : Index D o) (z : Plan D) => 4 * value (allocation z) i -
    ((t : ℝ)-1) - 2 * (if hit i then 1 else 0)
  have valid : ∀ (J : Type) [Fintype J] [Nonempty J] (f : J → Index D o),
      ∃ z, 0 ≤ ∑ j, u (f j) z := by
    intro J _ _ f
    obtain ⟨z,_,hz⟩ := wins D o hc hl ht (b := 1) le_rfl (by simp)
      (fun j => (f j).val.1) (fun j => (f j).val.2) (fun j => (f j).property)
    have hle := hz e c rfl
    let g := fun j => ticket D (t-1) (f j).val.1 (f j).val.2 z - 2 *
      (if hit (f j) then (1 : ℤ) else 0)
    have hnon : 0 ≤ ∑ j, g j := by
      unfold g
      rw [sum_sub_distrib,← mul_sum]
      exact sub_nonneg.mpr hle
    refine ⟨z,?_⟩
    have heq (j) : u (f j) z = (g j : ℝ) := by
      simp only [u,g,value,allocation,sum_boole,ticket,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
        Int.cast_natCast,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
      split <;> norm_num
    simp_rw [heq]
    rw [← Int.cast_sum]
    exact_mod_cast hnon
  obtain ⟨z,hz⟩ := copy_limit u valid m hm
  have heq : (∑ i, m i * u i z) =
      4 * game m (allocation z) - ((t : ℝ)-1) * (∑ i, m i) - 2 * mass m c e := by
    unfold game mass
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold u hit
    split <;> ring
  obtain ⟨K,hK,hb⟩ := upper m (allocation z) (allocated z)
  refine ⟨K,hK,?_⟩
  rw [hc']
  linarith

end Dual
end WoodallQuarter
