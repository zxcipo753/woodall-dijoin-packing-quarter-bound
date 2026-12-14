module

public import WoodallQuarter.ErikssonCuts

@[expose] public section

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Finset
open scoped Classical

namespace WoodallQuarter.Eriksson

open WoodallQuarter.Incidence

-- Penalties are the negatives of the potentials in the paper.
def left (s : S) (i : Fin 3) : ℕ := if i.val < s.val / 6 then 1 else 0
def right (t : T) (i : Fin 3) : ℕ := if i.val < t.val / 8 then 1 else 0
def fee (a : A) : ℕ := if (f a).val < 6 ∧ 16 ≤ (g a).val then 1 else 0
def quota (s : S) (i : Fin 3) : ℕ := demand (group requested i) s

theorem prices : ∀ a i, right (g a) i ≤ left (f a) i + fee a := by decide +kernel
theorem source_total : (∑ s, ∑ i, quota s i * left s i) = 18 := by decide +kernel
theorem sink_total : (∑ t, ∑ i, right t i) = 24 := by decide +kernel
theorem five_arcs : (∑ a, fee a) = 5 := by decide +kernel

theorem regroup {V : Type} [Fintype V] [DecidableEq V] (p : A → V)
    (x : A → Fin 3 → ℝ) (w d : V → Fin 3 → ℕ)
    (hd : ∀ v i, ∑ a ∈ univ.filter (fun a => p a = v), x a i = (d v i : ℝ)) :
    (∑ a, ∑ i, x a i * w (p a) i) = ((∑ v, ∑ i, d v i * w v i : ℕ) : ℝ) := by
  rw [← sum_fiberwise univ p (fun a => ∑ i, x a i * w (p a) i)]
  push_cast
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← hd, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

def Shares (x : A → Fin 3 → ℝ) : Prop :=
  (∀ a i, 0 ≤ x a i) ∧ (∀ a, ∑ i, x a i = 1) ∧
  (∀ s i, ∑ a ∈ univ.filter (fun a => f a = s), x a i = (quota s i : ℝ)) ∧
  ∀ t i, ∑ a ∈ univ.filter (fun a => g a = t), x a i = 1

theorem six_le_five (x : A → Fin 3 → ℝ) (hx : Shares x) : (6 : ℝ) ≤ 5 := by
  have hl := regroup f x left quota hx.2.2.1
  have hr := regroup g x right (fun _ _ => 1) (fun t i => by simpa using hx.2.2.2 t i)
  rw [source_total] at hl
  simp only [one_mul,sink_total] at hr
  have bound (a : A) (_ : a ∈ univ) :
      (∑ i, x a i * right (g a) i) ≤ (∑ i, x a i * left (f a) i) + (fee a : ℝ) := by
    calc
      _ ≤ ∑ i, x a i * ((left (f a) i : ℝ) + fee a) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast prices a i) (hx.1 a i)
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,hx.2.1,one_mul]
  have h := sum_le_sum bound
  rw [sum_add_distrib,hr,hl,← Nat.cast_sum,five_arcs] at h
  calc
    (6 : ℝ) = ((24 : ℕ) : ℝ) - ((18 : ℕ) : ℝ) := by norm_num
    _ ≤ ((5 : ℕ) : ℝ) := sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))
    _ = 5 := by norm_num

theorem no_shares : ¬∃ x, Shares x := by
  rintro ⟨x,h⟩
  exact (by norm_num : ¬(6 : ℝ) ≤ 5) (six_le_five x h)

theorem no_prescribed : ¬∃ c, Realizes f g (group requested) c := by
  rintro ⟨c,h⟩
  let x := fun a i => if c a = i then (1 : ℝ) else 0
  apply no_shares
  refine ⟨x,fun a i => by unfold x; split <;> simp,fun a => by simp [x],fun s i => ?_,fun t i => ?_⟩
  · have he := (h i).2.2 s
    unfold deg at he
    unfold x quota
    rw [sum_boole,filter_comm,he]
  have he := (h i).2.1 t
  unfold deg at he
  unfold x
  rw [sum_boole,filter_comm,he,Nat.cast_one]

end WoodallQuarter.Eriksson
