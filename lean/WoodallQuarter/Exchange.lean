module

public import WoodallQuarter.RepeatTest

@[expose] public section

noncomputable section

set_option maxHeartbeats 1800000

open Finset
open scoped Classical

namespace WoodallQuarter.Incidence

variable {S T : Type} [Fintype T] [DecidableEq T] [DecidableEq S]

-- A rainbow sink has a distinct incidence for each color. The suppliers
-- may coincide, so this indexing also covers parallel edges.
def transfer (p : T → Fin 3 → S) (W : Finset T) (i j : Fin 3) (t : T) (k : Fin 3) :=
  p t (if t ∈ W then Equiv.swap i j k else k)

def visits (p : T → Fin 3 → S) (X : Finset S) (k : Fin 3) : ℤ :=
  ∑ t, if p t k ∈ X then (1 : ℤ) else 0

theorem exchange (p : T → Fin 3 → S) (i j : Fin 3) {n : ℕ}
    (v : Fin (n+1) → S) (a : Fin n → T) (ha : Function.Injective a)
    (h₁ : ∀ k, p (a k) i = v k.castSucc) (h₂ : ∀ k, p (a k) j = v k.succ) :
    let q := transfer p (univ.image a) i j
    (∀ t, ∃ σ : Equiv.Perm (Fin 3), ∀ k, q t k = p t (σ k)) ∧
    ∀ X : Finset S,
      let delta := (if v (Fin.last n) ∈ X then (1 : ℤ) else 0) - (if v 0 ∈ X then 1 else 0)
      visits q X i - visits p X i = delta ∧ visits q X j - visits p X j = -delta ∧
      ∀ k, k ≠ i → k ≠ j → visits q X k = visits p X k := by
  intro q
  let W := univ.image a
  constructor
  · intro t
    by_cases h : t ∈ W
    · exact ⟨Equiv.swap i j,fun k => congrArg (p t) (ite_eq_left h)⟩
    exact ⟨Equiv.refl _,fun k => congrArg (p t) (ite_eq_right h)⟩
  intro X delta
  let b := fun s => if s ∈ X then (1 : ℤ) else 0
  have diff (k) : visits q X k - visits p X k =
      ∑ m : Fin n, (b (p (a m) (Equiv.swap i j k)) - b (p (a m) k)) := by
    unfold visits
    rw [← sum_sub_distrib]
    change (∑ t, (b (q t k) - b (p t k))) = _
    have eq : (∑ t ∈ W, (b (q t k) - b (p t k))) = ∑ t, (b (q t k) - b (p t k)) := by
      apply sum_subset (subset_univ W)
      intro t _ ht
      unfold q transfer
      rw [ite_eq_right ht,sub_self]
    rw [← eq]
    unfold W
    rw [sum_image ha.injOn]
    refine sum_congr rfl fun m _ => ?_
    unfold q transfer
    rw [ite_eq_left (mem_image_of_mem a (mem_univ m))]
  have telescopes : (∑ m : Fin n, b (v m.succ)) - (∑ m : Fin n, b (v m.castSucc)) = delta := by
    have eq := (Fin.sum_univ_succ (fun k => b (v k))).symm.trans
      (Fin.sum_univ_castSucc (fun k => b (v k)))
    change _ = b (v (Fin.last n)) - b (v 0)
    omega
  refine ⟨?_,?_,fun k hi hj => sub_eq_zero.mp ?_⟩
  · rw [diff]
    simp only [Equiv.swap_apply_left,h₁,h₂,sum_sub_distrib]
    exact telescopes
  · rw [diff]
    simp only [Equiv.swap_apply_right,h₁,h₂,sum_sub_distrib]
    rw [← telescopes,neg_sub]
  rw [diff]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

end WoodallQuarter.Incidence
