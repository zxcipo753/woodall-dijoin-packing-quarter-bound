module

public import WoodallQuarter.SpecGates
public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

theorem woodall_quarter_bound : SpecGate.woodall_quarter_bound := by
  unfold SpecGate.woodall_quarter_bound
  intro V A vF aF vE aE tail head _ out cut _ t ht hl
  exact quarter (D := ⟨tail,head⟩) ht hl

theorem woodall_tau_ge_9_three_dijoins : SpecGate.woodall_tau_ge_9_three_dijoins := by
  unfold SpecGate.woodall_tau_ge_9_three_dijoins
  intro V A vF aF vE aE tail head _ out cut _ hl
  exact three_colors (D := ⟨tail,head⟩) (le_refl 9) hl

theorem woodall_tau_ge_2_two_dijoins : SpecGate.woodall_tau_ge_2_two_dijoins := by
  unfold SpecGate.woodall_tau_ge_2_two_dijoins
  intro V A vF aF vE aE tail head _ out cut _ hl
  exact two_colors (D := ⟨tail,head⟩) hl

theorem rooted_tree_marginal_and_coloring : SpecGate.rooted_tree_marginal_and_coloring := by
  unfold SpecGate.rooted_tree_marginal_and_coloring
  intro V A vF aF vE aE tail head _ out cut hd t ht hl crosses hc o tree row edges
  let D : Net V A := ⟨tail,head⟩
  have conn : EdgeConn D 3 := hc
  obtain ⟨⟨p,a,h⟩,hcol⟩ := rooted_result (D := D) ht hl hd conn o
  refine ⟨⟨p,a true,a false,h.1,
    fun e => ⟨h.2.1 true e,h.2.1 false e,h.2.2.1 e⟩,?_,?_⟩,hcol⟩
  · intro U hu
    have hh := h.2.2.2 true U hu
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at hh
    exact hh
  · intro U hu
    have hh := h.2.2.2 false U hu
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at hh
    exact hh

theorem edmonds_branching_theorem : SpecGate.edmonds_branching_theorem := by
  unfold SpecGate.edmonds_branching_theorem
  intro V A vF aF vE aE tail head _ o k
  let D : Net V A := ⟨tail,head⟩
  have he (X : Finset V) : (univ.filter fun e => head e ∈ X ∧ tail e ∉ X) =
      univ.filter (Enters D X) := by
    ext e
    simp only [mem_filter,Enters,D]
  simp_rw [he]
  exact edmonds D o k

theorem extremal_five_shores_theorem : SpecGate.extremal_five_shores_theorem := by
  unfold SpecGate.extremal_five_shores_theorem
  intro V A vF aF vE aE tail head _ out cut _ t ht _ hl _ hn
  exact extremal (D := ⟨tail,head⟩) ht hl hn

end WoodallQuarter
