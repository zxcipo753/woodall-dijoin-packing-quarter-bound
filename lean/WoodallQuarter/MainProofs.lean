module

public import WoodallQuarter.RealTree
public import WoodallQuarter.Reduction
public import WoodallQuarter.RootedPairing
public import WoodallQuarter.StrongOrientation
public import WoodallQuarter.FractionalLimit

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]

theorem rooted_result [DecidableEq A] {D : Net V A} {t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    (hd : ∃ U, IsDicut D U) (hc : EdgeConn D 3) (o : V) :
    (∃ p a, Reserve D o (t-1) p a) ∧ ∃ col, Requests D o ((t+3)/4) col := by
  classical
  obtain ⟨p,a,h⟩ := fractional hc hl ht (b := 1) (o := o) le_rfl (by simp) hd
  refine ⟨⟨p,a,h⟩,?_⟩
  rw [show (t+3)/4 = (t-1)/4 + 1 by omega]
  exact reserve_coloring h

theorem quarter {D : Net V A} {t : ℕ} (ht : 0 < t) (hl : Lower D t) :
    Packs D ((t+3)/4) := by
  classical
  by_cases hs : t ≤ 4
  · rw [show (t+3)/4 = 1 by omega]
    refine ⟨fun _ => 0,fun U hu i => ?_⟩
    obtain ⟨e,he⟩ := hu.2.2
    exact ⟨e,he,Subsingleton.elim _ _⟩
  have hk : 0 < (t+3)/4 := by omega
  by_contra hn
  obtain ⟨r,σ,_,_,hc,hf,_⟩ := failing_component (by omega : 4 ≤ t) hl hk hn
  obtain ⟨col,hcol⟩ := (rooted_result (by omega : 4 ≤ t) (project_lower hl (point σ))
    (dicut_of_failure hk hf) hc (point σ r)).2
  exact hf (rooted_pairing hk hcol)

theorem quarter_dijoins {D : Net V A} {t : ℕ} (hl : Lower D t) :
    ∃ J : Fin ((t+3)/4) → Finset A, (∀ i, Dijoin D (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  by_cases ht : 0 < t
  · exact (packing_iff (by omega : 0 < (t+3)/4)).mp (quarter ht hl)
  rw [show (t+3)/4 = 0 by omega]
  exact ⟨fun _ => ∅,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem three_colors {D : Net V A} {t : ℕ} (ht : 9 ≤ t) (hl : Lower D t) :
    Packs D 3 :=
  quarter (by decide : 0 < 9) (fun U hu => ht.trans (hl U hu))

theorem sharp_component {D : Net V A} {t : ℕ} (hl : Lower D t)
    (hn : ¬Packs D (t/4+1)) : MinimumCut D t := by
  refine ⟨hl,?_⟩
  by_contra he
  have hl' : Lower D (t+1) := by
    intro U hu
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hl U hu) fun h => he ⟨U,hu,h.symm⟩)
  have h := quarter (by omega : 0 < t+1) hl'
  rw [show (t+1+3)/4 = t/4+1 by omega] at h
  exact hn h

theorem extremal {D : Net V A} {t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    (hn : ¬Packs D (t/4+1)) :
    ∃ r σ, MinimumCut (reduced D (start D r)) t ∧ Relation.ReflTransGen (Step D) (start D r) σ ∧
      EdgeConn (reduced D σ) 3 ∧ MinimumCut (reduced D σ) t ∧ ∀ o, Five (reduced D σ) o := by
  classical
  have hk : 0 < t/4+1 := by omega
  obtain ⟨r,σ,h₁,hs,hc,h₂,hmin⟩ := failing_component ht hl hk hn
  have h₃ := sharp_component (project_lower hl (point (start D r))) h₁
  refine ⟨r,σ,h₃,hs,hc,hmin h₃,fun o => ?_⟩
  by_contra hf
  obtain ⟨p,a,ha⟩ := fractional hc (project_lower hl (point σ)) ht (b := 0)
    (by decide) (fun _ => hf) (dicut_of_failure hk h₂)
  obtain ⟨col,hcol⟩ := reserve_coloring ha
  exact h₂ (rooted_pairing hk hcol)

end WoodallQuarter
