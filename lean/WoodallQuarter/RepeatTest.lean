module

public import WoodallQuarter.Residual
public import WoodallQuarter.HeightTwo

@[expose] public section

noncomputable section

set_option maxHeartbeats 2200000

open Finset
open scoped Classical

namespace WoodallQuarter.Incidence

variable {S T A : Type} [Fintype S] [Fintype T] [Fintype A] [DecidableEq S] [DecidableEq T]

omit [Fintype S] in
theorem by_color (f : A → S) (s : S) (c : A → Fin 3) :
    (∑ i, deg f (univ.filter fun e => c e = i) s) = deg f univ s := by
  let B := univ.filter fun e => f e = s
  have h (i) : deg f (univ.filter fun e => c e = i) s = deg c B i := by
    unfold deg B
    rw [filter_comm]
  simp_rw [h]
  exact total c B

-- Necessity is tested on the ideal with every permissible sink included.
theorem necessary {f : A → S} {g : A → T} {P : Finset S} {F : Finset A}
    (hc : EdgeConn (graph f g) 1) (hf : Factor f g univ (demand P) F)
    (hj : Dijoin (graph f g) F) :
    Fintype.card S + P.card = Fintype.card T ∧ Repeats f g P := by
  constructor
  · have he := (total f F).trans (total g F).symm
    simpa [hf.2.2,hf.2.1,demand_sum] using he
  intro X hx
  obtain ⟨hi,he,hs⟩ := lifted f g X
  have hu : Shore (liftSet f g X) := by
    obtain ⟨s,h⟩ := hx.1
    refine ⟨⟨.inl s,mem_filter.mpr ⟨mem_univ _,h⟩⟩,fun h' => hx.2 ?_⟩
    rw [← he,h']
    simp [sources]
  have h := hc _ hu
  rw [← out_eq_boundary hi] at h
  obtain ⟨e,ha,hb⟩ := hj _ (dicut_of_out hi (card_pos.mp h))
  have pos := card_pos.mpr (show (F ∩ outEdges (graph f g) (liftSet f g X)).Nonempty from
    ⟨e,mem_inter.mpr ⟨ha,hb⟩⟩)
  have eq := cut_count hi F
  rw [he,hs] at eq
  simp only [hf.2.1,hf.2.2,demand_sum,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  omega

theorem packing_repeat_iff (f : A → S) (g : A → T) (c : A → Fin 3)
    (hc : EdgeConn (graph f g) 1)
    (hs : ∀ s, deg f univ s = 3 ∨ deg f univ s = 4) (ht : ∀ t, deg g univ t = 3) :
    Sees (graph f g) c ↔ ∃ P : Fin 3 → Finset S,
      Realizes f g P c ∧
      (∀ i, Fintype.card S + (P i).card = Fintype.card T ∧ Repeats f g (P i)) ∧
      (∀ s, deg f univ s = demand (P 0) s + (demand (P 1) s + demand (P 2) s)) := by
  refine ⟨fun h => ?_,fun ⟨_,hr,hp,_⟩ => realized_packing hr (fun i => (hp i).2)⟩
  let C := fun i => univ.filter fun a => c a = i
  have source (s) (i) : 0 < deg f (C i) s := by
    let U : Finset (S ⊕ T) := {Sum.inl s}
    have eq : outEdges (graph f g) U = univ.filter fun a => f a = s := by
      ext; simp [graph,U]
    have hi : Ideal (graph f g) U := by intro e; simp [graph,U]
    have he : 0 < (outEdges (graph f g) U).card := by
      rw [eq]; change 0 < deg f univ s; have := hs s; omega
    obtain ⟨e,ha,hb⟩ := h U (dicut_of_out hi (card_pos.mp he)) i
    rw [eq] at ha
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,(mem_filter.mp ha).2⟩⟩
  have sink (t) (i) : 0 < deg g (C i) t := by
    let U : Finset (S ⊕ T) := {Sum.inr t}
    have eq : outEdges (graph f g).rev U = univ.filter fun a => g a = t := by
      ext; simp [graph,Net.rev,U]
    have hi : Ideal (graph f g).rev U := by intro e; simp [graph,Net.rev,U]
    have he : (outEdges (graph f g).rev U).card = 3 := (congrArg card eq).trans (ht t)
    obtain ⟨e,ha,hb⟩ := h Uᶜ (dicut_rev (D := graph f g) (dicut_of_out hi (card_pos.mp (by omega)))) i
    rw [out_compl,eq] at ha
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,(mem_filter.mp ha).2⟩⟩
  let P := fun i => univ.filter fun s => deg f (C i) s = 2
  have hr : Realizes f g P c := by
    intro i
    refine ⟨subset_univ _,fun t => ?_,fun s => ?_⟩
    · have he := by_color g t c
      rw [Fin.sum_univ_three,ht] at he
      change deg g (C 0) t + deg g (C 1) t + deg g (C 2) t = 3 at he
      have h₀ := sink t 0
      have h₁ := sink t 1
      have h₂ := sink t 2
      change deg g (C i) t = 1
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;> omega
    have he := by_color f s c
    rw [Fin.sum_univ_three] at he
    change deg f (C 0) s + deg f (C 1) s + deg f (C 2) s = deg f univ s at he
    have hd := hs s
    have h₀ := source s 0
    have h₁ := source s 1
    have h₂ := source s 2
    change deg f (C i) s = demand (P i) s
    have lim : 1 ≤ deg f (C i) s ∧ deg f (C i) s ≤ 2 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;> omega
    simp only [demand,P,mem_filter,mem_univ,true_and]
    split <;> omega
  refine ⟨P,hr,fun i => necessary hc (hr i) (fun U hu => ?_),fun s => ?_⟩
  · obtain ⟨e,he,he'⟩ := h U hu i
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he'⟩,he⟩
  have he := by_color f s c
  rw [Fin.sum_univ_three,(hr 0).2.2,(hr 1).2.2,(hr 2).2.2,add_assoc] at he
  exact he.symm

end WoodallQuarter.Incidence
