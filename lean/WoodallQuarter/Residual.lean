module

public import WoodallQuarter.Incidence

@[expose] public section

noncomputable section

set_option maxHeartbeats 2200000

open Finset
open scoped Classical

namespace WoodallQuarter.Incidence

variable {A S T : Type} [DecidableEq A] [DecidableEq S] [DecidableEq T] [Fintype S] [Fintype T]

-- Each t is one undirected edge item. The two incidences are distinct
-- arc identities, and their sources are allowed to coincide.
def crossing (f : A → S) (g : A → T) (B : Finset A) (X : Finset S) :=
  univ.filter fun t => t ∉ inside f g B X ∧ t ∉ inside f g B Xᶜ

omit [DecidableEq A] in
theorem two_ends {f : A → S} {g : A → T} {B : Finset A}
    (hb : ∀ t, deg g B t = 2) (X : Finset S) :
    ∑ s ∈ X, deg f B s = 2 * (inside f g B X).card + (crossing f g B X).card := by
  have eq (t : T) : deg g (arcs f B X) t =
      (if t ∈ inside f g B X then 2 else 0) + (if t ∈ crossing f g B X then 1 else 0) := by
    let C := B.filter fun e => g e = t
    have hc : C.card = 2 := hb t
    have hz : deg g (arcs f B X) t = (C.filter fun e => f e ∈ X).card := by
      unfold deg arcs C
      rw [filter_comm]
    have h₁ : t ∈ inside f g B X ↔ (C.filter fun e => f e ∈ X).card = C.card := by
      rw [card_filter_eq_iff,mem_inside]
      simp only [C,mem_filter]
      exact ⟨fun h e he => h e he.1 he.2,fun h e he h' => h e ⟨he,h'⟩⟩
    have h₂ : t ∈ inside f g B Xᶜ ↔ (C.filter fun e => f e ∈ X).card = 0 := by
      rw [card_filter_eq_zero_iff,mem_inside]
      simp only [C,mem_filter,mem_compl]
      exact ⟨fun h e he => h e he.1 he.2,fun h e he h' => h e ⟨he,h'⟩⟩
    have := card_filter_le C (fun e => f e ∈ X)
    simp only [hz,crossing,mem_filter,mem_univ,true_and,h₁,h₂]
    split_ifs <;> omega
  rw [← tally,← total g]
  simp_rw [eq]
  rw [sum_add_distrib]
  have twos (s : Finset T) : (∑ t : T, if t ∈ s then 2 else 0 : ℕ) = 2*s.card := by
    rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _),sum_const]
    simp [mul_comm]
  rw [twos,sum_boole,Nat.cast_id,filter_mem_eq_of_subset (subset_univ _)]

theorem residual_iff (f : A → S) (g : A → T) (B : Finset A) (P Q : Finset S)
    (ht : ∀ t, deg g B t = 2)
    (hs : ∀ s, deg f B s = demand P s + demand Q s)
    (hp : Fintype.card S + P.card = Fintype.card T) :
    (∃ F, Factor f g B (demand P) F ∧ Factor f g B (demand Q) (B \ F)) ↔
    ∀ X : Finset S, |((X ∩ P).card : ℤ) - (X ∩ Q).card| ≤ (crossing f g B X).card := by
  have hd : ∑ s, demand P s = Fintype.card T := by rw [demand_sum,univ_inter,card_univ,hp]
  have identity (X) := two_ends (f := f) ht X
  simp only [hs,sum_add_distrib,demand_sum] at identity
  constructor
  · rintro ⟨F,hF,hG⟩ X
    have h₁ := (hall f g B _ hd).mp ⟨F,hF⟩ X
    have h₂ : (inside f g B X).card ≤ ∑ s ∈ X, demand Q s := by
      have hq : ∑ s, demand Q s = Fintype.card T := by
        simp_rw [← hG.2.2]
        rw [total,← total g]
        simp [hG.2.1]
      exact (hall f g B _ hq).mp ⟨_,hG⟩ X
    rw [demand_sum] at h₁ h₂
    have := identity X
    rw [abs_le]; omega
  intro h
  have bound (X : Finset S) : (inside f g B X).card ≤ ∑ s ∈ X, demand P s := by
    have := identity X
    have ha := abs_le.mp (h X)
    rw [demand_sum]; omega
  obtain ⟨F,hF⟩ := (hall f g B _ hd).mpr bound
  refine ⟨F,hF,sdiff_subset,fun t => ?_,fun s => ?_⟩
  · have := diff hF.1 g t
    rw [hF.2.1,ht] at this
    omega
  have := diff hF.1 f s
  rw [hF.2.2,hs] at this
  omega

variable [Fintype A]

def Realizes (f : A → S) (g : A → T) (P : Fin 3 → Finset S) (c : A → Fin 3) : Prop :=
  ∀ i, Factor f g univ (demand (P i)) (univ.filter fun e => c e = i)

theorem realization_iff (f : A → S) (g : A → T) (P : Fin 3 → Finset S)
    (ht : ∀ t, deg g univ t = 3)
    (hs : ∀ s, deg f univ s = demand (P 0) s + (demand (P 1) s + demand (P 2) s))
    (hp : Fintype.card S + (P 1).card = Fintype.card T) :
    (∃ c, Realizes f g P c) ↔
    ∃ F, Factor f g univ (demand (P 0)) F ∧
      ∀ X : Finset S, |((X ∩ P 1).card : ℤ) - (X ∩ P 2).card| ≤
        (crossing f g (univ \ F) X).card := by
  have criterion (F : Finset A) (h : Factor f g univ (demand (P 0)) F) :=
    residual_iff f g (univ \ F) (P 1) (P 2)
      (fun t => by have := diff h.1 g t; rw [ht,h.2.1] at this; omega)
      (fun s => by have := diff h.1 f s; rw [hs,h.2.2] at this; omega) hp
  constructor
  · rintro ⟨c,hc⟩
    let F := univ.filter fun e => c e = 0
    let G := univ.filter fun e => c e = 1
    refine ⟨F,hc 0,(criterion F (hc 0)).mp ⟨G,⟨?_,(hc 1).2⟩,sdiff_subset,?_⟩⟩
    · intro e he
      exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (by decide : (1 : Fin 3) ≠ 0) ((mem_filter.mp he).2.symm.trans (mem_filter.mp h).2)⟩
    have eq : (univ \ F) \ G = univ.filter fun e => c e = 2 := by
      ext e
      unfold F G
      simp only [mem_sdiff,mem_filter,mem_univ,true_and]
      generalize c e = a
      fin_cases a <;> decide
    rw [eq]
    exact (hc 2).2
  rintro ⟨F,hF,h⟩
  obtain ⟨G,hG,hH⟩ := (criterion F hF).mpr h
  let c := fun e => if e ∈ F then (0 : Fin 3) else if e ∈ G then 1 else 2
  refine ⟨c,fun i => ?_⟩
  fin_cases i
  · have eq : univ.filter (fun e => c e = 0) = F := by
      ext e; by_cases h₁ : e ∈ F <;> by_cases h₂ : e ∈ G <;> simp [c,h₁,h₂]
    change Factor f g univ (demand (P 0)) (univ.filter fun e => c e = 0)
    rw [eq]; exact hF
  · have eq : univ.filter (fun e => c e = 1) = G := by
      ext e
      by_cases h₂ : e ∈ G
      · simp [c,h₂,(mem_sdiff.mp (hG.1 h₂)).2]
      by_cases h₁ : e ∈ F <;> simp [c,h₁,h₂]
    change Factor f g univ (demand (P 1)) (univ.filter fun e => c e = 1)
    rw [eq]; exact ⟨subset_univ _,hG.2⟩
  have eq : univ.filter (fun e => c e = 2) = (univ \ F) \ G := by
    ext e; by_cases h₁ : e ∈ F <;> by_cases h₂ : e ∈ G <;> simp [c,h₁,h₂]
  change Factor f g univ (demand (P 2)) (univ.filter fun e => c e = 2)
  rw [eq]; exact ⟨subset_univ _,hH.2⟩

omit [DecidableEq A] in
theorem realized_packing {f : A → S} {g : A → T} {P : Fin 3 → Finset S} {c : A → Fin 3}
    (h : Realizes f g P c) (hp : ∀ i, Repeats f g (P i)) : Sees (graph f g) c := by
  classical
  intro U hu i
  obtain ⟨e,he,he'⟩ := factor_hits (h i) (hp i) U hu
  exact ⟨e,he',(mem_filter.mp he).2⟩

end WoodallQuarter.Incidence
