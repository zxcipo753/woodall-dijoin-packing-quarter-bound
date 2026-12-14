module

public import WoodallQuarter.Residual

@[expose] public section

noncomputable section

set_option maxHeartbeats 2400000

open Finset
open scoped Classical

namespace WoodallQuarter.Incidence

variable {A S T : Type} [DecidableEq A] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [DecidableEq A] in
theorem regular_factor {f : A → S} {g : A → T} {B : Finset A} {k : ℕ} (hk : 0 < k)
    (d : S → ℕ) (hs : ∀ s, deg f B s = k * d s) (ht : ∀ t, deg g B t = k) :
    ∃ F, Factor f g B d F := by
  have eq := (total f B).trans (total g B).symm
  simp only [hs,ht,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at eq
  have hd := Nat.eq_of_mul_eq_mul_left hk (eq.trans (mul_comm _ _))
  apply (hall f g B d hd).mpr
  intro X
  have incl : arcs g B (inside f g B X) ⊆ arcs f B X := by
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h,mem_inside.mp h' e h rfl⟩
  have h := card_le_card incl
  rw [tally,tally] at h
  simp only [hs,ht,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  exact le_of_mul_le_mul_left ((mul_comm _ _).le.trans h) hk

theorem regular_three {f : A → S} {g : A → T} {B : Finset A}
    (d : S → ℕ) (hs : ∀ s, deg f B s = 3 * d s) (ht : ∀ t, deg g B t = 3) :
    ∃ c : A → Fin 3, ∀ i, Factor f g B d (B.filter fun e => c e = i) := by
  obtain ⟨F,hF⟩ := regular_factor (by decide : 0 < 3) d hs ht
  have hs' (s) : deg f (B \ F) s = 2*d s := by
    have := diff hF.1 f s
    rw [hs,hF.2.2] at this; omega
  have ht' (t) : deg g (B \ F) t = 2 := by
    have := diff hF.1 g t
    rw [ht,hF.2.1] at this; omega
  obtain ⟨G,hG⟩ := regular_factor (by decide : 0 < 2) d hs' ht'
  let c := fun e => if e ∈ F then (0 : Fin 3) else if e ∈ G then 1 else 2
  refine ⟨c,fun i => ?_⟩
  fin_cases i
  · have eq : B.filter (fun e => c e = 0) = F := by
      ext e
      by_cases h : e ∈ F
      · simp [h,c,hF.1 h]
      by_cases k : e ∈ G <;> simp [c,h,k]
    change Factor f g B d (B.filter fun e => c e = 0)
    rw [eq]; exact hF
  · have eq : B.filter (fun e => c e = 1) = G := by
      ext e
      by_cases h : e ∈ G
      · obtain ⟨hm,hn⟩ := mem_sdiff.mp (hG.1 h)
        simp [c,h,hm,hn]
      by_cases k : e ∈ F <;> simp [c,h,k]
    change Factor f g B d (B.filter fun e => c e = 1)
    rw [eq]; exact ⟨hG.1.trans sdiff_subset,hG.2⟩
  have eq : B.filter (fun e => c e = 2) = (B \ F) \ G := by
    ext e; by_cases h : e ∈ F <;> by_cases k : e ∈ G <;> simp [c,h,k]
  change Factor f g B d (B.filter fun e => c e = 2)
  rw [eq]
  refine ⟨sdiff_subset.trans sdiff_subset,fun t => ?_,fun s => ?_⟩
  · have := diff hG.1 g t
    rw [ht',hG.2.1] at this; omega
  have := diff hG.1 f s
  rw [hs',hG.2.2] at this; omega

-- Merge the detached degree-one sources into a single source of
-- multiplicity |T|-|S|. Perfect matching on slots performs the padding.
theorem free_stars [Fintype A] (f : A → S) (g : A → T)
    (hs : ∀ s, 3 ≤ deg f univ s) (ht : ∀ t, deg g univ t = 3) :
    ∃ c : A → Fin 3, ∀ i, (∀ t, deg g (univ.filter fun e => c e = i) t = 1) ∧
      ∀ s, 0 < deg f (univ.filter fun e => c e = i) s := by
  choose F hF hc using fun s => exists_subset_card_eq (hs s)
  let p := fun e => if e ∈ F (f e) then some (f e) else none
  let d := fun u : Option S => u.elim (Fintype.card T - Fintype.card S) (fun _ => 1)
  have eq (s) : deg p univ (some s) = 3 := by
    have he : univ.filter (fun e => p e = some s) = F s := by
      ext e
      by_cases h : f e = s
      · simp [p,h]
      have hn : e ∉ F s := fun hh => h (mem_filter.mp (hF s hh)).2
      by_cases k : e ∈ F (f e) <;> simp [p,k,h,hn]
    rw [deg,he,hc]
  have reg (u) : deg p univ u = 3*d u := by
    cases u with
    | some s => exact eq s
    | none =>
      have h := (total p univ).trans (total g univ).symm
      rw [Fintype.sum_option] at h
      simp only [eq,ht,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at h
      change deg p univ none = 3*(Fintype.card T - Fintype.card S)
      omega
  obtain ⟨c,h⟩ := regular_three d reg ht
  refine ⟨c,fun i => ⟨(h i).2.1,fun s => ?_⟩⟩
  have he : deg p (univ.filter fun e => c e = i) (some s) = 1 := (h i).2.2 _
  obtain ⟨e,he'⟩ := card_pos.mp (show 0 < deg p (univ.filter fun e => c e = i) (some s) by omega)
  obtain ⟨hu,hp⟩ := mem_filter.mp he'
  refine card_pos.mpr ⟨e,mem_filter.mpr ⟨hu,?_⟩⟩
  unfold p at hp
  split at hp
  · exact Option.some_injective _ hp
  contradiction

end WoodallQuarter.Incidence
