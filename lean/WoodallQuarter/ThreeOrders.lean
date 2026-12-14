module

public import WoodallQuarter.PlaneDual

@[expose] public section

noncomputable section

set_option maxHeartbeats 2000000

open Finset
open scoped Classical

namespace WoodallQuarter.Plane

variable {V F A : Type} [Fintype V] [Fintype F] [Fintype A]
    [DecidableEq V] [DecidableEq F] [DecidableEq A]

omit [Fintype F] [Fintype A] [DecidableEq A] in
theorem order_on (E : Net F A) (B : Finset A) (h : ∀ W ⊆ B, ¬Live E W) (U : Finset F) :
    ∃ r : F → ℕ, Set.InjOn r U ∧
      ∀ a ∈ B, E.tail a ∈ U → E.head a ∈ U → r (E.tail a) < r (E.head a) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hne
    · exact ⟨fun _ => 0,by simp⟩
    have sink : ∃ v ∈ U, ∀ a ∈ B, E.tail a = v → E.head a ∉ U := by
      by_contra! hn
      let W := B.filter fun a => E.tail a ∈ U ∧ E.head a ∈ U
      apply h W (filter_subset _ _)
      constructor
      · obtain ⟨v,hv⟩ := hne
        obtain ⟨a,ha,he,hh⟩ := hn v hv
        exact ⟨a,mem_filter.mpr ⟨ha,he.symm ▸ hv,hh⟩⟩
      intro a ha
      have hv := (mem_filter.mp ha).2.2
      obtain ⟨j,hj,he,hh⟩ := hn _ hv
      exact ⟨j,mem_filter.mpr ⟨hj,he.symm ▸ hv,hh⟩,he.symm⟩
    obtain ⟨v,hv,hs⟩ := sink
    obtain ⟨r,inj,lt⟩ := ih _ (erase_ssubset hv)
    let N := (∑ x ∈ U, r x) + 1
    have big (x) (hx : x ∈ U) : r x < N :=
      Nat.lt_succ_of_le (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hx)
    refine ⟨fun x => if x = v then N else r x,?_,fun a ha ht hh => ?_⟩
    · intro x hx y hy he
      change x ∈ U at hx
      change y ∈ U at hy
      dsimp only at he
      by_cases h₁ : x = v
      · by_cases h₂ : y = v
        · exact h₁.trans h₂.symm
        rw [ite_eq_left h₁,ite_eq_right h₂] at he
        exact ((big y hy).ne he.symm).elim
      by_cases h₂ : y = v
      · rw [ite_eq_right h₁,ite_eq_left h₂] at he
        exact ((big x hx).ne he).elim
      rw [ite_eq_right h₁,ite_eq_right h₂] at he
      exact inj (mem_erase.mpr ⟨h₁,hx⟩) (mem_erase.mpr ⟨h₂,hy⟩) he
    have hn : E.tail a ≠ v := fun he => hs a ha he hh
    dsimp only
    rw [ite_eq_right hn]
    split
    · exact big _ ht
    rename_i h'
    exact lt a ha (mem_erase.mpr ⟨hn,ht⟩) (mem_erase.mpr ⟨h',hh⟩)

omit [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] in
theorem backward_arc {E : Net F A} {B : Finset A} (h : Live E B) (p : F → ℕ) :
    ∃ e ∈ B, ¬p (E.tail e) < p (E.head e) := by
  obtain ⟨a,ha,hm⟩ := B.exists_max_image (fun a => p (E.head a)) h.1
  obtain ⟨e,he,hx⟩ := h.2 a ha
  exact ⟨e,he,fun h' => (hm e he).not_gt (hx.symm ▸ h')⟩

omit [DecidableEq A] in
theorem girth {D : Net V A} {E : Net F A} (h : PlanePair D E) (o : V) (r : F)
    (k : ℕ) : MinimumCut D k ↔
    (∀ B, Circuit E B → k ≤ B.card) ∧ ∃ B, Circuit E B ∧ B.card = k := by
  classical
  constructor
  · rintro ⟨hl,X,hX,eq⟩
    have all (B) (hb : Circuit E B) : k ≤ B.card := by
      obtain ⟨U,hu,sub⟩ := circuit_cut h o r hb
      exact (hl U hu).trans (card_le_card sub)
    obtain ⟨B,sub,hb⟩ := minimal (cut_live h hX)
    exact ⟨all,B,hb,le_antisymm ((card_le_card sub).trans_eq eq) (all B hb)⟩
  rintro ⟨hl,B,hb,eq⟩
  have all : Lower D k := by
    intro U hu
    obtain ⟨W,sub,hw⟩ := minimal (cut_live h hu)
    exact (hl W hw).trans (card_le_card sub)
  obtain ⟨X,hx,sub⟩ := circuit_cut h o r hb
  exact ⟨all,X,hx,le_antisymm ((card_le_card sub).trans_eq eq) (all X hx)⟩

omit [DecidableEq A] in
theorem feedback {D : Net V A} {E : Net F A} (h : PlanePair D E) (o : V) (r : F)
    (J : Finset A) : Dijoin D J ↔ ∀ B, Circuit E B → ∃ e ∈ J, e ∈ B := by
  classical
  constructor
  · intro hj B hb
    obtain ⟨X,hx,sub⟩ := circuit_cut h o r hb
    obtain ⟨a,ha,he⟩ := hj X hx
    exact ⟨a,ha,sub he⟩
  intro hb X hx
  obtain ⟨B,sub,hc⟩ := minimal (cut_live h hx)
  obtain ⟨a,ha,he⟩ := hb B hc
  exact ⟨a,ha,sub he⟩

omit [DecidableEq A] in
theorem three_orders {D : Net V A} {E : Net F A} (h : PlanePair D E) (o : V) (r : F) :
    Packs D 3 ↔ ∃ p : Fin 3 → F → ℕ, (∀ i, Function.Injective (p i)) ∧
      ∀ e, 2 ≤ (univ.filter fun i => p i (E.tail e) < p i (E.head e)).card := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    have orders (i : Fin 3) : ∃ p : F → ℕ, Function.Injective p ∧
        ∀ e, c e ≠ i → p (E.tail e) < p (E.head e) := by
      let B := univ.filter fun e => c e ≠ i
      have no (W) (hs : W ⊆ B) : ¬Live E W := by
        intro hw
        obtain ⟨Z,hz,hc'⟩ := minimal hw
        obtain ⟨X,hx,sub⟩ := circuit_cut h o r hc'
        obtain ⟨e,he,hi⟩ := hc X hx i
        exact (mem_filter.mp (hs (hz (sub he)))).2 hi
      obtain ⟨p,hp,lt⟩ := order_on E B no univ
      exact ⟨p,fun _ _ he => hp (mem_univ _) (mem_univ _) he,
        fun e he => lt e (mem_filter.mpr ⟨mem_univ _,he⟩) (mem_univ _) (mem_univ _)⟩
    choose p hp lt using orders
    refine ⟨p,hp,fun e => ?_⟩
    have sub : univ.erase (c e) ⊆ univ.filter fun i => p i (E.tail e) < p i (E.head e) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,lt i e (mem_erase.mp hi).1.symm⟩
    simpa using card_le_card sub
  rintro ⟨p,_,hp⟩
  apply (packing_iff (by decide : 0 < 3)).mpr
  let J := fun i => univ.filter fun e => ¬p i (E.tail e) < p i (E.head e)
  refine ⟨J,fun i X hx => ?_,fun i j hn => disjoint_left.mpr (fun e hei hej => ?_)⟩
  · obtain ⟨a,ha,he⟩ := backward_arc (cut_live h hx) (p i)
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,he⟩,ha⟩
  have hcount := card_filter_add_card_filter_not (s := univ)
    (fun i => p i (E.tail e) < p i (E.head e))
  rw [card_univ,Fintype.card_fin] at hcount
  have low := hp e
  have small : (univ.filter fun i => ¬p i (E.tail e) < p i (E.head e)).card ≤ 1 := by omega
  exact hn (card_le_one.mp small i (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hei).2⟩)
    j (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hej).2⟩))

end WoodallQuarter.Plane
