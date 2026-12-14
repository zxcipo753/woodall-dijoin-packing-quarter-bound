module

public import WoodallQuarter.Regularize

@[expose] public section

noncomputable section

set_option maxHeartbeats 2600000

open Finset
open scoped Classical

namespace WoodallQuarter.Normalize

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {D : Net V A} {X : Finset V}

def collapse (X : Finset V) (x v : V) := if v ∈ X then x else v

omit [Fintype A] [DecidableEq A] in
theorem fiber {x : V} (hx : x ∈ X) (u v : V) (he : point (collapse X x) u = point (collapse X x) v) :
    u = v ∨ u ∈ X ∧ v ∈ X := by
  have h : collapse X x u = collapse X x v := congrArg Subtype.val he
  unfold collapse at h
  split_ifs at h <;> grind

omit [Fintype A] [DecidableEq A] in
theorem smaller (x : V) (hn : 2 ≤ X.card) :
    Fintype.card (Points (collapse X x)) < Fintype.card V := by
  rw [Fintype.card_coe,← card_univ]
  apply lt_of_le_of_ne card_image_le
  intro he
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hn
  exact ne (card_image_iff.mp he (mem_univ a) (mem_univ b) (by simp [collapse,ha,hb]))

omit [DecidableEq A] in
theorem inherited {x : V} (hx : x ∈ X) {c : A → Fin 3} (hc : Sees (reduced D (collapse X x)) c)
    {U : Finset V} (hu : IsDicut D U) (same : ∀ u ∈ X, ∀ v ∈ X, u ∈ U ↔ v ∈ U) (i : Fin 3) :
    ∃ e ∈ outEdges D U, c e = i := by
  have eq (u v) (he : point (collapse X x) u = point (collapse X x) v) : u ∈ U ↔ v ∈ U := by
    rcases fiber hx u v he with rfl|⟨ha,hb⟩
    · rfl
    exact same u ha v hb
  obtain ⟨hd,he⟩ := descend_cut (point (collapse X x)) hu eq
  rw [← he]; exact hc _ hd i

omit [DecidableEq A] in
theorem internal_side (hw : Wide D) (hx : IsDicut D X) (ht : (outEdges D X).card = 3) :
    Internal D X := by
  intro U hu hs
  by_contra hn
  have hi : Ideal D U := by
    intro e he
    by_contra ha
    exact hn ⟨e,hx.2.1 e (hs.1 he),hs.1 he,fun h => ha (h.mpr he)⟩
  have hh : Shore U := ⟨hu,fun he => hs.2 (by rw [he]; exact subset_univ _)⟩
  have sub : outEdges D U ⊆ outEdges D X := by
    intro e he
    obtain ⟨a,b⟩ := mem_out.mp he
    exact mem_out.mpr ⟨hs.1 a,fun h => hn ⟨e,hs.1 a,h,fun h' => b (h'.mp a)⟩⟩
  have eq := eq_of_subset_of_card_le sub (ht.le.trans (hw U hh hi))
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hs.2
  have hi' : Ideal D (X \ U) := by
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨hx.2.1 e a,fun h => hn ⟨e,hx.2.1 e a,a,fun h' => b (h'.mp h)⟩⟩
  have shore : Shore (X \ U) := ⟨⟨v,mem_sdiff.mpr ⟨hv,hv'⟩⟩,fun h => hx.1.2
    (eq_univ_of_forall fun z => (mem_sdiff.mp (show z ∈ X \ U by rw [h]; exact mem_univ _)).1)⟩
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hw _ shore hi'))
  obtain ⟨ha,hb⟩ := mem_out.mp he
  obtain ⟨a,b⟩ := mem_sdiff.mp ha
  have he' : e ∈ outEdges D X := mem_out.mpr ⟨a,fun h => hb (mem_sdiff.mpr ⟨h,mt (hi e) b⟩)⟩
  rw [← eq] at he'
  exact b (mem_out.mp he').1

theorem glue (hw : Wide D) (hx : IsDicut D X) (ht : (outEdges D X).card = 3)
    {x y : V} (hₓ : x ∈ X) (hᵧ : y ∈ Xᶜ)
    (h₁ : Packs (reduced D (collapse Xᶜ y)) 3)
    (h₂ : Packs (reduced D (collapse X x)) 3) : Packs D 3 := by
  obtain ⟨c,hc⟩ := h₁
  obtain ⟨d,hd⟩ := h₂
  let B := outEdges D X
  have right (i) := inherited hₓ hd hx (fun _ hu _ hv => iff_of_true hu hv) i
  have left (i) := inherited hᵧ hc hx
    (fun _ hu _ hv => iff_of_false (mem_compl.mp hu) (mem_compl.mp hv)) i
  choose a ha he using left
  choose b hb hf using right
  have exact_colors (p : A → Fin 3) (w : Fin 3 → A) (h : ∀ i, w i ∈ B)
      (h' : ∀ i, p (w i) = i) (e : A) (he' : e ∈ B) : w (p e) = e := by
    have inj : Function.Injective w := fun i j hij =>
      (h' i).symm.trans ((congrArg p hij).trans (h' j))
    have eq : univ.image w = B := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => h i) ?_
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
      exact ht.le
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show e ∈ univ.image w by rw [eq]; exact he')
    rw [h']
  let d' := fun e => c (b (d e))
  have agree (e) (h : e ∈ B) : d' e = c e := congrArg c (exact_colors d b hb hf e h)
  have hd' : Sees (reduced D (collapse X x)) d' := by
    intro U hu i
    obtain ⟨e,h₃,h₄⟩ := hd U hu (d (a i))
    exact ⟨e,h₃,by unfold d'; rw [h₄,exact_colors d b hb hf _ (ha i),he]⟩
  let col := fun e => if D.tail e ∈ X then c e else d' e
  have l (e) (h : D.tail e ∈ X) : col e = c e := ite_eq_left h
  have r (e) (h : D.head e ∉ X) : col e = d' e := by
    unfold col
    split
    · rename_i h'
      exact (agree e (mem_out.mpr ⟨h',h⟩)).symm
    rfl
  refine ⟨col,fun U hu i => ?_⟩
  by_cases empty : ∀ v ∈ X, v ∉ U
  · obtain ⟨e,h,h'⟩ := inherited hₓ hd' hu (fun u u' v v' => iff_of_false (empty u u') (empty v v')) i
    exact ⟨e,h,(r e (fun hh => empty _ (hx.2.1 e hh) (mem_out.mp h).1)).trans h'⟩
  by_cases all : ∀ v ∈ Xᶜ, v ∈ U
  · obtain ⟨e,h,h'⟩ := inherited hᵧ hc hu (fun u u' v v' => iff_of_true (all u u') (all v v')) i
    have hh : D.head e ∈ X := Classical.byContradiction fun hn =>
      (mem_out.mp h).2 (all _ (mem_compl.mpr hn))
    exact ⟨e,h,(l e (hx.2.1 e hh)).trans h'⟩
  push Not at empty all
  obtain ⟨v,hv,hv'⟩ := empty
  obtain ⟨w,hw',hw''⟩ := all
  have mk (Z : Finset V) (hZ : Ideal D Z) (hvZ : v ∈ Z) (hwZ : w ∉ Z) : IsDicut D Z := by
    have hs : Shore Z := ⟨⟨v,hvZ⟩,fun he' => hwZ (he'.symm ▸ mem_univ w)⟩
    exact dicut_of_out hZ (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hw Z hs hZ)))
  have hL := mk (X ∩ U) (fun e h => mem_inter.mpr
    ⟨hx.2.1 e (mem_inter.mp h).1,hu.2.1 e (mem_inter.mp h).2⟩)
    (mem_inter.mpr ⟨hv,hv'⟩) (fun h => hw'' (mem_inter.mp h).2)
  have hR := mk (X ∪ U) (fun e h => (mem_union.mp h).elim
    (fun he' => mem_union_left _ (hx.2.1 e he')) (fun he' => mem_union_right _ (hu.2.1 e he')))
    (mem_union_left _ hv) (fun h => (mem_union.mp h).elim (mem_compl.mp hw') hw'')
  obtain ⟨e,hem,hce⟩ := inherited hᵧ hc hL (fun _ ha' _ hb' => iff_of_false
    (fun h => mem_compl.mp ha' (mem_inter.mp h).1) (fun h => mem_compl.mp hb' (mem_inter.mp h).1)) i
  obtain ⟨j,hjm,hdj⟩ := inherited hₓ hd' hR
    (fun _ ha' _ hb' => iff_of_true (mem_union_left _ ha') (mem_union_left _ hb')) i
  obtain ⟨het,heh⟩ := mem_out.mp hem
  obtain ⟨hjt,hjh⟩ := mem_out.mp hjm
  obtain ⟨hxe,hue⟩ := mem_inter.mp het
  have hnj : D.head j ∉ X := fun h => hjh (mem_union_left _ h)
  have hnj' : D.head j ∉ U := fun h => hjh (mem_union_right _ h)
  by_cases heu : D.head e ∈ U
  · by_cases hju : D.tail j ∈ U
    · exact ⟨j,mem_out.mpr ⟨hju,hnj'⟩,(r j hnj).trans hdj⟩
    have eb : e ∈ B := mem_out.mpr ⟨hxe,fun h => heh (mem_inter.mpr ⟨h,heu⟩)⟩
    have jb : j ∈ B := mem_out.mpr ⟨(mem_union.mp hjt).resolve_right hju,hnj⟩
    have same : c e = c j := hce.trans (hdj.symm.trans (agree j jb))
    have eq : e = j := (exact_colors c a ha he e eb).symm.trans
      ((congrArg a same).trans (exact_colors c a ha he j jb))
    exact (hnj' (eq ▸ heu)).elim
  exact ⟨e,mem_out.mpr ⟨hue,heu⟩,(l e hxe).trans hce⟩

end WoodallQuarter.Normalize
