module

public import WoodallQuarter.Components

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V W A : Type}

def project (D : Net V A) (f : V → W) : Net W A := ⟨f ∘ D.tail,f ∘ D.head⟩

variable [Fintype V] [DecidableEq V] [Fintype A]

abbrev Points (π : V → V) := ↥(univ.image π)

def point (π : V → V) (v : V) : Points π := ⟨π v,mem_image_of_mem _ (mem_univ _)⟩

theorem point_onto (π : V → V) : Function.Surjective (point π) := by
  intro x
  obtain ⟨v,_,hv⟩ := mem_image.mp x.property
  exact ⟨v,Subtype.ext hv⟩

def reduced (D : Net V A) (π : V → V) : Net (Points π) A := project D (point π)

def merge (D : Net V A) (π : V → V) (e : A) : V → V :=
  fun v => if π v = π (D.head e) then π (D.tail e) else π v

def Mixed (D : Net V A) (e f : A) (P : Finset V) : Prop :=
  outEdges D P = {e} ∧ outEdges D.rev P = {f}

def Step (D : Net V A) (π σ : V → V) : Prop :=
  ∃ e f P, Mixed (reduced D π) e f P ∧ σ = merge D π e

omit [Fintype A] [DecidableEq V] in
theorem spans_project {D : Net V A} {E : Finset A}
    (h : Spans D E) {g : V → W} (hg : Function.Surjective g) : Spans (project D g) E := by
  intro x y U hu
  obtain ⟨x,rfl⟩ := hg x
  obtain ⟨y,rfl⟩ := hg y
  have h' : ClosedOn D E (univ.filter fun x => g x ∈ U) := by
    intro e he
    simpa [project] using hu e he
  simpa using h x y _ h'

variable [DecidableEq W] [Fintype W]

theorem pull_cut {D : Net V A} (g : V → W) {U : Finset W} (h : IsDicut (project D g) U) :
    ∃ P, IsDicut D P ∧ outEdges D P = outEdges (project D g) U := by
  let P := univ.filter fun v => g v ∈ U
  have he : outEdges D P = outEdges (project D g) U := by
    ext e
    simp [P,project]
  exact ⟨P,dicut_of_out (fun e => by simpa [P,project] using h.2.1 e)
    (by rw [he]; exact h.2.2),he⟩

theorem project_lower {D : Net V A} {t : ℕ} (h : Lower D t) (g : V → W) :
    Lower (project D g) t := by
  intro U hu
  obtain ⟨P,hp,he⟩ := pull_cut g hu
  rw [← he]
  exact h _ hp

theorem descend_cut {D : Net V A} (g : V → W) {U : Finset V} (h : IsDicut D U)
    (hs : ∀ x y, g x = g y → (x ∈ U ↔ y ∈ U)) :
    IsDicut (project D g) (U.image g) ∧ outEdges (project D g) (U.image g) = outEdges D U := by
  have hm (v : V) : g v ∈ U.image g ↔ v ∈ U := by
    constructor
    · intro h'
      obtain ⟨x,hx,he⟩ := mem_image.mp h'
      exact (hs x v he).mp hx
    exact mem_image_of_mem g
  have he : outEdges (project D g) (U.image g) = outEdges D U := by
    ext e
    simp only [mem_out,project,Function.comp_apply,hm]
  exact ⟨dicut_of_out (fun e hh => (hm _).mpr (h.2.1 e ((hm _).mp hh)))
    (by rw [he]; exact h.2.2),he⟩

omit [Fintype W] [DecidableEq W] in
theorem transfer_cut {D : Net V A} {P U : Finset V} {e f : A}
    (h : Mixed D e f P) (hu : IsDicut D U) :
    ∃ X, IsDicut D X ∧ (D.tail e ∈ X ↔ D.head e ∈ X) ∧
      outEdges D X ⊆ (outEdges D U).image (fun j => if j = e then f else j) := by
  classical
  have he := mem_out.mp (show e ∈ outEdges D P by rw [h.1]; simp)
  have hf := mem_out.mp (show f ∈ outEdges D.rev P by rw [h.2]; simp)
  change D.head f ∈ P ∧ D.tail f ∉ P at hf
  have unique₁ (j) (ht : D.tail j ∈ P) (hh : D.head j ∉ P) : j = e :=
    mem_singleton.mp (h.1 ▸ (show j ∈ outEdges D P from mem_out.mpr ⟨ht,hh⟩))
  have unique₂ (j) (ht : D.tail j ∉ P) (hh : D.head j ∈ P) : j = f :=
    mem_singleton.mp (h.2 ▸ (show j ∈ outEdges D.rev P from mem_out.mpr ⟨hh,ht⟩))
  by_cases hcross : e ∈ outEdges D U
  · obtain ⟨a,b⟩ := mem_out.mp hcross
    let X := if D.head f ∈ U then U \ P else U ∪ Pᶜ
    have hi : Ideal D X := by
      intro j hh
      have g := hu.2.1 j
      have g' := unique₁ j
      by_cases ha : D.head f ∈ U <;> simp only [X,ha,ite_true,ite_false,mem_union,mem_compl,mem_sdiff] at hh ⊢ <;> grind
    have hn : f ∈ outEdges D X := by
      have g := hu.2.1 f
      simp only [mem_out,X]
      split <;> simp only [mem_sdiff,mem_union,mem_compl] <;> grind
    have hxe : D.tail e ∈ X ↔ D.head e ∈ X := by
      unfold X
      split <;> simp [he.1,he.2,a,b]
    refine ⟨X,dicut_of_out hi ⟨f,hn⟩,hxe,fun j hj => ?_⟩
    obtain ⟨ht,hh⟩ := mem_out.mp hj
    by_cases h' : j = f
    · exact mem_image.mpr ⟨e,hcross,by simp [h']⟩
    have hj' : j ≠ e := by rintro rfl; exact hh (hxe.mp ht)
    refine mem_image.mpr ⟨j,mem_out.mpr ?_,ite_eq_right hj'⟩
    have g := unique₂ j
    unfold X at ht hh
    by_cases ha : D.head f ∈ U <;> simp [ha] at ht hh <;> grind
  have heq : D.tail e ∈ U ↔ D.head e ∈ U :=
    ⟨fun ht => Classical.byContradiction fun hh => hcross (mem_out.mpr ⟨ht,hh⟩),hu.2.1 e⟩
  exact ⟨U,hu,heq,fun j hj =>
    mem_image.mpr ⟨j,hj,ite_eq_right (fun (he' : j = e) => hcross (he' ▸ hj))⟩⟩

theorem mixed_two_cut {D : Net V A} {P : Finset V} {e f : A} (h : Mixed D e f P)
    (g : V → W) (hg : ∀ x y, g x = g y → x = y ∨
      (x = D.tail e ∨ x = D.head e) ∧ (y = D.tail e ∨ y = D.head e)) :
    (∀ U, IsDicut D U → ∃ X, IsDicut (project D g) X ∧
      (outEdges (project D g) X).card ≤ (outEdges D U).card) ∧
    (∀ t, MinimumCut D t → MinimumCut (project D g) t) ∧
    ∀ k, Packs (project D g) k → Packs D k := by
  classical
  let a := fun j => if j = e then f else j
  have ha (U) (hu : IsDicut D U) :
      ∃ X, IsDicut (project D g) X ∧ outEdges (project D g) X ⊆ (outEdges D U).image a := by
    obtain ⟨Y,hy,hs,hsub⟩ := transfer_cut h hu
    have he (x y) (hxy : g x = g y) : x ∈ Y ↔ y ∈ Y := by
      have := hg x y hxy
      grind
    obtain ⟨hx,hx'⟩ := descend_cut g hy he
    exact ⟨_,hx,by rw [hx']; exact hsub⟩
  have hle (U) (hu : IsDicut D U) :
      ∃ X, IsDicut (project D g) X ∧ (outEdges (project D g) X).card ≤ (outEdges D U).card := by
    obtain ⟨X,hx,hs⟩ := ha U hu
    exact ⟨X,hx,(card_le_card hs).trans card_image_le⟩
  refine ⟨hle,?_,?_⟩
  · rintro t ⟨hl,U,hu,he⟩
    obtain ⟨X,hx,hx'⟩ := hle U hu
    have h' := project_lower hl g
    exact ⟨h',X,hx,le_antisymm (hx'.trans he.le) (h' X hx)⟩
  · rintro k ⟨c,hc⟩
    refine ⟨c ∘ a,fun U hu i => ?_⟩
    obtain ⟨X,hx,hs⟩ := ha _ hu
    obtain ⟨j,hj,hc'⟩ := hc _ hx i
    obtain ⟨l,hl,he⟩ := mem_image.mp (hs hj)
    exact ⟨l,hl,by rw [Function.comp_apply,he,hc']⟩

omit [Fintype W] [DecidableEq W] [Fintype A] in
theorem merge_map (D : Net V A) (π : V → V) (e : A)
    (hne : π (D.tail e) ≠ π (D.head e)) :
    (univ.image (merge D π e)).card < (univ.image π).card ∧
      ∃ g : Points π → Points (merge D π e), Function.Surjective g ∧
        reduced D (merge D π e) = project (reduced D π) g ∧
        ∀ x y, g x = g y → x = y ∨
          (x = point π (D.tail e) ∨ x = point π (D.head e)) ∧
          (y = point π (D.tail e) ∨ y = point π (D.head e)) := by
  let σ := merge D π e
  let f := fun v => if v = π (D.head e) then π (D.tail e) else v
  have hf (v : V) : σ v = f (π v) := rfl
  have hs : univ.image σ ⊂ univ.image π := by
    constructor
    · intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      rw [hf]
      unfold f
      split <;> exact mem_image_of_mem _ (mem_univ _)
    · intro h
      obtain ⟨v,_,hv⟩ := mem_image.mp (h (mem_image_of_mem π (mem_univ (D.head e))))
      rw [hf] at hv
      unfold f at hv
      split at hv <;> contradiction
  have hmem (x : Points π) : f x.val ∈ univ.image σ := by
    obtain ⟨v,rfl⟩ := point_onto π x
    exact mem_image_of_mem σ (mem_univ v)
  let g : Points π → Points σ := fun x => ⟨_,hmem x⟩
  refine ⟨card_lt_card hs,g,?_,rfl,?_⟩
  · intro y
    obtain ⟨v,rfl⟩ := point_onto σ y
    exact ⟨point π v,rfl⟩
  · intro x y h
    have he : f x.val = f y.val := congrArg Subtype.val h
    simp only [Subtype.ext_iff,point]
    unfold f at he
    split_ifs at he <;> grind

end WoodallQuarter
