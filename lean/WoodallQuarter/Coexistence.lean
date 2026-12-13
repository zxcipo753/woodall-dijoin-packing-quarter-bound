module

public import WoodallQuarter.DigraphCore

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Coexistence

-- Section 3. Each index has a path a → b → c → d.
abbrev Vertex (g : ℕ) := Bool ⊕ (Fin g × Bool × Bool)
abbrev Joint (g : ℕ) := Option (Fin g × Option Bool)
abbrev Arc (g : ℕ) := (Fin 7 × Joint g) ⊕ (Fin g × Option Bool)

variable {g : ℕ}

def q : Vertex g := .inl false
def t : Vertex g := .inl true
def a (i : Fin g) : Vertex g := .inr (i,false,false)
def b (i : Fin g) : Vertex g := .inr (i,false,true)
def c (i : Fin g) : Vertex g := .inr (i,true,false)
def d (i : Fin g) : Vertex g := .inr (i,true,true)

def bundle : Joint g → Vertex g × Vertex g
  | none => (q,t)
  | some (i,none) => (a i,b i)
  | some (i,some false) => (b i,c i)
  | some (i,some true) => (c i,d i)

def ends : Arc g → Vertex g × Vertex g
  | .inl (_,j) => bundle j
  | .inr (i,none) => (a i,t)
  | .inr (i,some false) => (b i,t)
  | .inr (i,some true) => (q,d i)

def graph (g : ℕ) : Net (Vertex g) (Arc g) := ⟨fun e => (ends e).1,fun e => (ends e).2⟩

def label : Arc g → Option (Fin 7)
  | .inl (k,_) => some k
  | .inr _ => none

def chain (i : Fin g) : Finset (Vertex g) := {a i,b i,c i,d i}

theorem loopless (e : Arc g) : (graph g).tail e ≠ (graph g).head e := by
  rcases e with ⟨k,_ | ⟨i,_ | (_|_)⟩⟩ | ⟨i,_ | (_|_)⟩ <;>
    simp [graph,ends,bundle,a,b,c,d,q,t]

theorem nonconstant {U : Finset (Vertex g)} (hu : Shore U)
    (ht : q ∈ U ↔ t ∈ U)
    (h : ∀ i : Fin g, (a i ∈ U ↔ t ∈ U) ∧ (b i ∈ U ↔ t ∈ U) ∧
      (c i ∈ U ↔ t ∈ U) ∧ (d i ∈ U ↔ t ∈ U)) : False := by
  have eq (v : Vertex g) : v ∈ U ↔ t ∈ U := by
    rcases v with (_|_) | ⟨i,(_|_),(_|_)⟩
    · exact ht
    · exact Iff.rfl
    · exact (h i).1
    · exact (h i).2.1
    · exact (h i).2.2.1
    exact (h i).2.2.2
  obtain ⟨x,hx⟩ := hu.1
  exact hu.2 (eq_univ_of_forall fun v => (eq v).mpr ((eq x).mp hx))

theorem connected (g : ℕ) : EdgeConn (graph g) 3 := by
  intro U hu
  by_contra! hs
  have equal (j : Joint g) : (bundle j).1 ∈ U ↔ (bundle j).2 ∈ U := by
    by_contra hn
    let f := fun k : Fin 7 => (Sum.inl (k,j) : Arc g)
    have inj : Function.Injective f := fun _ _ he => congrArg Prod.fst (Sum.inl.inj he)
    have ht : Set.MapsTo f (univ : Finset (Fin 7)) (boundary (graph g) U) :=
      fun _ _ => mem_boundary.mpr hn
    have he := card_le_card_of_injOn f ht inj.injOn
    rw [card_univ,Fintype.card_fin] at he
    omega
  have hub : q ∈ U ↔ t ∈ U := equal none
  apply nonconstant hu hub
  intro i
  have hab : a i ∈ U ↔ b i ∈ U := equal (some (i,none))
  have hbc : b i ∈ U ↔ c i ∈ U := equal (some (i,some false))
  have hcd : c i ∈ U ↔ d i ∈ U := equal (some (i,some true))
  have hat : a i ∈ U ↔ t ∈ U := by
    by_contra hn
    let f := fun r : Option Bool => (Sum.inr (i,r) : Arc g)
    have inj : Function.Injective f := fun _ _ he => congrArg Prod.snd (Sum.inr.inj he)
    have ht : Set.MapsTo f (univ : Finset (Option Bool)) (boundary (graph g) U) := by
      intro r _
      apply mem_boundary.mpr
      rcases r with _ | (_|_)
      · exact hn
      · exact fun he => hn (hab.trans he)
      exact fun he => hn (hab.trans (hbc.trans (hcd.trans (he.symm.trans hub))))
    have he : 3 ≤ (boundary (graph g) U).card := by
      simpa using card_le_card_of_injOn f ht inj.injOn
    exact hs.not_ge he
  tauto

theorem full (hg : 0 < g) : Packs (graph g) 8 := by
  let α : Option (Fin 7) ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun e => α (label e),fun U hu k => ?_⟩
  obtain ⟨j,rfl⟩ := α.surjective k
  by_contra hn
  have eq (e : Arc g) (he : label e = j) :
      (graph g).tail e ∈ U ↔ (graph g).head e ∈ U :=
    ⟨fun h => Classical.byContradiction fun hh =>
      hn ⟨e,mem_out.mpr ⟨h,hh⟩,congrArg α he⟩,hu.2.1 e⟩
  have hqt : t ∈ U → q ∈ U := hu.2.1 (.inl (0,none))
  have hab (i) : b i ∈ U → a i ∈ U := hu.2.1 (.inl (0,some (i,none)))
  have hbc (i) : c i ∈ U → b i ∈ U := hu.2.1 (.inl (0,some (i,some false)))
  have hcd (i) : d i ∈ U → c i ∈ U := hu.2.1 (.inl (0,some (i,some true)))
  cases j with
  | some l =>
    have ht : q ∈ U ↔ t ∈ U := eq (.inl (l,none)) rfl
    apply nonconstant hu.1 ht
    intro i
    have h₁ : a i ∈ U ↔ b i ∈ U := eq (.inl (l,some (i,none))) rfl
    have h₂ : b i ∈ U ↔ c i ∈ U := eq (.inl (l,some (i,some false))) rfl
    have h₃ : c i ∈ U ↔ d i ∈ U := eq (.inl (l,some (i,some true))) rfl
    have h₄ : t ∈ U → a i ∈ U := hu.2.1 (.inr (i,none))
    have h₅ : d i ∈ U → q ∈ U := hu.2.1 (.inr (i,some true))
    tauto
  | none =>
    have hat (i) : a i ∈ U ↔ t ∈ U := eq (.inr (i,none)) rfl
    have hqd (i) : q ∈ U ↔ d i ∈ U := eq (.inr (i,some true)) rfl
    have hqa (i) (hx : q ∈ U) : a i ∈ U := hab i (hbc i (hcd i ((hqd i).mp hx)))
    have ht : q ∈ U ↔ t ∈ U :=
      ⟨fun h => (hat ⟨0,hg⟩).mp (hqa _ h),hqt⟩
    apply nonconstant hu.1 ht
    intro i
    specialize hab i
    specialize hbc i
    specialize hcd i
    specialize hat i
    specialize hqd i
    tauto

theorem singleton_source (i : Fin g) : Source (graph g) {a i} := by
  refine ⟨singleton_nonempty _,?_,?_⟩
  · intro e
    rcases e with ⟨k,_ | ⟨j,_ | (_|_)⟩⟩ | ⟨j,_ | (_|_)⟩ <;>
      simp [graph,ends,bundle,a,b,c,d,t]
  rintro W ⟨v,hv⟩ hs _
  have he := mem_singleton.mp (hs hv)
  exact Subset.antisymm (singleton_subset_iff.mpr (he ▸ hv)) hs

theorem star (i : Fin g) :
    IsDicut (graph g) {a i} ∧ (outEdges (graph g) {a i}).card = 8 := by
  let f := fun k : Fin 7 => (Sum.inl (k,some (i,none)) : Arc g)
  have inj : Function.Injective f := fun _ _ he => congrArg Prod.fst (Sum.inl.inj he)
  have he : outEdges (graph g) {a i} = insert (.inr (i,none)) (univ.image f) := by
    ext e
    rcases e with ⟨k,_ | ⟨j,_ | (_|_)⟩⟩ | ⟨j,_ | (_|_)⟩ <;>
      simp [graph,ends,bundle,a,b,c,d,q,t,f,eq_comm]
  have h : (outEdges (graph g) {a i}).card = 8 := by
    rw [he,card_insert_of_notMem (by simp [f]),card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  exact ⟨dicut_of_out (singleton_source i).2.1 (card_pos.mp (by rw [h]; decide)),h⟩

theorem eligible (i : Fin g) (o : Vertex g) (ho : o ≠ a i) :
    Eligible (graph g) o (chain i) := by
  have ho' : outEdges (graph g) (chain i) = {.inr (i,none),.inr (i,some false)} := by
    ext e
    rcases e with ⟨k,_ | ⟨j,_ | (_|_)⟩⟩ | ⟨j,_ | (_|_)⟩ <;>
      simp [graph,ends,bundle,chain,a,b,c,d,q,t]
  have hi : outEdges (graph g).rev (chain i) = {.inr (i,some true)} := by
    ext e
    rcases e with ⟨k,_ | ⟨j,_ | (_|_)⟩⟩ | ⟨j,_ | (_|_)⟩ <;>
      simp [graph,Net.rev,ends,bundle,chain,a,b,c,d,q,t]
  have h₂ : (outEdges (graph g) (chain i)).card = 2 := by simp [ho']
  refine ⟨shore_of_out (D := graph g) (card_pos.mp (by rw [h₂]; decide)),?_,?_,true,h₂,
    {a i},singleton_subset_iff.mpr (by simp [chain]),singleton_source i,by simpa using ho⟩
  · exact one_lt_card.mpr ⟨a i,by simp [chain],b i,by simp [chain],by simp [a,b]⟩
  rw [boundary_size,h₂,hi,card_singleton]

theorem separate_chains {i j : Fin g} (he : i ≠ j) : Disjoint (chain i) (chain j) := by
  simp [chain,a,b,c,d,he.symm]

theorem many_shores (o : Vertex g) :
    ∃ F : Finset (Finset (Vertex g)), g ≤ F.card + 1 ∧
      (∀ Q ∈ F, Eligible (graph g) o Q) ∧ ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P := by
  let I := univ.filter fun i : Fin g => o ≠ a i
  have small : (univ.filter fun i : Fin g => ¬o ≠ a i).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    have he : a i = a j :=
      (not_not.mp (mem_filter.mp hi).2).symm.trans (not_not.mp (mem_filter.mp hj).2)
    exact congrArg Prod.fst (Sum.inr.inj he)
  have inj : Function.Injective (chain (g := g)) := by
    intro i j hij
    by_contra hne
    have hi : a i ∈ chain i := by simp [chain]
    exact disjoint_left.mp (separate_chains hne) hi (hij ▸ hi)
  refine ⟨I.image chain,?_,?_,?_⟩
  · have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin g => o ≠ a i)
    rw [card_univ,Fintype.card_fin] at h
    rw [card_image_of_injective _ inj]
    unfold I
    omega
  · intro Q hQ
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hQ
    exact eligible i o (mem_filter.mp hi).2
  intro Q hQ P hP hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hQ
  obtain ⟨j,_,rfl⟩ := mem_image.mp hP
  exact separate_chains fun h => hn (congrArg chain h)

end Coexistence

theorem packing_le_cut {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    {D : Net V A} {k : ℕ} (h : Packs D k) : Lower D k := by
  obtain ⟨col,hc⟩ := h
  intro U hu
  choose f hf he using hc U hu
  have hi : Function.Injective f := fun i j hij =>
    (he i).symm.trans ((congrArg col hij).trans (he j))
  simpa using card_le_card_of_injOn f (show Set.MapsTo f (univ : Finset (Fin k)) (outEdges D U) from
    fun i _ => hf i) hi.injOn

open Coexistence in
theorem eligible_full_packing (g : ℕ) (hg : 2 ≤ g) :
    (∀ e, (graph g).tail e ≠ (graph g).head e) ∧ EdgeConn (graph g) 3 ∧
    MinimumCut (graph g) 8 ∧ Packs (graph g) 8 ∧ (∀ k, Packs (graph g) k → k ≤ 8) ∧
    (6 ≤ g → ∀ o, Five (graph g) o) := by
  have hp := full (by omega : 0 < g)
  obtain ⟨hd,hc⟩ := star (⟨0,by omega⟩ : Fin g)
  refine ⟨loopless,connected g,⟨packing_le_cut hp,_,hd,hc⟩,hp,
    fun _ hk => (packing_le_cut hk _ hd).trans_eq hc,fun h o => ?_⟩
  obtain ⟨F,hf,he⟩ := many_shores o
  exact ⟨F,by omega,he⟩

end WoodallQuarter
