module

public import WoodallQuarter.StrictTree

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Coexistence

variable {g : ℕ}

theorem qualifies (i : Fin g) (o : Vertex g) (ho : o ≠ a i) :
    Strict.EligibleAt (graph g) o 8 (chain i) := by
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
    {a i},⟨singleton_subset_iff.mpr (by simp [chain]),?_⟩,
    ⟨singleton_nonempty _,by simpa using ho,(singleton_source i).2.1⟩,(star i).2,?_⟩
  · exact one_lt_card.mpr ⟨a i,by simp [chain],b i,by simp [chain],by simp [a,b]⟩
  · rw [boundary_size,h₂,hi,card_singleton]
  · intro hs
    have he := hs (show b i ∈ chain i by simp [chain])
    simp [a,b] at he
  · change ((outEdges (graph g) (chain i)).filter fun e => (graph g).tail e ∈ ({a i} : Finset _)).card = 1
    rw [ho',Finset.filter_insert,Finset.filter_singleton]
    simp [graph,ends,a,b]

theorem strict_shores (o : Vertex g) :
    ∃ F : Finset (Finset (Vertex g)), g ≤ F.card + 1 ∧
      (∀ Q ∈ F, Strict.EligibleAt (graph g) o 8 Q) ∧ ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P := by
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
    exact qualifies i o (mem_filter.mp hi).2
  intro Q hQ P hP hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hQ
  obtain ⟨j,_,rfl⟩ := mem_image.mp hP
  exact separate_chains fun h => hn (congrArg chain h)

end Coexistence

namespace Coincident

open Coexistence (Vertex Arc Joint q t a b c d bundle chain label nonconstant separate_chains)

variable {g : ℕ}

def ends : Arc g → Vertex g × Vertex g
  | .inl (_,j) => bundle j
  | .inr (i,none) => (a i,t)
  | .inr (i,some false) => (a i,t)
  | .inr (i,some true) => (q,d i)

def graph (g : ℕ) : Net (Vertex g) (Arc g) := ⟨fun e => (ends e).1,fun e => (ends e).2⟩

theorem loopless (e : Arc g) : (graph g).tail e ≠ (graph g).head e := by
  rcases e with ⟨k,_ | ⟨i,_ | (_|_)⟩⟩ | ⟨i,_ | (_|_)⟩ <;>
    simp [graph,ends,bundle,a,b,c,d,q,t]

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
      · exact hn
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
    IsDicut (graph g).rev {d i} ∧ (outEdges (graph g).rev {d i}).card = 8 := by
  let f := fun k : Fin 7 => (Sum.inl (k,some (i,some true)) : Arc g)
  have inj : Function.Injective f := fun _ _ he => congrArg Prod.fst (Sum.inl.inj he)
  have he : outEdges (graph g).rev {d i} = insert (.inr (i,some true)) (univ.image f) := by
    ext e
    rcases e with ⟨k,_ | ⟨j,_ | (_|_)⟩⟩ | ⟨j,_ | (_|_)⟩ <;>
      simp [Net.rev,graph,ends,bundle,a,b,c,d,q,t,f,eq_comm]
  have h : (outEdges (graph g).rev {d i}).card = 8 := by
    rw [he,card_insert_of_notMem (by simp [f]),card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have hd : Ideal (graph g).rev {d i} := by
    intro e
    rcases e with ⟨k,_ | ⟨j,_ | (_|_)⟩⟩ | ⟨j,_ | (_|_)⟩ <;>
      simp [Net.rev,graph,ends,bundle,a,b,c,d,q]
  exact ⟨dicut_of_out hd (card_pos.mp (by rw [h]; decide)),h⟩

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

-- No three-edge boundary can cut even one seven-fold bundle.
theorem same_tail {U : Finset (Vertex g)} (hc : (boundary (graph g) U).card = 3)
    (z : Bool) (hz : (outEdges ((graph g).dir z) U).card = 2) :
    ∀ e ∈ outEdges ((graph g).dir z) U, ∀ f ∈ outEdges ((graph g).dir z) U,
      ((graph g).dir z).tail e = ((graph g).dir z).tail f := by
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
  have sub : outEdges ((graph g).dir z) U ⊆ boundary (graph g) U := by
    rw [← boundary_dir (graph g) z U]
    exact fun _ he => mem_boundary.mpr fun h => (mem_out.mp he).2 (h.mp (mem_out.mp he).1)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (outEdges ((graph g).dir z) U).card by omega)
  have hcross := mem_boundary.mp (sub he)
  rcases e with ⟨k,j⟩|⟨i,r⟩
  · exact (hcross (equal j)).elim
  have hpath : a i ∈ U ↔ d i ∈ U :=
    Iff.trans (equal (some (i,none))) (Iff.trans (equal (some (i,some false)))
      (equal (some (i,some true))))
  have hne : ¬(a i ∈ U ↔ t ∈ U) := by
    intro h
    rcases r with _|(_|_)
    · exact hcross h
    · exact hcross h
    exact hcross (hub.trans (h.symm.trans hpath))
  let f := fun r : Option Bool => (Sum.inr (i,r) : Arc g)
  have inj : Function.Injective f := fun _ _ he' => congrArg Prod.snd (Sum.inr.inj he')
  have eq : univ.image f = boundary (graph g) U := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro r' _
      apply mem_boundary.mpr
      rcases r' with _|(_|_)
      · exact hne
      · exact hne
      exact fun h => hne (hpath.trans (h.symm.trans hub))
    rw [hc,card_image_of_injective _ inj]
    simp
  have shape (x) (hx : x ∈ outEdges ((graph g).dir z) U) :
      x = f none ∨ x = f (some false) ∨ x = f (some true) := by
    obtain ⟨r',_,rfl⟩ := mem_image.mp (eq.symm ▸ sub hx : x ∈ univ.image f)
    rcases r' with _|(_|_) <;> simp
  have lone : f (some true) ∉ outEdges ((graph g).dir z) U := by
    intro hl
    have small : outEdges ((graph g).dir z) U ⊆ {f (some true)} := by
      intro x hx
      rw [mem_singleton]
      have h₁ := mem_out.mp hl
      have h₂ := mem_out.mp hx
      rcases shape x hx with h|h|h
      · rw [h] at h₂
        cases z
        · exact (h₁.2 (hub.mpr h₂.1)).elim
        exact (h₂.2 (hub.mp h₁.1)).elim
      · rw [h] at h₂
        cases z
        · exact (h₁.2 (hub.mpr h₂.1)).elim
        exact (h₂.2 (hub.mp h₁.1)).elim
      exact h
    have := card_le_card small
    rw [card_singleton,hz] at this
    omega
  have fixed (x) (hx : x ∈ outEdges ((graph g).dir z) U) :
      ((graph g).dir z).tail x = ((graph g).dir z).tail (f none) := by
    rcases shape x hx with h|h|h
    · rw [h]
    · rw [h]; cases z <;> rfl
    exact (lone (h ▸ hx)).elim
  exact fun x hx y hy => (fixed x hx).trans (fixed y hy).symm

theorem no_strict (o : Vertex g) (U : Finset (Vertex g)) :
    ¬Strict.EligibleAt (graph g) o 8 U := by
  rintro ⟨_,_,hc,z,hz,W,_,_,_,one⟩
  obtain ⟨e,he⟩ := card_pos.mp (one.symm ▸ Nat.zero_lt_one :
    0 < ((outEdges ((graph g).dir z) U).filter fun x => ((graph g).dir z).tail x ∈ W).card)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  have heq := filter_eq_self.mpr (show ∀ x ∈ outEdges ((graph g).dir z) U,
    ((graph g).dir z).tail x ∈ W from fun x hx => by rw [same_tail hc z hz x hx e h₁]; exact h₂)
  rw [heq,hz] at one
  contradiction

theorem family (g : ℕ) (hg : 2 ≤ g) :
    (∀ e, (graph g).tail e ≠ (graph g).head e) ∧ EdgeConn (graph g) 3 ∧
    MinimumCut (graph g) 8 ∧ Packs (graph g) 8 ∧ (∀ k, Packs (graph g) k → k ≤ 8) ∧
    (6 ≤ g → ∀ o, Five (graph g) o) ∧ (∀ o U, ¬Strict.EligibleAt (graph g) o 8 U) ∧
    ∀ U, (boundary (graph g) U).card = 3 → ∀ z, (outEdges ((graph g).dir z) U).card = 2 →
      ∀ e ∈ outEdges ((graph g).dir z) U, ∀ f ∈ outEdges ((graph g).dir z) U,
        ((graph g).dir z).tail e = ((graph g).dir z).tail f := by
  have hp := full (by omega : 0 < g)
  obtain ⟨hd,hc⟩ := star (⟨0,by omega⟩ : Fin g)
  have eq : (outEdges (graph g) ({d (⟨0,by omega⟩ : Fin g)} : Finset _)ᶜ).card = 8 := by
    rw [out_compl]; exact hc
  refine ⟨loopless,connected g,⟨packing_le_cut hp,_,dicut_rev hd,eq⟩,hp,
    fun _ hk => (packing_le_cut hk _ (dicut_rev hd)).trans_eq eq,?_,no_strict,fun _ => same_tail⟩
  intro h o
  obtain ⟨F,hf,he⟩ := many_shores o
  exact ⟨F,by omega,he⟩

end Coincident
end WoodallQuarter
