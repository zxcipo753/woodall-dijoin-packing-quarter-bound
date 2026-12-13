module

public import Mathlib

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

-- A is the set of arc identities. Quotients may retain inert loop indices.
structure Net (V A : Type) where
  tail : A → V
  head : A → V

variable {V A : Type}

def Net.rev (D : Net V A) : Net V A := ⟨D.head, D.tail⟩

def Net.dir (D : Net V A) (c : Bool) : Net V A :=
  ⟨if c then D.tail else D.head, if c then D.head else D.tail⟩

def Shore [Fintype V] (U : Finset V) : Prop := U.Nonempty ∧ U ≠ univ

def Ideal (D : Net V A) (U : Finset V) : Prop :=
  ∀ e, D.head e ∈ U → D.tail e ∈ U

def Cross (D : Net V A) (U : Finset V) (e : A) : Prop :=
  ¬ (D.tail e ∈ U ↔ D.head e ∈ U)

def ClosedOn (D : Net V A) (F : Finset A) (U : Finset V) : Prop :=
  ∀ e ∈ F, D.tail e ∈ U ↔ D.head e ∈ U

def Linked (D : Net V A) (F : Finset A) (x y : V) : Prop :=
  ∀ U, ClosedOn D F U → (x ∈ U ↔ y ∈ U)

def Spans (D : Net V A) (F : Finset A) : Prop :=
  ∀ x y, Linked D F x y

def Tree (D : Net V A) (T : Finset A) : Prop :=
  Spans D T ∧ ∀ e ∈ T, ∃ U, Cross D U e ∧ ∀ j ∈ T, j ≠ e → ¬Cross D U j

def TreePoly [DecidableEq A] (D : Net V A) : Set (A → ℝ) :=
  convexHull ℝ {x | ∃ T, Tree D T ∧ x = fun e => if e ∈ T then 1 else 0}

def Source (D : Net V A) (S : Finset V) : Prop :=
  S.Nonempty ∧ Ideal D S ∧ ∀ W : Finset V, W.Nonempty → W ⊆ S → Ideal D W → S = W

-- A minimal nonempty ideal is exactly a source strong component.
theorem source_inside {D : Net V A} {U : Finset V}
    (hne : U.Nonempty) (hi : Ideal D U) : ∃ S ⊆ U, Source D S := by
  let F := U.powerset.filter fun S => S.Nonempty ∧ Ideal D S
  obtain ⟨S, hS, hm⟩ := F.exists_min_image card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hne, hi⟩⟩
  obtain ⟨hsub, hn, hd⟩ := mem_filter.mp hS
  refine ⟨S, mem_powerset.mp hsub, hn, hd, fun W hw hs ha => ?_⟩
  exact (eq_of_subset_of_card_le hs (hm W (mem_filter.mpr
    ⟨mem_powerset.mpr (hs.trans (mem_powerset.mp hsub)), hw, ha⟩))).symm

theorem source_strong [DecidableEq V] {D : Net V A} {S : Finset V} (h : Source D S)
    (U : Finset V) (hu : Ideal D U) (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxu : x ∈ U) :
    y ∈ U := by
  have he := h.2.2 (S ∩ U) ⟨x, mem_inter.mpr ⟨hx, hxu⟩⟩ inter_subset_left
    (fun e he => mem_inter.mpr ⟨h.2.1 e (mem_inter.mp he).1, hu e (mem_inter.mp he).2⟩)
  have hy' := hy
  rw [he] at hy'
  exact (mem_inter.mp hy').2

-- This ties the minimal-ideal formulation used in the native gate to directed
-- paths whose vertices all lie in the specified component.
theorem source_iff_paths (D : Net V A) (S : Finset V) :
    Source D S ↔ S.Nonempty ∧ Ideal D S ∧ ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ ∃ e, D.tail e = u ∧ D.head e = v) x y := by
  let E := fun u v => u ∈ S ∧ v ∈ S ∧ ∃ e, D.tail e = u ∧ D.head e = v
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun x hx y hy => ?_⟩
    let W := S.filter fun u => Relation.ReflTransGen E u y
    have hw : W.Nonempty := ⟨y,mem_filter.mpr ⟨hy,.refl⟩⟩
    have hi : Ideal D W := by
      intro e he
      obtain ⟨hh,hp⟩ := mem_filter.mp he
      have ht := h.2.1 e hh
      exact mem_filter.mpr ⟨ht,Relation.ReflTransGen.head ⟨ht,hh,e,rfl,rfl⟩ hp⟩
    have hx' : x ∈ W := h.2.2 W hw (filter_subset _ _) hi ▸ hx
    exact (mem_filter.mp hx').2
  rintro ⟨hne,hi,hpath⟩
  refine ⟨hne,hi,fun W hw hs hW => Subset.antisymm ?_ hs⟩
  have back {u v : V} (h : Relation.ReflTransGen E u v) : v ∈ W → u ∈ W := by
    induction h with
    | refl => exact id
    | tail _ h ih =>
      obtain ⟨_,_,e,rfl,rfl⟩ := h
      exact fun hx => ih (hW e hx)
  obtain ⟨y,hy⟩ := hw
  exact fun x hx => back (hpath x hx y (hs hy)) hy

def Internal (D : Net V A) (U : Finset V) : Prop :=
  ∀ W : Finset V, W.Nonempty → W ⊂ U →
    ∃ e, D.tail e ∈ U ∧ D.head e ∈ U ∧ Cross D W e

def Row (D : Net V A) (o : V) (U : Finset V) : Prop :=
  U.Nonempty ∧ o ∉ U ∧ Ideal D U

def Enters (D : Net V A) (X : Finset V) (e : A) : Prop :=
  D.head e ∈ X ∧ D.tail e ∉ X

def Branch (D : Net V A) (o : V) (T : Finset A) [Fintype V] : Prop :=
  T.card + 1 = Fintype.card V ∧ ∀ X : Finset V, X.Nonempty → o ∉ X →
    ∃ e ∈ T, Enters D X e

theorem linked_mono {D : Net V A} {F G : Finset A} {x y : V}
    (h : Linked D F x y) (hs : F ⊆ G) : Linked D G x y :=
  fun U hu => h U fun e he => hu e (hs he)

theorem linked_edge {D : Net V A} {F : Finset A} {e : A} (h : e ∈ F) :
    Linked D F (D.tail e) (D.head e) := fun _ hu => hu e h

theorem tree_rev {D : Net V A} {T : Finset A} (h : Tree D T) : Tree D.rev T := by
  refine ⟨fun x y U hu => h.1 x y U (fun e he => (hu e he).symm), fun e he => ?_⟩
  obtain ⟨U, hu, hj⟩ := h.2 e he
  exact ⟨U, fun ha => hu ha.symm, fun j h' hn hcross =>
    hj j h' hn fun hy => hcross hy.symm⟩

section Cuts
variable [Fintype A] [DecidableEq V]

def outEdges (D : Net V A) (U : Finset V) : Finset A :=
  univ.filter fun e => D.tail e ∈ U ∧ D.head e ∉ U

def boundary (D : Net V A) (U : Finset V) : Finset A :=
  univ.filter fun e => ¬(D.tail e ∈ U ↔ D.head e ∈ U)

@[simp] theorem mem_out {D : Net V A} {U : Finset V} {e : A} :
    e ∈ outEdges D U ↔ D.tail e ∈ U ∧ D.head e ∉ U := by simp [outEdges]

@[simp] theorem mem_boundary {D : Net V A} {U : Finset V} {e : A} :
    e ∈ boundary D U ↔ Cross D U e := by simp [boundary,Cross]

theorem boundary_rev (D : Net V A) (U : Finset V) :
    boundary D.rev U = boundary D U := by
  ext e
  simp only [mem_boundary, Cross, Net.rev]
  tauto

theorem boundary_dir (D : Net V A) (c : Bool) (U : Finset V) :
    boundary (D.dir c) U = boundary D U := by
  cases c
  · exact boundary_rev D U
  · rfl

theorem boundary_size (D : Net V A) (U : Finset V) :
    (boundary D U).card = (outEdges D U).card + (outEdges D.rev U).card := by
  classical
  have he : boundary D U = outEdges D U ∪ outEdges D.rev U := by
    ext e
    simp only [mem_boundary, Cross, mem_union, mem_out, Net.rev]
    tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun e h g => (mem_out.mp h).2 (mem_out.mp g).1

theorem out_eq_boundary {D : Net V A} {U : Finset V} (hi : Ideal D U) :
    outEdges D U = boundary D U := by
  ext e
  have := hi e
  simp only [mem_out, mem_boundary, Cross]
  tauto

theorem ideal_iff {D : Net V A} {U : Finset V} :
    Ideal D U ↔ (outEdges D.rev U).card = 0 := by
  simp only [card_eq_zero, eq_empty_iff_forall_notMem, mem_out, Net.rev, Ideal]
  grind

variable [Fintype V]

def IsDicut (D : Net V A) (U : Finset V) : Prop :=
  Shore U ∧ Ideal D U ∧ (outEdges D U).Nonempty

def Lower (D : Net V A) (t : ℕ) : Prop :=
  ∀ U, IsDicut D U → t ≤ (outEdges D U).card

def MinimumCut (D : Net V A) (t : ℕ) : Prop :=
  Lower D t ∧ ∃ U, IsDicut D U ∧ (outEdges D U).card = t

theorem minimum_exists {D : Net V A} (hd : ∃ U, IsDicut D U) :
    ∃ t, 0 < t ∧ MinimumCut D t := by
  obtain ⟨W,hw⟩ := hd
  obtain ⟨U,hu,hm⟩ := (univ.filter (IsDicut D)).exists_min_image
    (fun S => (outEdges D S).card) ⟨W,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have h := (mem_filter.mp hu).2
  exact ⟨_,card_pos.mpr h.2.2,fun S hs => hm S (mem_filter.mpr ⟨mem_univ _,hs⟩),U,h,rfl⟩

def EdgeConn (D : Net V A) (k : ℕ) : Prop :=
  ∀ U, Shore U → k ≤ (boundary D U).card

def Dijoin (D : Net V A) (J : Finset A) : Prop :=
  ∀ U, IsDicut D U → ∃ e ∈ J, e ∈ outEdges D U

def Sees (D : Net V A) {k : ℕ} (c : A → Fin k) : Prop :=
  ∀ U, IsDicut D U → ∀ i, ∃ e ∈ outEdges D U, c e = i

def Packs (D : Net V A) (k : ℕ) : Prop := ∃ c : A → Fin k, Sees D c

def Requests (D : Net V A) (o : V) (k : ℕ) (col : A → Bool) : Prop :=
  ∀ c U, Row (D.dir c) o U → k ≤ ((outEdges (D.dir c) U).filter fun e => col e = c).card

def Eligible (D : Net V A) (o : V) (Q : Finset V) : Prop :=
  Shore Q ∧ 2 ≤ Q.card ∧ (boundary D Q).card = 3 ∧
    ∃ c, (outEdges (D.dir c) Q).card = 2 ∧ ∃ S ⊆ Q, Source (D.dir c) S ∧ o ∉ S

def Five (D : Net V A) (o : V) : Prop :=
  ∃ F : Finset (Finset V), 5 ≤ F.card ∧ (∀ Q ∈ F, Eligible D o Q) ∧
    ∀ Q ∈ F, ∀ P ∈ F, Q ≠ P → Disjoint Q P

theorem shore_of_out {D : Net V A} {U : Finset V} (hn : (outEdges D U).Nonempty) :
    Shore U := by
  obtain ⟨e, he⟩ := hn
  obtain ⟨ht, hh⟩ := mem_out.mp he
  exact ⟨⟨_, ht⟩, fun hu => hh (by rw [hu]; exact mem_univ _)⟩

theorem dicut_of_out {D : Net V A} {U : Finset V} (hi : Ideal D U)
    (hn : (outEdges D U).Nonempty) : IsDicut D U := ⟨shore_of_out hn, hi, hn⟩

theorem out_compl (D : Net V A) (U : Finset V) :
    outEdges D Uᶜ = outEdges D.rev U := by
  ext e
  simp [Net.rev, and_comm]

theorem dicut_rev {D : Net V A} {U : Finset V} (h : IsDicut D.rev U) :
    IsDicut D Uᶜ := by
  apply dicut_of_out
  · intro e
    simp only [mem_compl]
    exact mt (h.2.1 e)
  · rw [out_compl]
    exact h.2.2

theorem lower_rev {D : Net V A} {t : ℕ} (h : Lower D t) : Lower D.rev t := by
  intro U hu
  simpa only [out_compl] using h _ (dicut_rev hu)

theorem lower_dir {D : Net V A} {t : ℕ} (h : Lower D t) (c : Bool) : Lower (D.dir c) t := by
  cases c
  · exact lower_rev h
  · exact h

omit [Fintype A] [DecidableEq V] in
theorem row_shore {D : Net V A} {o : V} {U : Finset V} (h : Row D o U) : Shore U :=
  ⟨h.1, fun he => h.2.1 (by rw [he]; exact mem_univ _)⟩

theorem conn_dir {D : Net V A} {n : ℕ} (h : EdgeConn D n) (c : Bool) :
    EdgeConn (D.dir c) n := by
  intro U hu
  rw [boundary_dir]
  exact h U hu

theorem row_cut {D : Net V A} {o : V} {U : Finset V} (h : Row D o U)
    (hc : EdgeConn D 3) : IsDicut D U := by
  refine dicut_of_out h.2.2 ?_
  rw [out_eq_boundary h.2.2]
  exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hc U (row_shore h)))

theorem split_small {D : Net V A} {t : ℕ} (ht : Lower D t) {Q : Finset V}
    (hn : 0 < (boundary D Q).card) (hs : (boundary D Q).card < t) :
    0 < (outEdges D Q).card ∧ 0 < (outEdges D.rev Q).card := by
  have he := boundary_size D Q
  constructor
  · by_contra! h
    have := lower_rev ht Q (dicut_of_out (D := D.rev) (ideal_iff.mpr (Nat.eq_zero_of_le_zero h))
      (card_pos.mp (by omega)))
    omega
  · by_contra! h
    have := ht Q (dicut_of_out (ideal_iff.mpr (Nat.eq_zero_of_le_zero h))
      (card_pos.mp (by omega)))
    omega

theorem packing_iff {D : Net V A} {k : ℕ} (hk : 0 < k) :
    Packs D k ↔ ∃ J : Fin k → Finset A, (∀ i, Dijoin D (J i)) ∧
      ∀ i j, i ≠ j → Disjoint (J i) (J j) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨fun i => univ.filter fun e => c e = i, fun i U hu => ?_, fun i j hn => ?_⟩
    · obtain ⟨e, he, hi⟩ := h U hu i
      exact ⟨e, mem_filter.mpr ⟨mem_univ _, hi⟩, he⟩
    · exact disjoint_left.mpr fun e he hf => hn ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)
  · rintro ⟨J, hj, hd⟩
    have hall : ∀ e, ∃ i, ∀ j, e ∈ J j → i = j := by
      intro e
      by_cases h : ∃ i, e ∈ J i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, fun j h' => Classical.byContradiction fun hn => disjoint_left.mp (hd i j hn) hi h'⟩
      · exact ⟨⟨0, hk⟩, fun j h' => False.elim (h ⟨j, h'⟩)⟩
    choose c hc using hall
    refine ⟨c, fun U hu i => ?_⟩
    obtain ⟨e, he, hm⟩ := hj i U hu
    exact ⟨e, hm, hc _ _ he⟩

end Cuts
end WoodallQuarter
