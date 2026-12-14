module

public import WoodallQuarter.Incidence

@[expose] public section

noncomputable section

set_option maxHeartbeats 2000000

open Finset
open scoped Classical

namespace WoodallQuarter.Normalize

open WoodallQuarter.Incidence

variable {V A S T : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

def Wide (D : Net V A) : Prop :=
  ∀ X, Shore X → Ideal D X → 3 ≤ (outEdges D X).card

omit [DecidableEq A] in
theorem wide_iff (D : Net V A) : Wide D ↔ EdgeConn D 1 ∧ Lower D 3 := by
  constructor
  · intro h
    refine ⟨fun X hx => ?_,fun X hx => h X hx.1 hx.2.1⟩
    by_contra! hn
    have hz := boundary_size D X
    have := h X hx (ideal_iff.mpr (by omega))
    omega
  rintro ⟨hc,hl⟩ X hx hi
  have hb := hc X hx
  rw [← out_eq_boundary hi] at hb
  exact hl X ⟨hx,hi,card_pos.mp hb⟩

omit [DecidableEq A] in
theorem reversed {D : Net V A} (h : Wide D) : Wide D.rev := by
  obtain ⟨hc,hl⟩ := (wide_iff D).mp h
  exact (wide_iff _).mpr ⟨conn_dir hc false,lower_rev hl⟩

omit [Fintype A] in
theorem three {B : Finset A} {x y z : A} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) : 3 ≤ B.card := by
  have hc : ({x,y,z} : Finset A).card = 3 := card_eq_three.mpr ⟨x,y,z,h₁,h₂,h₃,rfl⟩
  exact hc.symm.le.trans (card_le_card (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))))

def feeder (D : Net V A) (e : A × Fin 3) := if e.2 = 0 then D.tail e.1 else D.head e.1
def height (D : Net V A) := graph (feeder D) Prod.fst

omit [Fintype V] [DecidableEq V] in
theorem height_sinks (e : A) : deg (Prod.fst : A × Fin 3 → A) univ e = 3 := by
  classical
  let f := fun i : Fin 3 => (e,i)
  have eq : univ.filter (fun x : A × Fin 3 => x.1 = e) = univ.image f := by
    ext ⟨a,i⟩; simp [f,eq_comm]
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  unfold deg
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem height_wide {D : Net V A} (h : Wide D) : Wide (height D) := by
  intro U hu hi
  let X := sources U
  let B := outEdges (height D) U
  have head (e : A) (he : Sum.inr e ∈ U) : D.tail e ∈ X ∧ D.head e ∈ X := by
    exact ⟨((selections U).1 _).mpr (hi (e,0) he),((selections U).1 _).mpr (hi (e,1) he)⟩
  have a (e) (he : e ∈ outEdges D X) : (e,0) ∈ B := by
    obtain ⟨ht,hh⟩ := mem_out.mp he
    exact mem_out.mpr ⟨((selections U).1 _).mp ht,fun h' => hh (head e h').2⟩
  have b (e) (he : e ∈ outEdges D.rev X) : (e,1) ∈ B ∧ (e,2) ∈ B := by
    obtain ⟨ht,hh⟩ := mem_out.mp he
    have he' : Sum.inr e ∉ U := fun h' => hh (head e h').1
    exact ⟨mem_out.mpr ⟨((selections U).1 _).mp ht,he'⟩,mem_out.mpr ⟨((selections U).1 _).mp ht,he'⟩⟩
  by_cases hx : X = univ
  · have omitSink : ∃ e : A, Sum.inr e ∉ U := by
      by_contra! hall
      apply hu.2
      apply eq_univ_of_forall
      rintro (v|e)
      · exact ((selections U).1 _).mp (show v ∈ X by rw [hx]; exact mem_univ v)
      exact hall e
    obtain ⟨e,he⟩ := omitSink
    have all (i : Fin 3) : (e,i) ∈ B :=
      mem_out.mpr ⟨((selections U).1 _).mp (show feeder D (e,i) ∈ X by rw [hx]; exact mem_univ _),he⟩
    exact three (by simp) (by simp) (by simp) (all 0) (all 1) (all 2)
  have hX : Shore X := by
    obtain ⟨v,hv⟩ := hu.1
    rcases v with v|e
    · exact ⟨⟨v,((selections U).1 _).mpr hv⟩,hx⟩
    exact ⟨⟨_,(head e hv).1⟩,hx⟩
  by_cases hi' : Ideal D X
  · have inj : Function.Injective (fun e : A => (e,(0 : Fin 3))) := fun _ _ he => congrArg Prod.fst he
    exact (h X hX hi').trans (card_le_card_of_injOn _ (show Set.MapsTo (fun e => (e,(0 : Fin 3)))
      (outEdges D X) B from fun e he => a e he) inj.injOn)
  by_cases hr : Ideal D.rev X
  · have inj : Function.Injective (fun e : A => (e,(1 : Fin 3))) := fun _ _ he => congrArg Prod.fst he
    exact (reversed h X hX hr).trans (card_le_card_of_injOn _ (show Set.MapsTo (fun e => (e,(1 : Fin 3)))
      (outEdges D.rev X) B from fun e he => (b e he).1) inj.injOn)
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt ideal_iff.mpr hr))
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt ideal_iff.mpr hi'))
  exact three (by simp) (by simp) (by simp) (a e he) (b j hj).1 (b j hj).2

theorem height_project {D : Net V A} (hp : Packs (height D) 3) : Packs D 3 := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨fun e => c (e,0),fun X hx i => ?_⟩
  let U := univ.filter fun v : V ⊕ A => Sum.elim (· ∈ X) (fun e => D.head e ∈ X) v
  have ht (e : A) : Sum.inr e ∈ U ↔ D.head e ∈ X := by simp [U]
  have hs (v : V) : Sum.inl v ∈ U ↔ v ∈ X := by simp [U]
  have hi : Ideal (height D) U := by
    rintro ⟨e,k⟩ he
    have hh := (ht e).mp he
    apply (hs (feeder D (e,k))).mpr
    change (if k = 0 then D.tail e else D.head e) ∈ X
    split
    · exact hx.2.1 e hh
    exact hh
  obtain ⟨a,ha⟩ := hx.2.2
  obtain ⟨h₁,h₂⟩ := mem_out.mp ha
  have hne : (a,0) ∈ outEdges (height D) U := mem_out.mpr ⟨(hs _).mpr h₁,mt (ht a).mp h₂⟩
  obtain ⟨⟨e,k⟩,he,hi'⟩ := hc U (dicut_of_out hi ⟨_,hne⟩) i
  obtain ⟨h₃,h₄⟩ := mem_out.mp he
  have hh := mt (ht e).mpr h₄
  have hm : (if k = 0 then D.tail e else D.head e) ∈ X := (hs _).mp h₃
  split at hm
  · rename_i hk
    subst k; exact ⟨e,mem_out.mpr ⟨hm,hh⟩,hi'⟩
  contradiction

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [DecidableEq A] in
theorem source_low {f : A → S} {g : A → T} (h : Wide (graph f g)) (t : T) (s : S) :
    3 ≤ deg f univ s := by
  have hs : Shore ({Sum.inl s} : Finset (S ⊕ T)) :=
    ⟨singleton_nonempty _,fun he => by
      have hmem : (Sum.inr t : S ⊕ T) ∈ ({Sum.inl s} : Finset (S ⊕ T)) := by
        rw [he]; exact mem_univ _
      simp at hmem⟩
  have hi : Ideal (graph f g) {Sum.inl s} := by intro e; simp [graph]
  have eq : outEdges (graph f g) {Sum.inl s} = univ.filter fun e => f e = s := by ext; simp [graph]
  have low := h _ hs hi
  rw [eq] at low; exact low

end WoodallQuarter.Normalize
