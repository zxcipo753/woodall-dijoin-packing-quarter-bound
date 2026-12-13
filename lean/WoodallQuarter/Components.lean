module

public import WoodallQuarter.DigraphCore

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A : Type} [Fintype V]

def block (D : Net V A) (E : Finset A) (x : V) : Finset V :=
  @Finset.filter V (Linked D E x) (fun _ => Classical.propDecidable _) univ

@[simp] theorem mem_block {D : Net V A} {E : Finset A} {x y : V} :
    y ∈ block D E x ↔ Linked D E x y := by simp [block]

theorem own (D : Net V A) (E : Finset A) (x : V) : x ∈ block D E x :=
  mem_block.mpr fun _ _ => Iff.rfl

theorem block_eq {D : Net V A} {E : Finset A} {x y : V} (h : y ∈ block D E x) :
    block D E y = block D E x := by
  ext z
  rw [mem_block, mem_block]
  have a := mem_block.mp h
  exact ⟨fun b U hu => (a U hu).trans (b U hu), fun b U hu => (a U hu).symm.trans (b U hu)⟩

variable [DecidableEq V]

def parts (D : Net V A) (E : Finset A) : Finset (Finset V) :=
  univ.image (block D E)

theorem part_own (D : Net V A) (E : Finset A) (x : V) : block D E x ∈ parts D E :=
  mem_image_of_mem _ (mem_univ _)

theorem part_ne {D : Net V A} {E : Finset A} {Q : Finset V} (h : Q ∈ parts D E) :
    Q.Nonempty := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  exact ⟨x, own D E x⟩

theorem part_eq {D : Net V A} {E : Finset A} {Q : Finset V} (h : Q ∈ parts D E)
    {x : V} (hx : x ∈ Q) : block D E x = Q := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp h
  exact block_eq hx

theorem part_nested {D : Net V A} {E F : Finset A} (hef : E ⊆ F)
    {P Q : Finset V} (hp : P ∈ parts D E) (hq : Q ∈ parts D F)
    {x : V} (hx : x ∈ P) (hy : x ∈ Q) : P ⊆ Q := by
  rw [← part_eq hp hx, ← part_eq hq hy]
  exact fun _ hv => mem_block.mpr (linked_mono (mem_block.mp hv) hef)

theorem part_closed {D : Net V A} {E : Finset A} {Q : Finset V} (h : Q ∈ parts D E) :
    ClosedOn D E Q := by
  intro e he
  constructor
  · intro ht
    rw [← part_eq h ht]
    exact mem_block.mpr (linked_edge he)
  · intro hh
    rw [← part_eq h hh]
    exact mem_block.mpr fun U hu => (hu e he).symm

theorem part_split {D : Net V A} {E : Finset A} {Q : Finset V} (h : Q ∈ parts D E)
    {U : Finset V} {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) (hu : x ∈ U) (hv : y ∉ U) :
    ∃ e ∈ E, D.tail e ∈ Q ∧ D.head e ∈ Q ∧ Cross D U e := by
  have hl : Linked D E x y := mem_block.mp (by rw [part_eq h hx]; exact hy)
  by_contra! hn
  have hc : ClosedOn D E (Q ∩ U) := by
    intro e he
    have ha := part_closed h e he
    simp only [mem_inter]
    by_cases ht : D.tail e ∈ Q
    · have hb := hn e he ht (ha.mp ht)
      unfold Cross at hb
      tauto
    · tauto
  exact hv (mem_inter.mp ((hl _ hc).mp (mem_inter.mpr ⟨hx, hu⟩))).2

theorem part_internal {D : Net V A} {E : Finset A} {Q : Finset V} (h : Q ∈ parts D E) :
    Internal D Q := by
  rintro W ⟨x, hx⟩ hs
  obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card hs)
  obtain ⟨e, _, he⟩ := part_split h (hs.1 hx) hy hx hn
  exact ⟨e, he⟩

theorem count_merge {D : Net V A} {E F : Finset A} (hef : E ⊆ F)
    {x y : V} (ha : ¬Linked D E x y) (hb : Linked D F x y) :
    (parts D F).card < (parts D E).card := by
  have g : ∀ P : Finset V, ∃ Q, ∀ v ∈ P, P ∈ parts D E → Q = block D F v := by
    intro P
    by_cases hp : P ∈ parts D E
    · obtain ⟨z, hz⟩ := part_ne hp
      refine ⟨block D F z, fun v hv _ => (block_eq (mem_block.mpr (linked_mono ?_ hef))).symm⟩
      apply mem_block.mp
      rw [part_eq hp hz]
      exact hv
    · exact ⟨∅, fun _ _ h => False.elim (hp h)⟩
  choose f hf using g
  have he (v : V) : f (block D E v) = block D F v :=
    hf _ _ (own _ _ v) (part_own _ _ v)
  have eq : parts D F = (parts D E).image f := by
    ext Q
    constructor
    · intro h
      obtain ⟨v, _, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨_, part_own D E v, he v⟩
    · intro h
      obtain ⟨P, hp, rfl⟩ := mem_image.mp h
      obtain ⟨v, hv⟩ := part_ne hp
      rw [hf P v hv hp]
      exact part_own _ _ _
  rw [eq]
  apply lt_of_le_of_ne card_image_le
  intro hn
  have hinj : Set.InjOn f (parts D E) := card_image_iff.mp hn
  have hxy := hinj (part_own D E x) (part_own D E y)
    ((he x).trans ((block_eq (mem_block.mpr hb)).symm.trans (he y).symm))
  exact ha (mem_block.mp (hxy.symm ▸ own D E y))

theorem forest_count [DecidableEq A] (D : Net V A) (E H : Finset A) (o : V)
    (h : ∀ e ∈ H, ∃ U, Cross D U e ∧ ClosedOn D E U ∧
      ∀ j ∈ H, j ≠ e → ¬Cross D U j) :
    H.card + 1 ≤ (parts D E).card := by
  induction H using Finset.induction_on generalizing E with
  | empty =>
    rw [card_empty]
    exact card_pos.mpr ⟨_, part_own D E o⟩
  | @insert e H he ih =>
    obtain ⟨U, hu, hc, _⟩ := h e (mem_insert_self _ _)
    have hlt := count_merge (subset_insert e E) (D := D) (x := D.tail e) (y := D.head e)
      (fun hl => hu (hl U hc)) (linked_edge (mem_insert_self _ _))
    have hs : H.card + 1 ≤ (parts D (insert e E)).card := by
      apply ih
      intro j hj
      obtain ⟨W, hw, a, b⟩ := h j (mem_insert_of_mem hj)
      refine ⟨W, hw, ?_, fun i hi => b i (mem_insert_of_mem hi)⟩
      intro i hi
      rcases mem_insert.mp hi with hei|hi
      · subst i
        exact not_not.mp (b e (mem_insert_self _ _) (by rintro rfl; contradiction))
      · exact a i hi
    rw [card_insert_of_notMem he]
    omega

omit [DecidableEq V] in
theorem switch_cut (D : Net V A) (X Y : Finset V) :
    ∃ Z, ∀ e, Cross D Z e ↔ ¬(Cross D X e ↔ Cross D Y e) := by
  refine ⟨univ.filter fun x => ¬(x ∈ X ↔ x ∈ Y), fun e => ?_⟩
  simp only [Cross, mem_filter, mem_univ, true_and]
  tauto

def Greedy (D : Net V A) (w : A → ℕ) (F T : Finset A) : Prop :=
  T ⊆ F ∧ (∀ e ∈ F, Linked D T (D.tail e) (D.head e)) ∧
  ∀ e ∈ T, ∃ U, Cross D U e ∧ (∀ j ∈ T, j ≠ e → ¬Cross D U j) ∧
    ∀ j ∈ F, w j < w e → ¬Cross D U j

omit [DecidableEq V] in
theorem kruskal [DecidableEq A] (D : Net V A) (w : A → ℕ) (F : Finset A) :
    ∃ T, Greedy D w F T := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|hf
    · exact ⟨∅, by simp [Greedy]⟩
    obtain ⟨e, he, hm⟩ := F.exists_max_image w hf
    obtain ⟨T, ht, hl, hc⟩ := ih _ (erase_ssubset he)
    by_cases h : Linked D T (D.tail e) (D.head e)
    · refine ⟨T, ht.trans (erase_subset _ _), fun j hj => ?_, fun j hj => ?_⟩
      · by_cases ha : j = e
        · subst j; exact h
        · exact hl j (mem_erase.mpr ⟨ha, hj⟩)
      · obtain ⟨U, hu, a, b⟩ := hc j hj
        exact ⟨U, hu, a, fun i hi hw => b i (mem_erase.mpr
          ⟨fun hij => (hm j (mem_erase.mp (ht hj)).2).not_gt (by rw [hij] at hw; exact hw), hi⟩) hw⟩
    unfold Linked at h
    obtain ⟨W,hn⟩ := not_forall.mp h
    obtain ⟨hw,hn'⟩ := Classical.not_imp.mp hn
    have hew : Cross D W e := hn'
    have hw' (i : A) (hi : i ∈ F) (hie : i ≠ e) : ¬Cross D W i :=
      fun h' => h' (hl i (mem_erase.mpr ⟨hie, hi⟩) W hw)
    refine ⟨insert e T, insert_subset he (ht.trans (erase_subset _ _)), ?_, ?_⟩
    · intro j hj
      by_cases ha : j = e
      · subst j
        exact linked_edge (mem_insert_self _ _)
      exact linked_mono (hl j (mem_erase.mpr ⟨ha, hj⟩)) (subset_insert _ _)
    · intro j hj
      rcases mem_insert.mp hj with hje|hj
      · subst j
        refine ⟨W, hew, ?_, fun i hi hi' => hw' i hi (fun hij => hi'.ne (congrArg w hij))⟩
        intro i hi hi'
        exact fun h' => h' (hw i ((mem_insert.mp hi).resolve_left hi'))
      obtain ⟨X, hx, a, b⟩ := hc j hj
      have hj' := mem_erase.mp (ht hj)
      have no (i : A) (hi : i ∈ F) (hij : w i < w j) : i ≠ e := by
        rintro rfl
        exact (hm j hj'.2).not_gt hij
      by_cases hx' : Cross D X e
      · obtain ⟨Z, hz⟩ := switch_cut D X W
        refine ⟨Z, (hz j).mpr fun ha => hw' j hj'.2 hj'.1 (ha.mp hx), ?_, ?_⟩
        · intro i hi hij ha
          apply (hz i).mp ha
          rcases mem_insert.mp hi with ha'|ha'
          · subst i
            exact iff_of_true hx' hew
          exact iff_of_false (a i ha' hij) (hw' i (mem_erase.mp (ht ha')).2 (mem_erase.mp (ht ha')).1)
        · intro i hi hij ha
          have hi' := no i hi hij
          exact (hz i).mp ha (iff_of_false (b i (mem_erase.mpr ⟨hi', hi⟩) hij) (hw' i hi hi'))
      · refine ⟨X, hx, ?_, fun i hi hij => b i (mem_erase.mpr ⟨no i hi hij, hi⟩) hij⟩
        intro i hi hij
        rcases mem_insert.mp hi with ha|ha
        · subst i; exact hx'
        exact a i ha hij

variable [Fintype A]

theorem connected_spans {D : Net V A} (h : EdgeConn D 3) : Spans D univ := by
  intro x y U hu
  by_contra he
  have hn : Shore U := by
    constructor
    · by_cases hx : x ∈ U
      · exact ⟨x, hx⟩
      · exact ⟨y, by tauto⟩
    · rintro rfl
      simp at he
  have hc := h _ hn
  obtain ⟨e, he'⟩ := card_pos.mp (by omega : 0 < (boundary D U).card)
  exact mem_boundary.mp he' (hu e (mem_univ _))

def light (w : A → ℕ) (t : ℕ) : Finset A := univ.filter fun e => w e ≤ t

def heavy (w : A → ℕ) (t : ℕ) (E : Finset A) : Finset A := E.filter fun e => t < w e

theorem cheap_tree {D : Net V A} (h : EdgeConn D 3) (w : A → ℕ) (o : V) :
    ∃ T, Tree D T ∧ ∀ t, (heavy w t T).card + 1 ≤ (parts D (light w t)).card := by
  classical
  obtain ⟨T, _, a, b⟩ := kruskal D w univ
  refine ⟨T, ⟨fun x y U hu => connected_spans h x y U (fun e he => a e he U hu), ?_⟩, ?_⟩
  · intro e he
    obtain ⟨U, hu, hu', _⟩ := b e he
    exact ⟨U, hu, hu'⟩
  · intro t
    apply forest_count _ _ _ o
    intro e he
    obtain ⟨U, hu, hu', hm⟩ := b e (mem_filter.mp he).1
    exact ⟨U, hu, fun j hj => not_not.mp (hm j (mem_univ _)
      (lt_of_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp he).2)),
      fun j hj => hu' j (mem_filter.mp hj).1⟩

end WoodallQuarter
