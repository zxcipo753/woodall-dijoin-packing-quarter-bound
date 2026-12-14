module

public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 2400000

open Finset
open scoped Classical

namespace WoodallQuarter.Partition

variable {S : Type} [Fintype S] [DecidableEq S]

def mass (x : S → ℝ) (X : Finset S) := ∑ s ∈ X, x s
def whole (a : ℝ) : Prop := a ∈ Set.range ((↑) : ℤ → ℝ)

theorem whole_sub {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a-b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i-j,by simp⟩

theorem whole_add {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a+b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j,by simp⟩

omit [Fintype S] in
theorem modular (x : S → ℝ) (X Y : Finset S) :
    mass x (X ∪ Y) + mass x (X ∩ Y) = mass x X + mass x Y :=
  Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := x)

def CrossingBound (g : Finset S → ℤ) : Prop :=
  ∀ X Y, (X ∩ Y).Nonempty → X ∪ Y ≠ univ → g X + g Y ≤ g (X ∩ Y) + g (X ∪ Y)

def feasible (g : Finset S → ℤ) (k : ℕ) (x : S → ℝ) : Prop :=
  (∀ X, (k : ℝ)*g X ≤ mass x X) ∧ mass x univ = (k : ℝ)*g univ

def tight (g : Finset S → ℤ) (k : ℕ) (x : S → ℝ) (X : Finset S) :=
  mass x X = (k : ℝ)*g X

theorem closed_inter {g : Finset S → ℤ} {k : ℕ} {x : S → ℝ}
    (hg : CrossingBound g) (hx : feasible g k x) {X Y : Finset S}
    (hX : tight g k x X) (hY : tight g k x Y) (hn : (X ∩ Y).Nonempty) (hu : X ∪ Y ≠ univ) :
    tight g k x (X ∩ Y) := by
  have h : (g X : ℝ) + g Y ≤ (g (X ∩ Y) : ℝ) + g (X ∪ Y) := by
    exact_mod_cast hg X Y hn hu
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  unfold tight at hX hY ⊢
  linarith [hx.1 (X ∩ Y),hx.1 (X ∪ Y),modular x X Y]

def common (F : Finset (Finset S)) : Finset S := univ.filter fun s => ∀ X ∈ F, s ∈ X

@[simp] theorem mem_common {F : Finset (Finset S)} {s : S} :
    s ∈ common F ↔ ∀ X ∈ F, s ∈ X := by simp [common]

theorem common_insert (X : Finset S) (F : Finset (Finset S)) :
    common (insert X F) = common F ∩ X := by ext; simp [and_comm]

-- A pair covering the ground set need not uncross. Inclusion-exclusion
-- in the intersection of the remaining rows handles precisely that case.
theorem whole_common {g : Finset S → ℤ} {k : ℕ} {x : S → ℝ}
    (hg : CrossingBound g) (hx : feasible g k x) (F : Finset (Finset S))
    (ht : ∀ X ∈ F, tight g k x X) : whole (mass x (common F)) := by
  have integer (X) (h : tight g k x X) : whole (mass x X) :=
    ⟨(k : ℤ)*g X,by rw [Int.cast_mul,Int.cast_natCast]; exact h.symm⟩
  suffices aux : ∀ n : ℕ, ∀ L : Finset (Finset S), L.card < n →
      (∀ X ∈ L, tight g k x X) → whole (mass x (common L)) from
    aux _ F (Nat.lt_succ_self _) ht
  intro n
  induction n with
  | zero => intro L hl; omega
  | succ n ih =>
    intro F hF ht
    rcases F.eq_empty_or_nonempty with rfl|⟨X,hX⟩
    · rw [show common (∅ : Finset (Finset S)) = univ by ext; simp]
      exact integer _ hx.2
    let G := F.erase X
    rcases G.eq_empty_or_nonempty with he|⟨Y,hY⟩
    · have eq : F = {X} := by
        have h : insert X G = F := insert_erase hX
        rw [he] at h
        exact h.symm
      rw [eq,show common {X} = X by ext; simp]
      exact integer X (ht X hX)
    let H := G.erase Y
    have sub : H ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
    have ct : H.card + 1 < F.card := by
      have h₁ : H.card < G.card := card_lt_card (erase_ssubset hY)
      have h₂ : G.card < F.card := card_lt_card (erase_ssubset hX)
      omega
    have sm (Z) (hz : tight g k x Z) : whole (mass x (common H ∩ Z)) := by
      have hlt : (insert Z H).card < F.card := (card_insert_le _ _).trans_lt ct
      have aux : ∀ L : Finset (Finset S), L.card < F.card →
          (∀ W ∈ L, tight g k x W) → whole (mass x (common L)) := by
        intro L hl hL
        exact ih L (by omega) hL
      rw [← common_insert]
      apply aux _ hlt
      intro W hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hz
      exact ht W (sub hw)
    have eq : common F = common H ∩ (X ∩ Y) := by
      have h₁ : insert X (insert Y H) = F := by
        rw [show insert Y H = G from insert_erase hY]
        exact insert_erase hX
      rw [← h₁,common_insert,common_insert]
      ext; simp only [mem_inter]; tauto
    rw [eq]
    have h₁ := ht X hX
    have h₂ := ht Y (mem_erase.mp hY).2
    rcases (X ∩ Y).eq_empty_or_nonempty with he|hn
    · rw [he,inter_empty]
      exact ⟨0,by simp [mass]⟩
    by_cases hu : X ∪ Y = univ
    · have hu' : (common H ∩ X) ∪ (common H ∩ Y) = common H := by
        rw [← Finset.inter_union_distrib_left,hu,inter_univ]
      have hi : (common H ∩ X) ∩ (common H ∩ Y) = common H ∩ (X ∩ Y) := by
        ext; simp only [mem_inter]; tauto
      have he := modular x (common H ∩ X) (common H ∩ Y)
      rw [hu',hi] at he
      rw [show mass x (common H ∩ (X ∩ Y)) = mass x (common H ∩ X) +
          mass x (common H ∩ Y) - mass x (common H) by linarith]
      exact whole_sub (whole_add (sm X h₁) (sm Y h₂))
        (ih H (by omega) (fun W hw => ht W (sub hw)))
    exact sm _ (closed_inter hg hx h₁ h₂ hn hu)

def profile (g : Finset S → ℤ) (k : ℕ) (x : S → ℝ) (s : S) : Finset (Finset S) :=
  univ.filter fun X => tight g k x X ∧ s ∈ X

theorem whole_profile {g : Finset S → ℤ} {k : ℕ} {x : S → ℝ}
    (hg : CrossingBound g) (hx : feasible g k x) (P : Finset (Finset S) → Prop) [DecidablePred P] :
    whole (mass x (univ.filter fun s => P (profile g k x s))) := by
  let F := univ.filter (tight g k x)
  have aux (L : Finset (Finset S)) (hl : L ⊆ F) (W : Finset (Finset S))
      (hw : W ⊆ F) (Q : Finset (Finset S) → Prop) :
      whole (mass x ((common W).filter fun s => Q (L.filter fun X => s ∈ X))) := by
    revert hl W hw Q
    induction L using Finset.induction_on with
    | empty =>
      intro _ W hw Q
      by_cases h : Q ∅
      · simpa [h] using whole_common hg hx W (fun X hX => (mem_filter.mp (hw hX)).2)
      exact ⟨0,by simp [h,mass]⟩
    | @insert X L _ ih =>
      intro hl W hw Q
      have h₁ : L ⊆ F := fun _ he => hl (mem_insert_of_mem he)
      have h₂ : insert X W ⊆ F := insert_subset (hl (mem_insert_self _ _)) hw
      let A := (common W).filter fun s => Q (L.filter fun Y => s ∈ Y)
      let B := (common (insert X W)).filter fun s => Q (L.filter fun Y => s ∈ Y)
      let C := (common (insert X W)).filter fun s => Q (insert X (L.filter fun Y => s ∈ Y))
      have inc : B ⊆ A := by
        unfold B
        rw [common_insert]
        exact filter_subset_filter _ inter_subset_left
      have eq : ((common W).filter fun s => Q ((insert X L).filter fun Y => s ∈ Y)) =
          (A \ B) ∪ C := by
        ext s
        by_cases h : s ∈ X <;> simp [A,B,C,filter_insert,h]
      have hd : Disjoint (A \ B) C := by
        apply disjoint_left.mpr
        intro s hs hc
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
        exact hb (mem_filter.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp ha).2⟩)
      rw [eq,mass,sum_union hd,sum_sdiff_eq_sub inc]
      exact whole_add (whole_sub (ih h₁ W hw Q) (ih h₁ _ h₂ Q))
        (ih h₁ _ h₂ (fun R => Q (insert X R)))
  have eq (s) : profile g k x s = F.filter fun X => s ∈ X := by
    ext X; simp [profile,F]
  have h := aux F (Subset.refl _) ∅ (empty_subset _) P
  have same {U W : Finset S} (hu : whole (mass x U)) (e : U = W) : whole (mass x W) :=
    e ▸ hu
  refine same h ?_
  ext s
  simp [eq]

end WoodallQuarter.Partition
