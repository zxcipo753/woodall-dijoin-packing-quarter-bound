module

public import WoodallQuarter.SplitBase
public import WoodallQuarter.Residual

@[expose] public section

noncomputable section

set_option maxHeartbeats 3000000

open Finset
open scoped Classical

namespace WoodallQuarter.Incidence

open WoodallQuarter.Partition

variable {A S T : Type} [Fintype A] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def lowerRow (f : A → S) (g : A → T) (X : Finset S) : ℤ :=
  ((inside f g univ X).card : ℤ) - (X.card : ℤ) + if X = ∅ ∨ X = univ then 0 else 1

theorem supermodular (f : A → S) (g : A → T) : CrossingBound (lowerRow f g) := by
  intro X Y hn hu
  let I := inside f g univ
  have sub : I X ∪ I Y ⊆ I (X ∪ Y) := by
    intro t ht
    apply mem_inside.mpr
    intro e he h
    rcases mem_union.mp ht with h'|h'
    · exact mem_union_left _ (mem_inside.mp h' e he h)
    exact mem_union_right _ (mem_inside.mp h' e he h)
  have sub' : I X ∩ I Y ⊆ I (X ∩ Y) := by
    intro t ht
    apply mem_inside.mpr
    intro e he h
    exact mem_inter.mpr ⟨mem_inside.mp (mem_inter.mp ht).1 e he h,mem_inside.mp (mem_inter.mp ht).2 e he h⟩
  have a := card_le_card sub
  have b := card_le_card sub'
  have c := card_union_add_card_inter (I X) (I Y)
  have d := card_union_add_card_inter X Y
  have he := hn.ne_empty
  have hi : X ∩ Y ≠ univ := fun h => hu (eq_univ_of_forall fun x =>
    mem_union_left _ (mem_inter.mp (show x ∈ X ∩ Y by rw [h]; exact mem_univ x)).1)
  have hh : X ∪ Y ≠ ∅ := (hn.mono (inter_subset_left.trans subset_union_left)).ne_empty
  unfold lowerRow
  dsimp only [I] at a b c
  simp only [he,hi,hh,hu,false_or,ite_false]
  split_ifs <;> omega

theorem all_inside (f : A → S) (g : A → T) :
    inside f g univ univ = univ := eq_univ_of_forall fun _ => mem_inside.mpr fun _ _ _ => mem_univ _

def active (f : A → S) := univ.filter fun s => deg f univ s = 4

def costBound (f : A → S) (g : A → T) : Prop :=
  ∀ X : Finset S, Shore X → 3 * (inside f g univ X).card + 3 ≤
    3*X.card + (X ∩ active f).card

omit [Fintype T] [DecidableEq T] in
theorem degree_sum {f : A → S} (hs : ∀ s, deg f univ s = 3 ∨ deg f univ s = 4)
    (X : Finset S) : (∑ s ∈ X, deg f univ s) = 3*X.card + (X ∩ active f).card := by
  have eq (s) : deg f univ s = 3 + if s ∈ active f then 1 else 0 := by
    rcases hs s with h|h <;> simp [active,h]
  have hh : X.filter (· ∈ active f) = X ∩ active f := by ext; simp
  simp_rw [eq]
  rw [sum_add_distrib,sum_boole,hh,sum_const]
  simp [mul_comm]

theorem normalized_bound {f : A → S} {g : A → T} (hs : ∀ s, deg f univ s = 3 ∨ deg f univ s = 4)
    (ht : ∀ t, deg g univ t = 3) (hc : EdgeConn (graph f g) 1) (hl : Lower (graph f g) 3) :
    costBound f g := by
  classical
  intro X hx
  obtain ⟨hi,he,he'⟩ := lifted f g X
  have shore : Shore (liftSet f g X) := by
    obtain ⟨s,hs'⟩ := hx.1
    refine ⟨⟨.inl s,mem_filter.mpr ⟨mem_univ _,hs'⟩⟩,fun h => hx.2 ?_⟩
    rw [← he,h]
    simp [sources]
  have hp := hc _ shore
  rw [← out_eq_boundary hi] at hp
  have hmin := hl _ (dicut_of_out hi (card_pos.mp hp))
  have eq := cut_count hi univ
  rw [univ_inter,he,he',degree_sum hs] at eq
  simp only [ht,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  rw [mul_comm _ 3] at eq
  omega

omit [Fintype S] in
theorem integer_mass (x : S → ℝ) (hx : ∀ s, x s = 0 ∨ x s = 1) (X : Finset S)
    (P : Finset S) (hp : ∀ s, s ∈ P ↔ x s = 1) :
    mass x X = ((X ∩ P).card : ℝ) := by
  have eq : X.filter (· ∈ P) = X ∩ P := by ext; simp
  have he (s) : x s = if s ∈ P then 1 else 0 := by
    simp only [hp]; rcases hx s with h|h <;> simp [h]
  unfold mass
  rw [sum_congr rfl (fun s _ => he s),sum_boole,eq]

theorem initial {f : A → S} {g : A → T} (hs : ∀ s, deg f univ s = 3 ∨ deg f univ s = 4)
    (ht : ∀ t, deg g univ t = 3) (hc : costBound f g) :
    feasible (lowerRow f g) 3 (bit (active f)) := by
  have massEq (X : Finset S) : mass (bit (active f)) X = ((X ∩ active f).card : ℝ) := by
    apply integer_mass
    · intro s; unfold bit; split <;> simp
    intro s; simp [bit]
  have tot : mass (bit (active f)) univ = ((3 : ℕ) : ℝ)*lowerRow f g univ := by
    have h := degree_sum hs univ
    rw [total,← total g,univ_inter,card_univ] at h
    simp only [ht,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
    rw [massEq,univ_inter,lowerRow,all_inside,card_univ,card_univ,ite_eq_left (Or.inr rfl)]
    have eq : ((active f).card : ℤ) =
        3*((Fintype.card T : ℤ) - (Fintype.card S : ℤ) + 0) := by omega
    exact_mod_cast eq
  refine ⟨fun X => ?_,tot⟩
  by_cases hu : X = univ
  · subst X; exact tot.ge
  rw [massEq]
  rcases X.eq_empty_or_nonempty with rfl|hx
  · have h : inside f g univ ∅ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t hh
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < deg g univ t by rw [ht]; decide)
      exact notMem_empty _ (mem_inside.mp hh e (mem_univ _) (mem_filter.mp he).2)
    simp [lowerRow,h]
  rw [lowerRow,ite_eq_right (not_or.mpr ⟨hx.ne_empty,hu⟩)]
  have b := hc X ⟨hx,hu⟩
  have hh : 3*(((inside f g univ X).card : ℤ) - (X.card : ℤ) + 1) ≤ ((X ∩ active f).card : ℤ) := by omega
  exact_mod_cast hh

theorem support {f : A → S} {g : A → T} {x : S → ℝ}
    (h : feasible (lowerRow f g) 1 x) (hx : ∀ s, x s = 0 ∨ x s = 1) :
    let P := univ.filter fun s => x s = 1
    Fintype.card S + P.card = Fintype.card T ∧ Repeats f g P := by
  intro P
  have eq (X) : mass x X = ((X ∩ P).card : ℝ) :=
    integer_mass x hx X P (fun s => by simp [P])
  constructor
  · have a := h.2
    rw [eq,univ_inter,lowerRow,all_inside,card_univ,card_univ,ite_eq_left (Or.inr rfl)] at a
    push_cast at a
    have he : (Fintype.card S : ℝ) + P.card = Fintype.card T := by linarith
    exact_mod_cast he
  intro X hX
  have a := h.1 X
  rw [eq,lowerRow,ite_eq_right (not_or.mpr ⟨hX.1.ne_empty,hX.2⟩)] at a
  push_cast at a
  have he : ((inside f g univ X).card : ℝ) + 1 ≤ (X.card : ℝ) + (X ∩ P).card := by linarith
  exact_mod_cast he

theorem abstract_partition (f : A → S) (g : A → T)
    (hs : ∀ s, deg f univ s = 3 ∨ deg f univ s = 4)
    (ht : ∀ t, deg g univ t = 3) (hc : costBound f g) :
    ∃ P : Fin 3 → Finset S,
      (∀ i, Fintype.card S + (P i).card = Fintype.card T ∧ Repeats f g (P i)) ∧
      ∀ s, deg f univ s = demand (P 0) s + (demand (P 1) s + demand (P 2) s) := by
  let z := bit (active f)
  have hz (s) : z s = 0 ∨ z s = 1 := by unfold z bit; split <;> simp
  obtain ⟨x,xb,hx,h₁,h₂⟩ := split_base (supermodular f g) 2 z hz (initial hs ht hc)
  have minus (u v : S → ℝ) (hu : ∀ s, u s = 0 ∨ u s = 1)
      (hv : ∀ s, v s = 0 ∨ v s = 1) (hb : v ∈ Set.Icc 0 u) (s) :
      (u-v) s = 0 ∨ (u-v) s = 1 := by
    rw [Pi.sub_apply]
    have h : v s ≤ u s := hb.2 s
    rcases hu s with ha|ha <;> rcases hv s with hc'|hc' <;> first | left; linarith | right; linarith
  have hz' := minus z x hz hx xb
  obtain ⟨y,yb,hy,h₃,h₄⟩ := split_base (supermodular f g) 1 (z-x) hz' h₂
  let w := z-x-y
  have hw := minus (z-x) y hz' hy yb
  let P := fun i : Fin 3 => univ.filter fun s => (![x,y,w] i) s = 1
  refine ⟨P,fun i => ?_,fun s => ?_⟩
  · fin_cases i
    · exact support h₁ hx
    · exact support h₃ hy
    exact support h₄ hw
  have test (u : S → ℝ) (hu : ∀ s, u s = 0 ∨ u s = 1) :
      (demand (univ.filter fun t => u t = 1) s : ℝ) = 1 + u s := by
    rcases hu s with h|h
    · simp [demand,h]
    · simp [demand,h]; norm_num
  have eq : (deg f univ s : ℝ) = 3 + z s := by
    rcases hs s with h|h
    · simp [z,bit,active,h]
    · simp [z,bit,active,h]; norm_num
  have result : (deg f univ s : ℝ) = (demand (P 0) s : ℝ) + ((demand (P 1) s : ℝ) + demand (P 2) s) := by
    have a : (demand (P 0) s : ℝ) = 1 + x s := test x hx
    have b : (demand (P 1) s : ℝ) = 1 + y s := test y hy
    have c : (demand (P 2) s : ℝ) = 1 + w s := test w hw
    rw [a,b,c,eq]
    simp only [w,Pi.sub_apply]
    ring
  exact_mod_cast result

end WoodallQuarter.Incidence
