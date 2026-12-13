module

public import WoodallQuarter.CycleRounding

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Dual

variable {I V A : Type}

def prob (I : Type) [Fintype I] : Set (I → ℝ) := {m | 0 ≤ m ∧ ∑ i, m i = 1}

theorem prob_compact [Fintype I] : IsCompact (prob I) := by
  have cl : IsClosed (prob I) := by
    unfold prob
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine isCompact_Icc.of_isClosed_subset cl (show prob I ⊆ Set.Icc 0 1 from ?_)
  intro m hm
  exact ⟨hm.1, fun i => (single_le_sum (f := m) (fun j _ => hm.1 j) (mem_univ i)).trans_eq hm.2⟩

theorem prob_convex [Fintype I] : Convex ℝ (prob I) := by
  intro m hm n hn a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hm.1 i)) (mul_nonneg hb (hn.1 i)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hm.2,hn.2,mul_one,hab]

theorem atom [Fintype I] [DecidableEq I] (i : I) :
    (fun j => if j = i then (1 : ℝ) else 0) ∈ prob I :=
  ⟨fun j => by change (0 : ℝ) ≤ if j = i then 1 else 0; split <;> simp,by simp⟩

def residual (x : Bool → A → ℝ) (e : A) : ℝ := 1 - (x true e + x false e)

variable [Fintype A] [DecidableEq A]

def domain (D : Net V A) : Set (Bool → A → ℝ) :=
  Set.Icc 0 1 ∩ residual ⁻¹' TreePoly D

theorem compact (D : Net V A) : IsCompact (domain D) := by
  have h : Set.Finite {x | ∃ T, Tree D T ∧ x = fun e => if e ∈ T then (1 : ℝ) else 0} := by
    apply (Set.finite_range (chip (A := A))).subset
    rintro x ⟨T,_,rfl⟩
    exact ⟨T,rfl⟩
  exact isCompact_Icc.inter_right ((h.isCompact_convexHull ℝ).isClosed.preimage
    (show Continuous (residual (A := A)) by unfold residual; fun_prop))

omit [Fintype A] in
theorem convex (D : Net V A) : Convex ℝ (domain D) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_Icc (𝕜 := ℝ) _ _) hx.1 hy.1 ha hb hab,?_⟩
  have he : residual (a • x + b • y) = a • residual x + b • residual y := by
    funext i
    simp only [residual, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    linarith
  change residual _ ∈ TreePoly D
  rw [he]
  exact (show Convex ℝ (TreePoly D) from convex_convexHull _ _) hx.2 hy.2 ha hb hab

variable [DecidableEq V] [Fintype V]

abbrev Index (D : Net V A) (o : V) := {z : Bool × Finset V // Row (D.dir z.1) o z.2}

def value {D : Net V A} {o : V} (x : Bool → A → ℝ) (j : Index D o) : ℝ :=
  ∑ e ∈ outEdges (D.dir j.val.1) j.val.2, x j.val.1 e

def game {D : Net V A} {o : V} (m : Index D o → ℝ) (x : Bool → A → ℝ) : ℝ :=
  ∑ i, m i * value x i

def Opt {D : Net V A} {o : V} (h : ℝ) : Set (Index D o → ℝ) :=
  prob _ ∩ {m | ∀ x ∈ domain D, game m x ≤ h}

theorem opt_compact {D : Net V A} {o : V} (h : ℝ) : IsCompact (Opt (D := D) (o := o) h) := by
  apply prob_compact.inter_right
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by unfold game; fun_prop) continuous_const

theorem saddle {D : Net V A} {o : V} (hn : Nonempty (Index D o)) (hd : (domain D).Nonempty) :
    ∃ h : ℝ, (∃ x ∈ domain D, ∀ j : Index D o, h ≤ value x j) ∧
      (Opt (D := D) (o := o) h).Nonempty := by
  classical
  have hl (x) (_ : x ∈ domain D) :
      ConvexOn ℝ (prob (Index D o)) (fun m => game m x) := by
    refine ⟨prob_convex,?_⟩
    intro m _ n _ a b _ _ _
    apply le_of_eq
    simp only [game,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hr (m : Index D o → ℝ) (_ : m ∈ prob _) : ConcaveOn ℝ (domain D) (game m) := by
    refine ⟨convex D,?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [game,value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  obtain ⟨m,hm,x,hx,he⟩ := Sion.exists_isSaddlePointOn (f := game (D := D) (o := o))
    (show (prob (Index D o)).Nonempty from ⟨_,atom hn.some⟩) prob_convex prob_compact
    (fun y _ => (show Continuous (fun m : Index D o → ℝ => game m y) by
      unfold game; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun y hy => (hl y hy).quasiconvexOn) (convex D) hd (compact D)
    (fun m _ => (show Continuous (game m) by
      unfold game value; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun n h => (hr n h).quasiconcaveOn)
  refine ⟨game m x,⟨x,hx,fun j => ?_⟩,m,hm,fun y hy => he m hm y hy⟩
  simpa [game] using he _ (atom j) x hx

-- A secondary objective is strictly decreasing in shore size and strictly convex.
def bonus (U : Finset V) : ℝ := ((Fintype.card V : ℝ) - U.card)^2

def shift [DecidableEq I] (m : I → ℝ) (i j k l : I) (a : ℝ) (r : I) : ℝ :=
  m r - (if r = i then a else 0) - (if r = j then a else 0) +
    (if r = k then a else 0) + (if r = l then a else 0)

theorem shift_sum [Fintype I] [DecidableEq I] (m v : I → ℝ) (i j k l : I) (a : ℝ) :
    (∑ r, shift m i j k l a r * v r) = (∑ r, m r * v r) +
      a * (v k + v l - v i - v j) := by
  simp [shift,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem maximal {D : Net V A} {o : V} {h : ℝ} (hne : (Opt (D := D) (o := o) h).Nonempty) :
    ∃ m ∈ Opt (D := D) (o := o) h, ∀ i j k l : Index D o, 0 < m i → 0 < m j →
      (∀ x ∈ domain D, value x k + value x l ≤ value x i + value x j) →
      bonus k.val.2 + bonus l.val.2 ≤ bonus i.val.2 + bonus j.val.2 := by
  classical
  let v := fun i : Index D o => bonus i.val.2
  let f := fun m : Index D o → ℝ => ∑ i, m i * v i
  obtain ⟨m,hm,hh⟩ := (opt_compact h).exists_isMaxOn hne
    (show Continuous f by unfold f; fun_prop).continuousOn
  refine ⟨m,hm,fun i j k l hi hj hv => ?_⟩
  let a := min (m i) (m j) / 2
  have ha : 0 < a := half_pos (lt_min hi hj)
  have h₁ : 2*a ≤ m i := by unfold a; linarith [min_le_left (m i) (m j)]
  have h₂ : 2*a ≤ m j := by unfold a; linarith [min_le_right (m i) (m j)]
  have hn : shift m i j k l a ∈ Opt h := by
    refine ⟨⟨fun r => ?_,?_⟩,fun x hx => ?_⟩
    · have hm' : 0 ≤ m r := hm.1.1 r
      change 0 ≤ shift _ _ _ _ _ _ _
      have h₃ : 0 ≤ m r - (if r = i then a else 0) - (if r = j then a else 0) := by
        split_ifs <;> grind
      unfold shift
      exact add_nonneg (add_nonneg h₃ (by split <;> linarith)) (by split <;> linarith)
    · have hs := shift_sum m (fun _ => 1) i j k l a
      simp only [mul_one,hm.1.2] at hs
      linarith
    · unfold game
      rw [shift_sum]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le
        (by linarith [hv x hx]))).trans (hm.2 x hx)
  have h' : f (shift m i j k l a) ≤ f m := hh hn
  unfold f at h'
  rw [shift_sum] at h'
  change v k + v l ≤ v i + v j
  by_contra! hs
  linarith [mul_pos ha (show 0 < v k + v l - v i - v j by linarith)]

omit [DecidableEq A] [Fintype V] in
theorem value_formula {D : Net V A} {o : V} (x : Bool → A → ℝ) (i : Index D o) :
    value x i = ∑ e, signAt (D.dir i.val.1) i.val.2 e * x i.val.1 e :=
  (ideal_flux i.property.2.2 _).symm

def Laminar {D : Net V A} {o : V} (m : Index D o → ℝ) : Prop :=
  (∀ i, 0 < m i → Internal D i.val.2) ∧
  ∀ i j, 0 < m i → 0 < m j → i.val.1 = j.val.1 →
    ¬Disjoint i.val.2 j.val.2 → i.val.2 ⊆ j.val.2 ∨ j.val.2 ⊆ i.val.2

theorem real_uncross {D : Net V A} {o : V} {h : ℝ} (hne : (Opt (D := D) (o := o) h).Nonempty) :
    ∃ m ∈ Opt (D := D) (o := o) h, Laminar m := by
  obtain ⟨m,hm,hmax⟩ := maximal hne
  refine ⟨m,hm,?_,?_⟩
  · rintro ⟨⟨c,U⟩,hr⟩ hi W hw hs
    by_contra! hn
    let G := D.dir c
    change Row G o U at hr
    have hc (e) (ht : G.tail e ∈ U) (hh : G.head e ∈ U) : G.tail e ∈ W ↔ G.head e ∈ W := by
      cases c
      · exact (not_not.mp (hn e hh ht)).symm
      exact not_not.mp (hn e ht hh)
    have hw' : Row G o W :=
      ⟨hw,fun ho => hr.2.1 (hs.1 ho), fun e he => (hc e (hr.2.2 e (hs.1 he)) (hs.1 he)).mpr he⟩
    let i : Index D o := ⟨(c,U),hr⟩
    let k : Index D o := ⟨(c,W),hw'⟩
    have sub : outEdges G W ⊆ outEdges G U := by
      intro e he
      obtain ⟨ht,hh⟩ := mem_out.mp he
      exact mem_out.mpr ⟨hs.1 ht, fun h' => hh ((hc e (hs.1 ht) h').mp ht)⟩
    have he := hmax i i k k hi hi (fun x hx => by
      have ha : value x k ≤ value x i := sum_le_sum_of_subset_of_nonneg sub
        (fun e _ _ => hx.1.1 c e)
      exact add_le_add ha ha)
    change bonus W + bonus W ≤ bonus U + bonus U at he
    have h₁ : (W.card : ℝ) < U.card := by exact_mod_cast card_lt_card hs
    have h₂ : (U.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ U
    unfold bonus at he
    nlinarith [sq_pos_of_pos (sub_pos.mpr h₁),mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁.le)]
  · rintro ⟨⟨c,U⟩,hu⟩ ⟨⟨d,W⟩,hw⟩ hi hj he hn
    change c = d at he
    subst d
    change ¬Disjoint U W at hn
    change U ⊆ W ∨ W ⊆ U
    by_contra! h'
    have hi' : (U ∩ W).Nonempty := by
      by_contra hh
      exact hn (disjoint_left.mpr fun v ha hb => hh ⟨v,mem_inter.mpr ⟨ha,hb⟩⟩)
    let i : Index D o := ⟨(c,U),hu⟩
    let j : Index D o := ⟨(c,W),hw⟩
    let k : Index D o := ⟨(c,U ∩ W),hi',fun ha => hu.2.1 (mem_inter.mp ha).1,
      fun e ha => mem_inter.mpr ⟨hu.2.2 e (mem_inter.mp ha).1,hw.2.2 e (mem_inter.mp ha).2⟩⟩
    let l : Index D o := ⟨(c,U ∪ W),hu.1.mono subset_union_left,
      fun ha => (mem_union.mp ha).elim hu.2.1 hw.2.1,fun e ha =>
        (mem_union.mp ha).elim (fun h => mem_union_left _ (hu.2.2 e h))
          (fun h => mem_union_right _ (hw.2.2 e h))⟩
    have hbit (v) : bit (U ∩ W) v + bit (U ∪ W) v = bit U v + bit W v := by
      by_cases hu' : v ∈ U <;> by_cases hw' : v ∈ W <;> simp [bit,hu',hw']
    have hdom (x) (_ : x ∈ domain D) : value x k + value x l ≤ value x i + value x j := by
      simp only [value_formula,← sum_add_distrib]
      apply sum_le_sum
      intro e _
      dsimp only [i,j,k,l,signAt]
      rw [← add_mul,← add_mul]
      exact le_of_eq (congrArg (· * x c e) (by
        linarith [hbit ((D.dir c).tail e),hbit ((D.dir c).head e)]))
    have a := hmax i j k l hi hj hdom
    change bonus (U ∩ W) + bonus (U ∪ W) ≤ bonus U + bonus W at a
    have ha : ((U ∩ W).card : ℝ) < U.card := by
      exact_mod_cast card_lt_card (show U ∩ W ⊂ U from
        ⟨inter_subset_left,fun hh => h'.1 (hh.trans inter_subset_right)⟩)
    have hb : ((U ∩ W).card : ℝ) < W.card := by
      exact_mod_cast card_lt_card (show U ∩ W ⊂ W from
        ⟨inter_subset_right,fun hh => h'.2 (hh.trans inter_subset_left)⟩)
    have hc : ((U ∪ W).card : ℝ) = U.card + (W.card : ℝ) - (U ∩ W).card := by
      apply eq_sub_of_add_eq
      exact_mod_cast card_union_add_card_inter U W
    unfold bonus at a
    rw [hc] at a
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

end Dual
end WoodallQuarter
