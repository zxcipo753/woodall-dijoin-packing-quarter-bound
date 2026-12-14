module

public import WoodallQuarter.TightClasses

@[expose] public section

noncomputable section

set_option maxHeartbeats 3200000

open Finset
open scoped Classical

namespace WoodallQuarter.Partition

variable {S : Type} [Fintype S] [DecidableEq S]

abbrev ClassVertex (S : Type) := Bool × Finset (Finset S)

def classes (g : Finset S → ℤ) (k : ℕ) (x y : S → ℝ) : Net (ClassVertex S) S :=
  ⟨fun s => (true,profile g 1 x s),fun s => (false,profile g k y s)⟩

theorem class_flux (D : Net (ClassVertex S) S) (U : Finset (ClassVertex S)) (x : S → ℝ) :
    flux D U x = mass x (univ.filter fun s => D.tail s ∈ U) -
      mass x (univ.filter fun s => D.head s ∈ U) := by
  simp only [flux,signAt,bit,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,mass,sum_filter]

theorem class_integral {g : Finset S → ℤ} {k : ℕ} {x z : S → ℝ}
    (hg : CrossingBound g) (hz : ∀ s, z s = 0 ∨ z s = 1)
    (hx : feasible g 1 x) (hy : feasible g k (z-x)) : Integral (classes g k x (z-x)) x := by
  intro U
  rw [class_flux]
  apply whole_sub
  · exact whole_profile hg hx (fun P => (true,P) ∈ U)
  let W := univ.filter fun s => (false,profile g k (z-x) s) ∈ U
  have integer : whole (mass z W) := by
    have eq (s) : z s = if z s = 1 then 1 else 0 := by rcases hz s with h|h <;> simp [h]
    unfold mass
    rw [sum_congr rfl (fun s _ => eq s),sum_boole]
    exact ⟨_,Int.cast_natCast _⟩
  have upper : whole (mass (z-x) W) := whole_profile hg hy (fun P => (false,P) ∈ U)
  have eq : mass x W = mass z W - mass (z-x) W := by
    simp only [mass,Pi.sub_apply,sum_sub_distrib,sub_sub_cancel]
  change whole (mass x W)
  rw [eq]
  exact whole_sub integer upper

theorem preserves {g : Finset S → ℤ} {k : ℕ} {x y d : S → ℝ}
    (hd : ∀ U, flux (classes g k x y) U d = 0) :
    (∀ X, tight g 1 x X → mass d X = 0) ∧ (∀ X, tight g k y X → mass d X = 0) := by
  constructor
  · intro X hX
    let U := univ.filter fun v : ClassVertex S => v.1 = true ∧ X ∈ v.2
    have h := hd U
    rw [class_flux] at h
    have lhs : (univ.filter fun s => (classes g k x y).tail s ∈ U) = X := by
      ext s; simp [classes,U,profile,hX]
    have rhs : (univ.filter fun s => (classes g k x y).head s ∈ U) = ∅ := by
      ext s; simp [classes,U]
    rw [lhs,rhs] at h
    simpa [mass] using h
  intro X hX
  let U := univ.filter fun v : ClassVertex S => v.1 = false ∧ X ∈ v.2
  have h := hd U
  rw [class_flux] at h
  have lhs : (univ.filter fun s => (classes g k x y).tail s ∈ U) = ∅ := by
    ext s; simp [classes,U]
  have rhs : (univ.filter fun s => (classes g k x y).head s ∈ U) = X := by
    ext s; simp [classes,U,profile,hX]
  rw [lhs,rhs] at h
  simpa [mass] using h

-- A finite system has a common positive step in any direction tangent
-- to every tight constraint.
theorem radius {I : Type} [Fintype I] (a b : I → ℝ) (hn : ∀ i, 0 ≤ a i)
    (hz : ∀ i, a i = 0 → b i = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∀ i, 0 ≤ a i + t * b i := by
  let f := fun i => if b i = 0 then 1 else a i / |b i|
  have hp (i) : 0 < f i := by
    unfold f
    split
    · exact one_pos
    rename_i h
    exact div_pos (lt_of_le_of_ne (hn i) (fun e => h (hz i e.symm))) (abs_pos.mpr h)
  obtain ⟨r,hr,hm⟩ := (insert 1 (univ.image f)).exists_min_image id ⟨1,mem_insert_self _ _⟩
  refine ⟨r,?_,fun t ht i => ?_⟩
  · rcases mem_insert.mp hr with h|h
    · rw [h]; exact one_pos
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hp i
  by_cases h : b i = 0
  · simpa only [h,mul_zero,add_zero] using hn i
  have le : r ≤ f i := hm _ (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))
  rw [show f i = a i / |b i| from ite_eq_right h] at le
  have ha : |t * b i| ≤ a i := by
    rw [abs_mul]
    exact (le_div_iff₀ (abs_pos.mpr h)).mp (ht.trans le)
  linarith [neg_le_abs (t * b i)]

omit [Fintype S] [DecidableEq S] in
theorem move (x d : S → ℝ) (t : ℝ) (X : Finset S) :
    mass (fun s => x s + t * d s) X = mass x X + t * mass d X := by
  simp only [mass,sum_add_distrib,mul_sum]

omit [DecidableEq S] in
theorem safe {g : Finset S → ℤ} {k : ℕ} {x d : S → ℝ} (hx : feasible g k x)
    (hn : ∀ s, 0 ≤ x s) (ht : ∀ X, tight g k x X → mass d X = 0)
    (hz : ∀ s, x s = 0 → d s = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      (∀ s, 0 ≤ x s + t*d s) ∧ feasible g k (fun s => x s + t*d s) := by
  classical
  obtain ⟨a,ha,h₁⟩ := radius x d hn hz
  obtain ⟨b,hb,h₂⟩ := radius (fun X => mass x X - (k : ℝ)*g X) (mass d)
    (fun X => sub_nonneg.mpr (hx.1 X)) (fun X h => ht X (sub_eq_zero.mp h))
  refine ⟨min a b,lt_min ha hb,fun t h => ⟨h₁ t (le_min_iff.mp h).1,fun X => ?_,?_⟩⟩
  · rw [move]
    linarith [h₂ t (le_min_iff.mp h).2 X]
  rw [move,ht _ hx.2,hx.2,mul_zero,add_zero]

omit [DecidableEq S] in
theorem closed (g : Finset S → ℤ) (k : ℕ) (f : (S → ℝ) → S → ℝ) (hf : Continuous f) :
    IsClosed {x | feasible g k (f x)} := by
  have cont (X) : Continuous (fun x => mass (f x) X) := by unfold mass; fun_prop
  unfold feasible
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun X => isClosed_le continuous_const (cont X)).inter
    (isClosed_eq (cont univ) continuous_const)

theorem split_base {g : Finset S → ℤ} (hg : CrossingBound g) (k : ℕ) (z : S → ℝ)
    (hz : ∀ s, z s = 0 ∨ z s = 1) (hm : feasible g (k+1) z) :
    ∃ x : S → ℝ, x ∈ Set.Icc 0 z ∧ (∀ s, x s = 0 ∨ x s = 1) ∧
      feasible g 1 x ∧ feasible g k (z-x) := by
  let K := Set.Icc (0 : S → ℝ) z ∩ {x | feasible g 1 x} ∩ {x | feasible g k (z-x)}
  have compact : IsCompact K :=
    (isCompact_Icc.inter_right (closed g 1 id continuous_id)).inter_right
      (closed g k (fun x => z-x) (by fun_prop))
  let a := (k : ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have hka : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let v := fun s => z s / a
  have eq (X) : mass v X = mass z X / a := by simp only [mass,v,sum_div]
  have eq' (X) : mass (z-v) X = mass z X - mass v X := by simp only [mass,Pi.sub_apply,sum_sub_distrib]
  have base (X) : a*g X ≤ mass z X := by simpa only [a,Nat.cast_add,Nat.cast_one] using hm.1 X
  have all : mass z univ = a*g univ := by simpa only [a,Nat.cast_add,Nat.cast_one] using hm.2
  have nonneg (s) : 0 ≤ z s := by rcases hz s with h|h <;> simp [h]
  have start : v ∈ K := by
    refine ⟨⟨⟨fun s => div_nonneg (nonneg s) ha.le,fun s => div_le_self (nonneg s) hka⟩,
      fun X => ?_,?_⟩,fun X => ?_,?_⟩
    · rw [eq,le_div_iff₀ ha,Nat.cast_one,one_mul,mul_comm]; exact base X
    · rw [eq,div_eq_iff ha.ne',all,Nat.cast_one,one_mul,mul_comm]
    · rw [eq',eq,le_sub_comm,div_le_iff₀ ha]
      have h := mul_le_mul_of_nonneg_left (base X) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      unfold a at h ⊢
      linarith
    rw [eq',eq,all,mul_div_cancel_left₀ _ ha.ne']
    unfold a; ring
  let E := fun x : S → ℝ => ∑ s, x s ^ 2
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn ⟨v,start⟩
    (show Continuous E by unfold E; fun_prop).continuousOn
  refine ⟨x,hx.1.1,fun i => ?_,hx.1.2,hx.2⟩
  by_contra hn
  have box : Boxed x := fun s => ⟨hx.1.1.1 s,(hx.1.1.2 s).trans (by rcases hz s with h|h <;> simp [h])⟩
  have hi : 0 < x i ∧ x i < 1 :=
    ⟨lt_of_le_of_ne (box i).1 (fun h => hn (.inl h.symm)),
      lt_of_le_of_ne (box i).2 (fun h => hn (.inr h))⟩
  let D := classes g k x (z-x)
  have integ : Integral D x := class_integral hg hz hx.1.2 hx.2
  obtain ⟨u,hu,hf⟩ := route_of_link (i := i) (fractional_link integ box i hi)
  let d := fun s => u s + (-1) * unitArc i s
  have zero : ∀ U, flux D U d = 0 := fun U => by unfold d; rw [flux_add,hf,flux_unit]; ring
  obtain ⟨h₁,h₂⟩ := preserves zero
  have supp (s) (h : d s ≠ 0) : 0 < x s ∧ x s < 1 := by
    by_cases e : s = i
    · exact e.symm ▸ hi
    by_contra hh
    exact h (by simp [d,unitArc,e,hu s (by simp [hh])])
  obtain ⟨b,hb,hb'⟩ := safe hx.1.2 (fun s => hx.1.1.1 s) h₁
    (fun s h => Classical.byContradiction fun he => (supp s he).1.ne' h)
  obtain ⟨c,hc,hc'⟩ := safe hx.2 (fun s => sub_nonneg.mpr (hx.1.1.2 s)) h₂ (by
    intro s h
    by_contra he
    have hs := supp s he
    change z s - x s = 0 at h
    rcases hz s with hh|hh <;> linarith)
  let r := min b c
  have hr : 0 < r := lt_min hb hc
  have le (t : ℝ) (ht : |t| ≤ r) : E (fun s => x s + t*d s) ≤ E x := by
    obtain ⟨hn',hx'⟩ := hb' t (le_min_iff.mp ht).1
    obtain ⟨hup,hy⟩ := hc' (-t) (by rw [abs_neg]; exact (le_min_iff.mp ht).2)
    apply hmax
    refine ⟨⟨⟨hn',fun s => ?_⟩,hx'⟩,?_⟩
    · have hu' := hup s
      change 0 ≤ z s - x s + -t*d s at hu'
      linarith
    have he : z - (fun s => x s + t*d s) = fun s => (z-x) s + -t*d s := by
      funext s; simp only [Pi.sub_apply]; ring
    change feasible g k (z - (fun s => x s + t*d s))
    rw [he]; exact hy
  have big : E x + E x < E (fun s => x s + r*d s) + E (fun s => x s + (-r)*d s) := by
    unfold E
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro s _; nlinarith [sq_nonneg (r*d s)]
    have he : d i = -1 := by simp [d,unitArc,hu i (by simp)]
    exact ⟨i,mem_univ _,by dsimp only; rw [he]; nlinarith [sq_pos_of_pos hr]⟩
  exact big.not_ge (add_le_add (le r (abs_of_pos hr).le) (le (-r) (by rw [abs_neg,abs_of_pos hr])))

end WoodallQuarter.Partition
