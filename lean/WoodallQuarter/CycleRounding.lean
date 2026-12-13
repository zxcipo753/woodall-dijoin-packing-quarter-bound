module

public import WoodallQuarter.CycleApproximation
public import WoodallQuarter.Fractional

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A : Type} [DecidableEq V] [Fintype A]

def Boxed (x : A → ℝ) : Prop := ∀ e, 0 ≤ x e ∧ x e ≤ 1

theorem integral_floor (D : Net V A) (x : A → ℝ) :
    Integral D (fun e => (⌊x e⌋ : ℝ)) := by
  intro U
  refine ⟨∑ e, ((if D.tail e ∈ U then 1 else 0) - (if D.head e ∈ U then 1 else 0)) * ⌊x e⌋,?_⟩
  rw [Int.cast_sum,flux]
  apply sum_congr rfl
  intro e _
  by_cases ht : D.tail e ∈ U <;> by_cases hh : D.head e ∈ U <;> simp [signAt,bit,ht,hh]

variable [DecidableEq A]

theorem fractional_link {D : Net V A} {x : A → ℝ} (hx : Integral D x) (hb : Boxed x)
    (i : A) (hi : 0 < x i ∧ x i < 1) :
    Linked D ((univ.filter fun e => 0 < x e ∧ x e < 1).erase i) (D.tail i) (D.head i) := by
  intro U hu
  by_contra hn
  have hc : Cross D U i := hn
  have h : flux D U x - flux D U (fun e => (⌊x e⌋ : ℝ)) = signAt D U i * x i := by
    unfold flux
    rw [← sum_sub_distrib,sum_eq_single i]
    · dsimp only
      rw [Int.floor_eq_zero_iff.mpr ⟨hi.1.le,hi.2⟩]
      simp
    · intro e _ he
      by_cases h' : 0 < x e ∧ x e < 1
      · have hl := hu e (mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,h'⟩⟩)
        rw [sign_zero.mpr (show ¬Cross D U e from fun a => a hl)]
        simp
      have : x e = 0 ∨ x e = 1 := by have := hb e; grind
      rcases this with he'|he' <;> simp [he']
    · simp
  obtain ⟨m,hm⟩ := hx U
  obtain ⟨n,hn'⟩ := integral_floor D x U
  rw [← hm,← hn'] at h
  have h' : ∃ a : ℤ, (a : ℝ) = x i := by
    unfold signAt bit at h
    unfold Cross at hc
    by_cases ht : D.tail i ∈ U
    · have hh : D.head i ∉ U := by tauto
      exact ⟨m-n,by simpa [ht,hh] using h⟩
    have hh : D.head i ∈ U := by tauto
    simp [ht,hh] at h
    exact ⟨n-m,by push_cast; linarith⟩
  obtain ⟨a,ha⟩ := h'
  rw [← ha] at hi
  have h₁ : 0 < a := by exact_mod_cast hi.1
  have h₂ : a < 1 := by exact_mod_cast hi.2
  omega

omit [DecidableEq A] in
theorem small_step {x z : A → ℝ} (hb : Boxed x)
    (hz : ∀ e, z e ≠ 0 → 0 < x e ∧ x e < 1) :
    ∃ r : ℝ, 0 < r ∧ Boxed (fun e => x e + r * z e) ∧ Boxed (fun e => x e + (-r) * z e) := by
  let d := fun e => if z e = 0 then 1 else min (x e) (1 - x e) / |z e|
  have hd (e) : 0 < d e := by
    unfold d
    split
    · exact one_pos
    rename_i h
    exact div_pos (lt_min (hz e h).1 (sub_pos.mpr (hz e h).2)) (abs_pos.mpr h)
  let L := insert 1 (univ.image d)
  obtain ⟨r,hr,hm⟩ := L.exists_min_image id ⟨_,mem_insert_self _ _⟩
  have hp : 0 < r := by
    rcases mem_insert.mp hr with he|he
    · rw [he]; exact one_pos
    obtain ⟨e,_,rfl⟩ := mem_image.mp he
    exact hd e
  have ha (e) : |r * z e| ≤ min (x e) (1-x e) := by
    by_cases he : z e = 0
    · rw [he,mul_zero,abs_zero]
      exact le_min (hb e).1 (sub_nonneg.mpr (hb e).2)
    have he' : r ≤ d e := hm _ (mem_insert_of_mem (mem_image_of_mem d (mem_univ e)))
    rw [abs_mul,abs_of_pos hp]
    apply (le_div_iff₀ (abs_pos.mpr he)).mp
    simpa [d,he] using he'
  have bound (e) := (le_min_iff.mp (ha e))
  refine ⟨r,hp,fun e => ?_,fun e => ?_⟩ <;>
    constructor <;> linarith [(bound e).1,(bound e).2,le_abs_self (r*z e),neg_le_abs (r*z e)]

variable [Fintype V]

theorem boundary_rounding {D : Net V A} {x : A → ℝ} (hx : Integral D x) (hb : Boxed x) :
    ∃ col : A → Bool, ∀ U, flux D U (fun e => if col e then 1 else 0) = flux D U x := by
  let K := Set.Icc (0 : A → ℝ) 1 ∩ {y | ∀ U, flux D U y = flux D U x}
  have hc : IsCompact K := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq (by unfold flux; fun_prop) continuous_const
  have hne : x ∈ K := ⟨⟨fun e => (hb e).1, fun e => (hb e).2⟩, fun _ => rfl⟩
  let g := fun y : A → ℝ => ∑ e, y e ^ 2
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hne⟩ (show Continuous g by unfold g; fun_prop).continuousOn
  have hyb : Boxed y := fun e => ⟨hy.1.1 e,hy.1.2 e⟩
  have hyi : Integral D y := fun U => by rw [hy.2 U]; exact hx U
  have binary (i : A) : y i = 0 ∨ y i = 1 := by
    by_contra hn
    have hi : 0 < y i ∧ y i < 1 := by have := hyb i; grind
    obtain ⟨v,hv,hf⟩ := route_of_link (i := i) (fractional_link hyi hyb i hi)
    let z := fun e => v e + (-1) * unitArc i e
    have hz : ∀ U, flux D U z = 0 := fun U => by unfold z; rw [flux_add,hf,flux_unit]; ring
    have hz' (e) (he : z e ≠ 0) : 0 < y e ∧ y e < 1 := by
      by_cases h : e = i
      · exact h.symm ▸ hi
      by_contra h'
      exact he (by simp [z,unitArc,h,hv e (by simp [h'])])
    obtain ⟨r,hr,h₁,h₂⟩ := small_step hyb hz'
    have le (a : ℝ) (h : Boxed (fun e => y e + a * z e)) : g (fun e => y e + a * z e) ≤ g y :=
      hm ⟨⟨fun e => (h e).1,fun e => (h e).2⟩,fun U => by rw [flux_add,hz,mul_zero,add_zero,hy.2 U]⟩
    have a := le r h₁
    have b := le (-r) h₂
    have bigger : g y + g y < g (fun e => y e + r * z e) + g (fun e => y e + (-r) * z e) := by
      unfold g
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_lt_sum
      · intro e _
        nlinarith [sq_nonneg (r * z e)]
      · have hi' : z i = -1 := by simp [z,unitArc,hv i (by simp)]
        exact ⟨i,mem_univ _,by dsimp only; rw [hi']; nlinarith [sq_pos_of_pos hr]⟩
    exact bigger.not_ge (add_le_add a b)
  refine ⟨fun e => decide (y e = 1),fun U => ?_⟩
  have he : (fun e => if decide (y e = 1) then (1 : ℝ) else 0) = y := by
    funext e
    rcases binary e with h|h <;> simp [h]
  rw [he,hy.2 U]

theorem reserve_coloring {D : Net V A} {o : V} {s : ℕ} {p : A → ℝ} {a : Bool → A → ℝ}
    (h : Reserve D o s p a) : ∃ col, Requests D o (s / 4 + 1) col := by
  let c := fun e => (a true e + 1 - a false e) / 2
  obtain ⟨x,hx,hb⟩ := cycle_approximation h.1 c
  have bounds (e) : a true e ≤ x e ∧ a false e ≤ 1 - x e := by
    have h' := abs_le.mp (hb e)
    unfold c at h'
    constructor <;> linarith [h.2.2.1 e]
  have box : Boxed x := fun e => ⟨(h.2.1 true e).trans (bounds e).1, by
    linarith [(bounds e).2,h.2.1 false e]⟩
  obtain ⟨col,hcol⟩ := boundary_rounding hx box
  let y := fun e => if col e then (1 : ℝ) else 0
  refine ⟨col,fun d U hu => ?_⟩
  let E := outEdges (D.dir d) U
  let r := fun (z : A → ℝ) e => if d then z e else 1-z e
  have he : (∑ e ∈ E, r y e) = ∑ e ∈ E, r x e := by
    have hg : flux (D.dir d) U y = flux (D.dir d) U x := by
      cases d
      · change flux D.rev U y = flux D.rev U x
        rw [flux_rev,flux_rev]
        exact congrArg Neg.neg (hcol U)
      exact hcol U
    rw [ideal_flux hu.2.2,ideal_flux hu.2.2] at hg
    change (∑ e ∈ E, y e) = ∑ e ∈ E, x e at hg
    by_cases hd : d = true
    · simp only [r,ite_eq_left hd]
      exact hg
    simp only [r,ite_eq_right hd,sum_sub_distrib,hg]
  have hc : (((E.filter fun e => col e = d).card : ℕ) : ℝ) = ∑ e ∈ E, r y e := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro e _
    cases d <;> cases hh : col e <;> simp [r,y,hh]
  have hlt : (s : ℝ) / 4 < ((E.filter fun e => col e = d).card : ℝ) := by
    rw [hc,he]
    refine lt_of_lt_of_le (h.2.2.2 d U hu) (sum_le_sum fun e _ => ?_)
    cases d
    · exact (bounds e).2
    exact (bounds e).1
  have hn : s < (E.filter fun e => col e = d).card * 4 := by
    exact_mod_cast (div_lt_iff₀ (by norm_num : (0:ℝ)<4)).mp hlt
  change _ ≤ (E.filter fun e => col e = d).card
  omega

end WoodallQuarter
