module

public import WoodallQuarter.Components

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A : Type} [DecidableEq V]

def bit (U : Finset V) (x : V) : ℝ := if x ∈ U then 1 else 0

def signAt (D : Net V A) (U : Finset V) (e : A) : ℝ :=
  bit U (D.tail e) - bit U (D.head e)

theorem sign_zero {D : Net V A} {U : Finset V} {e : A} :
    signAt D U e = 0 ↔ ¬Cross D U e := by
  unfold signAt bit Cross
  split_ifs <;> simp_all

theorem sign_sq {D : Net V A} {U : Finset V} {e : A} (he : Cross D U e) :
    signAt D U e * signAt D U e = 1 := by
  unfold Cross at he
  unfold signAt bit
  split_ifs <;> simp_all

variable [Fintype A]

def flux (D : Net V A) (U : Finset V) (x : A → ℝ) : ℝ := ∑ e, signAt D U e * x e

def Integral (D : Net V A) (x : A → ℝ) : Prop :=
  ∀ U, flux D U x ∈ Set.range ((↑) : ℤ → ℝ)

def Routes (D : Net V A) (T : Finset A) (i : A) (x : A → ℝ) : Prop :=
  (∀ j, j ∉ T → x j = 0) ∧ ∀ U, flux D U x = signAt D U i

theorem flux_add (D : Net V A) (U : Finset V) (x y : A → ℝ) (r : ℝ) :
    flux D U (fun e => x e + r * y e) = flux D U x + r * flux D U y := by
  unfold flux
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem flux_rev (D : Net V A) (U : Finset V) (x : A → ℝ) :
    flux D.rev U x = -flux D U x := by
  simp only [flux,signAt,Net.rev,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem ideal_flux {D : Net V A} {U : Finset V} (h : Ideal D U) (x : A → ℝ) :
    flux D U x = ∑ e ∈ outEdges D U, x e := by
  unfold flux outEdges
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hh : D.head e ∈ U
  · simp [signAt,bit,hh,h e hh]
  by_cases ht : D.tail e ∈ U <;> simp [signAt,bit,ht,hh]

variable [DecidableEq A]

def unitArc (i : A) (j : A) : ℝ := if j = i then 1 else 0

@[simp] theorem flux_unit (D : Net V A) (U : Finset V) (i : A) :
    flux D U (unitArc i) = signAt D U i := by simp [flux,unitArc]

omit [DecidableEq A] in
theorem toggle_integral {D : Net V A} {x : A → ℝ} (hx : Integral D x) (i : A)
    {y : A → ℝ} (hy : ∀ U, flux D U y = signAt D U i) (z : ℤ) :
    Integral D (fun e => x e + (z : ℝ) * y e) := by
  intro U
  obtain ⟨a,ha⟩ := hx U
  rw [flux_add,hy,← ha]
  refine ⟨a + z * ((if D.tail i ∈ U then 1 else 0) - (if D.head i ∈ U then 1 else 0)),?_⟩
  by_cases ht : D.tail i ∈ U <;> by_cases hh : D.head i ∈ U <;> simp [signAt,bit,ht,hh]

theorem route_of_link [Fintype V] {D : Net V A} {T : Finset A} {i : A}
    (h : Linked D T (D.tail i) (D.head i)) : ∃ x, Routes D T i x := by
  let P := fun v => ∃ x : A → ℝ, (∀ j, j ∉ T → x j = 0) ∧
    ∀ U, flux D U x = bit U (D.tail i) - bit U v
  let X := univ.filter P
  have mem (v) : v ∈ X ↔ P v := by simp [X]
  have a : D.tail i ∈ X := (mem _).mpr ⟨fun _ => 0, by simp, by simp [flux]⟩
  have b : ClosedOn D T X := by
    intro j hj
    rw [mem,mem]
    constructor
    · rintro ⟨x,hx,hy⟩
      refine ⟨fun e => x e + 1 * unitArc j e, fun e he => ?_, fun U => ?_⟩
      · simp [hx e he,unitArc,(ne_of_mem_of_not_mem hj he).symm]
      · rw [flux_add,hy,flux_unit,signAt]; ring
    · rintro ⟨x,hx,hy⟩
      refine ⟨fun e => x e + (-1) * unitArc j e, fun e he => ?_, fun U => ?_⟩
      · simp [hx e he,unitArc,(ne_of_mem_of_not_mem hj he).symm]
      · rw [flux_add,hy,flux_unit,signAt]; ring
  obtain ⟨x,hx,hy⟩ := (mem _).mp ((h X b).mp a)
  exact ⟨x,hx,hy⟩

omit [DecidableEq A] in
theorem route_unique_cut {D : Net V A} {T : Finset A} {x : A → ℝ} {i j : A}
    (hr : Routes D T i x) {U : Finset V} (hc : Cross D U j)
    (h : ∀ k ∈ T, k ≠ j → ¬Cross D U k) :
    x j = signAt D U i * signAt D U j := by
  have he := hr.2 U
  unfold flux at he
  rw [sum_eq_single j] at he
  · rw [← he,mul_comm _ (x j),mul_assoc,sign_sq hc,mul_one]
  · intro k _ hkj
    by_cases hk : k ∈ T
    · rw [sign_zero.mpr (h k hk hkj),zero_mul]
    rw [hr.1 _ hk,mul_zero]
  · simp

variable [Fintype V]

def trees (D : Net V A) : Finset (Finset A) := univ.filter (Tree D)

omit [Fintype V] [DecidableEq A] [DecidableEq V] in
@[simp] theorem mem_trees {D : Net V A} {T : Finset A} : T ∈ trees D ↔ Tree D T := by
  simp [trees]

def path (D : Net V A) (T : Finset A) (i : A) : A → ℝ :=
  if h : Tree D T then (route_of_link (i := i) (h.1 (D.tail i) (D.head i))).choose else 0

theorem path_routes {D : Net V A} {T : Finset A} (h : Tree D T) (i : A) :
    Routes D T i (path D T i) := by
  rw [path,dite_eq_left h]
  exact (route_of_link (i := i) (h.1 (D.tail i) (D.head i))).choose_spec

def exchange (i j : A) (T : Finset A) := insert i (T.erase j)

theorem pivot {D : Net V A} {T : Finset A} {i j : A} (ht : Tree D T)
    (hp : path D T i j ≠ 0) :
    j ∈ T ∧ Tree D (exchange i j T) ∧ exchange j i (exchange i j T) = T ∧
      path D (exchange i j T) j i = path D T i j := by
  have hr := path_routes ht i
  have hj : j ∈ T := Classical.byContradiction fun h => hp (hr.1 j h)
  by_cases he : i = j
  · subst i
    unfold exchange
    rw [insert_erase hj,insert_erase hj]
    exact ⟨hj,ht,rfl,rfl⟩
  obtain ⟨X,hx,ha⟩ := ht.2 j hj
  have hs := route_unique_cut hr hx ha
  have hi : Cross D X i := by
    by_contra hn
    exact hp (by rw [hs,sign_zero.mpr hn,zero_mul])
  have hin : i ∉ T := fun h => ha i h he hi
  let K := exchange i j T
  have hi' (e) (h : e ∈ K) (h' : e ≠ i) : ¬Cross D X e := by
    obtain ⟨hb,hc⟩ := mem_erase.mp ((mem_insert.mp h).resolve_left h')
    exact ha e hc hb
  have hk : Tree D K := by
    constructor
    · intro u v U hu
      apply ht.1 u v U
      intro e he'
      by_cases hne : e = j
      · subst e
        by_contra hh
        obtain ⟨Y,hy⟩ := switch_cut D X U
        have hY : ClosedOn D T Y := by
          intro l hl
          apply not_not.mp
          intro h'
          apply (hy l).mp h'
          by_cases hlj : l = j
          · subst l; exact iff_of_true hx hh
          exact iff_of_false (ha l hl hlj) (fun a => a
            (hu l (mem_insert_of_mem (mem_erase.mpr ⟨hlj,hl⟩))))
        have hyi := ht.1 (D.tail i) (D.head i) Y hY
        exact (show Cross D Y i from (hy i).mpr fun h' =>
          h'.mp hi (hu i (mem_insert_self _ _))) hyi
      exact hu e (mem_insert_of_mem (mem_erase.mpr ⟨hne,he'⟩))
    · intro e he'
      rcases mem_insert.mp he' with h'|h'
      · subst e; exact ⟨X,hi,hi'⟩
      obtain ⟨hej,het⟩ := mem_erase.mp h'
      obtain ⟨W,hw,hb⟩ := ht.2 e het
      by_cases hwi : Cross D W i
      · obtain ⟨Y,hy⟩ := switch_cut D X W
        refine ⟨Y,(hy e).mpr fun h => ha e het hej (h.mpr hw), fun l hl hle hm => ?_⟩
        apply (hy l).mp hm
        rcases mem_insert.mp hl with hli|hli
        · subst l; exact iff_of_true hi hwi
        exact iff_of_false (ha l (mem_erase.mp hli).2 (mem_erase.mp hli).1)
          (hb l (mem_erase.mp hli).2 hle)
      refine ⟨W,hw,fun l hl hle => ?_⟩
      rcases mem_insert.mp hl with hli|hli
      · exact hli.symm ▸ hwi
      exact hb l (mem_erase.mp hli).2 hle
  refine ⟨hj,hk,?_,?_⟩
  · rw [exchange,exchange,erase_insert (show i ∉ T.erase j from fun h => hin (mem_erase.mp h).2),
      insert_erase hj]
  rw [route_unique_cut (path_routes hk j) hi hi',hs,mul_comm]

end WoodallQuarter
