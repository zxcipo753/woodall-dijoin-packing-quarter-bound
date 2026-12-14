module

public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter.Bipartite

theorem integer_limit {d k : ℕ} (hd : 2 ≤ d) (h : (2 * d - 1) * k ≤ d ^ 2) :
    k ≤ d / 2 := by
  by_contra! hn
  have a : d + 1 ≤ 2 * k := by omega
  have b : 2 * d - 1 + 1 = 2 * d := by omega
  have c := Nat.mul_le_mul_left (2 * d - 1) a
  have e := congrArg (fun x : ℕ => x * (d+1)) b
  nlinarith

variable {d : ℕ}

abbrev Vertex (d : ℕ) := Fin d ⊕ Fin d
abbrev Arc (d : ℕ) := Fin d × Fin d

def graph (d : ℕ) : Net (Vertex d) (Arc d) :=
  ⟨fun e => .inl e.1,fun e => .inr e.2⟩

def side : Vertex d → Bool
  | .inl _ => true
  | .inr _ => false

theorem upper {o : Vertex d} {k : ℕ} {col : Arc d → Bool}
    (h : Requests (graph d) o k col) : (2*d-1)*k ≤ d^2 := by
  let F := univ.erase o
  let E := fun v : Vertex d =>
    (outEdges ((graph d).dir (side v)) {v}).filter fun e => col e = side v
  have low (v) (hv : v ∈ F) : k ≤ (E v).card := by
    apply h
    refine ⟨singleton_nonempty _,fun ho => (mem_erase.mp hv).1 (mem_singleton.mp ho).symm,?_⟩
    intro e
    cases v <;> simp [graph,Net.dir,side]
  have dis : Set.PairwiseDisjoint (↑F : Set (Vertex d)) E := by
    intro u _ v _ hn
    apply disjoint_left.mpr
    intro e hu hv
    obtain ⟨hu',h₁⟩ := mem_filter.mp hu
    obtain ⟨hv',h₂⟩ := mem_filter.mp hv
    have he := mem_singleton.mp (mem_out.mp hu').1
    rw [h₁.symm.trans h₂] at he
    exact hn (he.symm.trans (mem_singleton.mp (mem_out.mp hv').1))
  have bound := (sum_le_sum low).trans
    ((card_biUnion dis).symm.le.trans (card_le_univ _))
  simpa [F,Vertex,Arc,nsmul_eq_mul,two_mul,pow_two] using bound

variable [NeZero d]

def matching (e : Arc d) : Fin d := e.2 - e.1

def red (e : Arc d) : Bool := decide ((matching e).val < d/2)

theorem perfect (i x : Fin d) :
    (∃! y, matching (x,y) = i) ∧ (∃! y, matching (y,x) = i) := by
  constructor
  · refine ⟨i+x,add_sub_cancel_right _ _,fun y hy => ?_⟩
    change y - x = i at hy
    exact sub_eq_iff_eq_add.mp hy
  refine ⟨x-i,sub_sub_cancel _ _,fun y hy => ?_⟩
  change x - y = i at hy
  rw [← hy,sub_sub_cancel]

theorem hits : Sees (graph d) matching := by
  intro U hu i
  obtain ⟨⟨x,y⟩,he⟩ := hu.2.2
  have hx : Sum.inl x ∈ U := (mem_out.mp he).1
  have hy : Sum.inr y ∉ U := (mem_out.mp he).2
  obtain ⟨z,hz,_⟩ := (perfect i x).1
  by_cases hh : Sum.inr z ∈ U
  · obtain ⟨w,hw,_⟩ := (perfect i y).2
    exact ⟨(w,y),mem_out.mpr ⟨hu.2.1 (w,z) hh,hy⟩,hw⟩
  exact ⟨(x,z),mem_out.mpr ⟨hx,hh⟩,hz⟩

theorem minimum : MinimumCut (graph d) d := by
  let U : Finset (Vertex d) := {Sum.inl 0}
  have h := packing_le_cut (show Packs (graph d) d from ⟨matching,hits⟩)
  have hu : IsDicut (graph d) U := by
    apply dicut_of_out
    · intro e; simp [graph,U]
    exact ⟨(0,0),by simp [U,graph]⟩
  refine ⟨h,U,hu,le_antisymm ?_ (h U hu)⟩
  have sub : outEdges (graph d) U ⊆ univ.image (fun y : Fin d => ((0,y) : Arc d)) := by
    rintro ⟨x,y⟩ he
    have hx : x = 0 := by simpa [graph,U] using (mem_out.mp he).1
    exact mem_image.mpr ⟨y,mem_univ _,by rw [hx]⟩
  simpa using (card_le_card sub).trans card_image_le

theorem sharp (o : Vertex d) : Requests (graph d) o (d/2) red := by
  intro c U hu
  have hd : IsDicut ((graph d).dir c) U := by
    have ne : (outEdges ((graph d).dir c) U).Nonempty := by
      by_contra hn
      have he (x y : Fin d) : Sum.inl x ∈ U ↔ Sum.inr y ∈ U := by
        have eq : ((graph d).dir c).tail (x,y) ∈ U ↔ ((graph d).dir c).head (x,y) ∈ U :=
          ⟨fun hx => Classical.byContradiction fun hy =>
            hn ⟨(x,y),mem_out.mpr ⟨hx,hy⟩⟩,hu.2.2 _⟩
        cases c
        · exact eq.symm
        exact eq
      have all (v : Vertex d) : v ∈ U ↔ Sum.inl (0 : Fin d) ∈ U := by
        rcases v with x|y
        · exact (he x 0).trans (he 0 0).symm
        exact (he 0 y).symm
      obtain ⟨v,hv⟩ := hu.1
      exact hu.2.1 ((all o).mpr ((all v).mp hv))
    exact dicut_of_out hu.2.2 ne
  have sees (i : Fin d) : ∃ e ∈ outEdges ((graph d).dir c) U, matching e = i := by
    cases c
    · have h := hits _ (dicut_rev (D := graph d) hd) i
      rw [out_compl] at h
      exact h
    exact hits _ hd i
  let g := fun j : Fin (d/2) => (⟨if c then j.val else j.val+d/2,by split <;> omega⟩ : Fin d)
  choose f hf he using fun j => sees (g j)
  have inj : Function.Injective f := by
    intro i j h
    have eq := congrArg Fin.val ((he i).symm.trans ((congrArg matching h).trans (he j)))
    apply Fin.ext
    cases c <;> simp [g] at eq <;> omega
  have mem (i) : red (f i) = c := by
    unfold red
    rw [he]
    cases c <;> simp [g]
  have sub : Set.MapsTo f (univ : Finset (Fin (d/2)))
      ((outEdges ((graph d).dir c) U).filter fun e => red e = c) :=
    fun i _ => mem_filter.mpr ⟨hf i,mem i⟩
  simpa using card_le_card_of_injOn f sub inj.injOn

end WoodallQuarter.Bipartite
