module

public import WoodallQuarter.BasePartition

@[expose] public section

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Finset
open scoped Classical

namespace WoodallQuarter.Eriksson

open WoodallQuarter.Incidence

abbrev S := Fin 18
abbrev T := Fin 24
abbrev A := T × Fin 3

-- The columns within a sink put its two local suppliers first.
-- The original source table is recovered by sorting the four sink indices.
def suppliers : T → Fin 3 → S :=
  ![![2,5,6],![0,2,7],![0,3,8],![0,3,9],
    ![1,3,10],![1,4,5],![1,4,5],![2,4,5],
    ![8,11,12],![6,8,13],![6,9,14],![6,9,15],
    ![7,9,16],![7,10,11],![7,10,11],![8,10,11],
    ![14,17,0],![12,14,1],![12,15,2],![12,15,3],
    ![13,15,4],![13,16,17],![13,16,17],![14,16,17]]

def colors : T → Fin 3 → Fin 3 :=
  ![![2,1,0],![0,2,1],![1,0,2],![0,2,1],
    ![1,2,0],![2,1,0],![2,0,1],![0,1,2],
    ![1,0,2],![1,0,2],![2,0,1],![0,2,1],
    ![2,1,0],![0,1,2],![2,0,1],![0,2,1],
    ![1,0,2],![1,2,0],![2,0,1],![0,2,1],
    ![1,0,2],![2,1,0],![0,2,1],![0,1,2]]

def f (e : A) := suppliers e.1 e.2
def g (e : A) := e.1
def col (e : A) := colors e.1 e.2
def net := graph f g

def requested (s : S) : Fin 3 := ⟨s.val/6,by omega⟩
def actual : S → Fin 3 := ![0,2,2,2,1,1,0,2,0,1,0,1,2,2,1,0,1,0]
def group (d : S → Fin 3) (i : Fin 3) := univ.filter fun s => d s = i

-- First the three separately realizable prescribed factors, then the
-- three disjoint factors of the alternative coloring.
def pick : Fin 6 → T → Fin 3 :=
  ![![0,0,1,2,0,2,2,1,2,2,0,2,0,2,1,0,2,2,2,2,2,2,1,0],
    ![2,2,2,2,2,2,1,0,1,0,1,2,0,1,2,0,2,2,0,2,0,2,1,0],
    ![2,2,1,2,0,2,1,0,2,2,2,2,2,2,1,0,2,1,1,0,0,2,2,1],
    ![2,0,1,0,2,2,1,0,1,1,1,0,2,0,1,0,1,2,1,0,1,2,0,0],
    ![1,2,0,2,0,1,2,1,0,0,2,2,1,1,2,2,0,0,2,2,0,1,2,1],
    ![0,1,2,1,1,0,0,2,2,2,0,1,0,2,0,1,2,1,0,1,2,0,1,2]]

def target (k : Fin 6) := if k.val < 3 then requested else actual
def hue (k : Fin 6) : Fin 3 := ⟨k.val%3,by omega⟩
def supply (k : Fin 6) (t : T) := suppliers t (pick k t)

theorem cubic : ∀ t, deg g univ t = 3 := by decide +kernel
theorem quartic : ∀ s, deg f univ s = 4 := by decide +kernel
theorem supply_count : ∀ k s, deg (supply k) univ s = demand (group (target k) (hue k)) s := by
  decide +kernel
theorem coloring : Realizes f g (group actual) col := by
  intro i
  refine ⟨subset_univ _,?_,?_⟩
  · revert i; decide +kernel
  revert i; decide +kernel

def outRank : Fin 6 → S → ℕ :=
  ![![0,3,1,3,3,2,2,1,3,2,4,3,2,2,1,2,2,1],
    ![0,4,6,5,3,4,4,7,5,4,6,6,5,2,1,3,2,1],
    ![0,2,4,3,3,4,3,3,4,2,3,3,2,2,1,3,2,1],
    ![0,3,1,1,2,2,2,1,2,1,2,2,4,4,2,3,5,5],
    ![0,3,4,1,7,8,4,3,1,4,3,2,2,6,3,2,5,4],
    ![0,2,3,4,3,4,4,4,3,5,5,3,2,4,1,3,2,1]]
def outStep : Fin 6 → S → T × Fin 3 :=
  ![![(0,0),(5,0),(1,1),(3,1),(5,1),(0,1),(0,2),(1,2),(8,0),(12,1),(13,1),(8,1),(18,0),(21,0),(16,0),(18,1),(12,2),(16,1)],
    ![(0,0),(6,0),(18,2),(3,1),(20,2),(6,2),(11,0),(13,0),(9,1),(11,1),(15,1),(15,2),(17,0),(21,0),(16,0),(20,1),(21,1),(16,1)],
    ![(0,0),(17,2),(18,2),(19,2),(20,2),(0,1),(9,0),(12,0),(2,2),(10,1),(4,2),(8,1),(17,0),(21,0),(16,0),(19,1),(21,1),(16,1)],
    ![(0,0),(4,0),(1,1),(3,1),(7,1),(7,2),(10,0),(1,2),(2,2),(3,2),(13,1),(13,2),(18,0),(20,0),(10,2),(11,2),(22,1),(22,2)],
    ![(0,0),(17,2),(1,1),(2,1),(20,2),(5,2),(10,0),(14,0),(2,2),(10,1),(14,1),(8,1),(8,2),(21,0),(17,1),(19,1),(12,2),(16,1)],
    ![(0,0),(17,2),(18,2),(19,2),(5,1),(0,1),(0,2),(1,2),(8,0),(3,2),(4,2),(8,1),(17,0),(20,0),(16,0),(18,1),(23,1),(16,1)]]

def inRank : Fin 6 → S → ℕ :=
  ![![0,2,4,1,4,3,2,2,4,1,3,3,5,3,5,3,4,4],
    ![0,5,7,5,6,6,2,1,1,1,2,2,4,4,6,3,5,5],
    ![0,2,4,1,3,3,5,1,3,1,2,2,3,3,2,2,2,4],
    ![0,3,5,1,4,4,4,3,3,3,2,4,2,2,2,3,4,1],
    ![0,5,4,4,6,5,4,1,3,1,2,2,3,3,2,2,4,4],
    ![0,4,1,1,3,2,4,6,1,5,2,7,2,2,3,3,3,4]]
def inStep : Fin 6 → S → T × Fin 3 :=
  ![![(0,0),(4,1),(18,1),(2,0),(7,2),(5,0),(10,1),(12,1),(15,1),(3,0),(14,0),(13,0),(8,0),(9,0),(23,1),(11,0),(22,0),(21,0)],
    ![(0,0),(17,0),(7,1),(19,0),(6,0),(5,0),(9,1),(1,0),(2,0),(3,0),(13,0),(8,0),(18,1),(20,1),(23,1),(11,0),(22,0),(21,0)],
    ![(0,0),(4,1),(7,1),(2,0),(6,0),(5,0),(0,0),(1,0),(15,1),(3,0),(14,0),(13,0),(19,1),(20,1),(10,1),(11,1),(12,0),(21,0)],
    ![(0,0),(17,0),(7,1),(2,0),(6,0),(5,0),(11,1),(13,1),(15,1),(10,2),(4,1),(8,0),(19,2),(22,2),(23,2),(18,0),(12,0),(16,2)],
    ![(0,0),(4,1),(18,0),(19,0),(5,0),(0,0),(9,1),(1,0),(8,1),(3,0),(13,0),(14,0),(17,1),(20,1),(10,1),(11,1),(21,0),(22,0)],
    ![(0,0),(5,1),(1,0),(3,0),(20,0),(7,0),(10,2),(12,1),(2,0),(11,0),(15,0),(13,0),(8,0),(9,1),(17,0),(19,0),(22,0),(23,0)]]

-- Two spanning trees in each of the six implication graphs. Verification
-- uses only the parent edge and a strictly decreasing rank at a nonroot.
theorem outward : ∀ k v, v ≠ (0 : S) →
    let a := outStep k v
    f a = v ∧ outRank k (supply k a.1) < outRank k v := by decide +kernel

theorem inward : ∀ k v, v ≠ (0 : S) →
    let a := inStep k v
    supply k a.1 = v ∧ inRank k (f a) < inRank k v := by decide +kernel

theorem not_closed (k : Fin 6) (X : Finset S) (hx : Shore X)
    (h : ∀ a : A, supply k a.1 ∈ X → f a ∈ X) : False := by
  obtain ⟨v,hv,hm⟩ := X.exists_min_image (inRank k) hx.1
  have zero : (0 : S) ∈ X := by
    by_cases he : v = 0
    · exact he ▸ hv
    obtain ⟨eq,lt⟩ := inward k v he
    exact (lt.not_ge (hm _ (h (inStep k v) (eq.symm ▸ hv)))).elim
  have hn : Xᶜ.Nonempty := by
    by_contra hem
    exact hx.2 (eq_univ_of_forall fun s => Classical.byContradiction fun hs =>
      hem ⟨s,mem_compl.mpr hs⟩)
  obtain ⟨u,hu,hm'⟩ := Xᶜ.exists_min_image (outRank k) hn
  have hu' := mem_compl.mp hu
  obtain ⟨eq,lt⟩ := outward k u (fun he => hu' (he.symm ▸ zero))
  apply lt.not_ge
  apply hm'
  exact mem_compl.mpr fun hs => hu' (eq ▸ h (outStep k u) hs)

theorem all_tests (k : Fin 6) : Repeats f g (group (target k) (hue k)) := by
  intro X hx
  let I := inside f g univ X
  let J := arcs (supply k) univ X
  have sub : I ⊆ J := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,mem_inside.mp ht (t,pick k t) (mem_univ _) rfl⟩
  have proper : I ⊂ J := by
    refine ⟨sub,fun rev => not_closed k X hx (fun a ha => ?_)⟩
    exact mem_inside.mp (rev (show a.1 ∈ J from mem_filter.mpr ⟨mem_univ _,ha⟩))
      a (mem_univ _) rfl
  have h := card_lt_card proper
  unfold J at h
  simp only [tally,supply_count,demand_sum] at h
  exact h

theorem prescribed : ∀ i, Repeats f g (group requested i) := by
  intro i; fin_cases i
  · exact all_tests 0
  · exact all_tests 1
  exact all_tests 2

theorem alternative : ∀ i, Repeats f g (group actual i) := by
  intro i; fin_cases i
  · exact all_tests 3
  · exact all_tests 4
  exact all_tests 5

theorem sees : Sees net col := realized_packing coloring alternative

theorem exact_three : MinimumCut net 3 ∧ Packs net 3 ∧ ∀ k, Packs net k → k ≤ 3 := by
  have hp : Packs net 3 := ⟨col,sees⟩
  let U : Finset (S ⊕ T) := {Sum.inr 0}
  have eq : (outEdges net.rev U).card = 3 := by
    have e : outEdges net.rev U = univ.filter fun a => g a = 0 := by
      ext a; simp [net,graph,Net.rev,U]
    rw [e]
    exact cubic 0
  have hi : Ideal net.rev U := by intro e; simp [net,graph,Net.rev,U]
  have hd := dicut_rev (D := net) (dicut_of_out hi (card_pos.mp (by omega)))
  have he : (outEdges net Uᶜ).card = 3 := by rw [out_compl]; exact eq
  exact ⟨⟨packing_le_cut hp,_,hd,he⟩,hp,fun _ h => (packing_le_cut h _ hd).trans_eq he⟩

end WoodallQuarter.Eriksson
