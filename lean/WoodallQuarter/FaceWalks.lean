module

public import WoodallQuarter.ThreeOrders

@[expose] public section

noncomputable section

set_option maxHeartbeats 2200000

open Finset
open scoped Classical

namespace WoodallQuarter.Plane

variable {V F A : Type}

-- The two darts run with and against the orientation of an edge.
def atDart (D : Net V A) (d : A × Bool) := if d.2 then D.tail d.1 else D.head d.1
def opposite (d : A × Bool) := (d.1,!d.2)
def TransitiveMap (rot : Equiv.Perm (A × Bool)) : Prop :=
  ∀ L : A × Bool → Prop, (∀ d, L d → L (rot d)) → (∀ d, L d → L (opposite d)) →
    ∀ d e, L d → L e

variable [Fintype A] {rot : Equiv.Perm (A × Bool)}

theorem spans_map (D : Net V A) (h : TransitiveMap rot) (ha : Function.Surjective (atDart D))
    (ht : ∀ d, atDart D (rot d) = atDart D d ∨ atDart D (rot d) = atDart D (opposite d)) :
    Spans D univ := by
  intro u v U hu
  obtain ⟨d,rfl⟩ := ha u
  obtain ⟨e,rfl⟩ := ha v
  let L := fun x => atDart D x ∈ U
  have hop (x) : L x → L (opposite x) := by
    rcases x with ⟨a,b⟩
    cases b
    · exact (hu a (mem_univ _)).mpr
    exact (hu a (mem_univ _)).mp
  have turn (x) : L x → L (rot x) := by
    intro hx
    unfold L
    rcases ht x with he|he
    · rw [he]; exact hx
    rw [he]; exact hop x hx
  exact ⟨h L turn hop d e,h L turn hop e d⟩

variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] {D : Net V A} {E : Net F A}

-- Genus zero is the Euler characteristic condition for a connected
-- orientable map. Vertex and face labels cover the two sets of cells.
-- The two local equations say that rotation keeps the origin and moves
-- into the face on the other side of the current dart.
theorem from_rotation (h : TransitiveMap rot)
    (hv : Function.Surjective (atDart D)) (hf : Function.Surjective (atDart E))
    (vertex : ∀ d, atDart D (rot d) = atDart D d)
    (face : ∀ d, atDart E (rot d) = atDart E (opposite d))
    (he : Fintype.card V + Fintype.card F = Fintype.card A + 2) : PlanePair D E := by
  refine ⟨spans_map D h hv (fun d => .inl (vertex d)),
    spans_map E h hf (fun d => .inr (face d)),he,fun v f => ?_⟩
  let w := fun d => bit {v} (atDart D d) * bit {f} (atDart E d)
  have hz : ∑ d, (w d - w (rot d)) = 0 := by
    rw [sum_sub_distrib,Equiv.sum_comp rot w,sub_self]
  rw [Fintype.sum_prod_type] at hz
  rw [← hz]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [w,vertex,face]
  change signAt D {v} a * signAt E {f} a =
    (bit {v} (D.tail a) * bit {f} (E.tail a) - bit {v} (D.tail a) * bit {f} (E.head a)) +
    (bit {v} (D.head a) * bit {f} (E.head a) - bit {v} (D.head a) * bit {f} (E.tail a))
  unfold signAt
  ring

def MinimalBoundary (D : Net V A) (B : Finset A) : Prop :=
  (∃ X, IsDicut D X ∧ outEdges D X = B) ∧
    ∀ X, IsDicut D X → outEdges D X ⊆ B → outEdges D X = B

theorem minimal_iff (h : PlanePair D E) (o : V) (r : F) (B : Finset A) :
    MinimalBoundary D B ↔ Circuit E B := by
  classical
  constructor
  · rintro ⟨⟨X,hx,rfl⟩,hm⟩
    refine ⟨cut_live h hx,fun W hw hl => ?_⟩
    obtain ⟨C,hc,hh⟩ := minimal hl
    obtain ⟨Y,hy,sub⟩ := circuit_cut h o r hh
    exact Subset.antisymm hw ((hm Y hy ((sub.trans hc).trans hw)) ▸
      (show outEdges D Y ⊆ W from sub.trans hc))
  intro hc
  obtain ⟨X,hx,sub⟩ := circuit_cut h o r hc
  exact ⟨⟨X,hx,hc.2 _ sub (cut_live h hx)⟩,fun Y hy hy' => hc.2 _ hy' (cut_live h hy)⟩

end WoodallQuarter.Plane
