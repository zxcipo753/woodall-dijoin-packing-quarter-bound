module

public import WoodallQuarter.MixedCut

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]

def start (D : Net V A) (r v : V) : V :=
  if v ∈ block D univ r then v else r

theorem start_hit (D : Net V A) (r v : V) : start D r v ∈ block D univ r := by
  unfold start
  split
  · assumption
  exact own D _ r

theorem start_fixed (D : Net V A) (r v : V) : start D r (start D r v) = start D r v :=
  ite_eq_left (start_hit D r v)

theorem start_spans (D : Net V A) (r : V) : Spans (reduced D (start D r)) univ := by
  intro x y U hu
  let π := start D r
  obtain ⟨u,rfl⟩ := point_onto π x
  obtain ⟨v,rfl⟩ := point_onto π y
  let W := univ.filter fun x => point π x ∈ U
  have hc : ClosedOn D univ W := by
    intro e he
    simpa [W,π,reduced,project] using hu e he
  have h (z) : r ∈ W ↔ point π z ∈ U := by
    have he : point π (π z) = point π z := Subtype.ext (start_fixed D r z)
    have hz := mem_block.mp (start_hit D r z) W hc
    change r ∈ W ↔ π z ∈ W at hz
    rw [hz]
    simp [W,he]
  exact (h u).symm.trans (h v)

theorem unite_components {D : Net V A} {k : ℕ} (hk : 0 < k)
    (h : ∀ r, Packs (reduced D (start D r)) k) : Packs D k := by
  classical
  by_cases hn : Nonempty V
  · let := hn
    unfold Packs at h
    choose c hc using h
    let rep := fun Q : Finset V => if h : Q.Nonempty then Classical.choose h else Classical.arbitrary V
    have hr (Q : Finset V) (hq : Q.Nonempty) : rep Q ∈ Q := by
      rw [show rep Q = Classical.choose hq from dite_eq_left hq]
      exact Classical.choose_spec hq
    refine ⟨fun e => c (rep (block D univ (D.tail e))) e, fun U hu i => ?_⟩
    obtain ⟨e,he⟩ := hu.2.2
    let B := block D univ (D.tail e)
    let r := rep B
    have hb : block D univ r = B := block_eq (hr B ⟨_,own _ _ _⟩)
    have hclosed := part_closed (part_own D univ (D.tail e))
    let π := start D r
    let X := univ.filter fun x => π x ∈ U
    have mem (x) : x ∈ X ↔ π x ∈ U := by simp [X]
    have eq (x) (hx : x ∈ B) : π x = x := by simp [π,start,hb,hx]
    have eq' (x) (hx : x ∉ B) : π x = r := by simp [π,start,hb,hx]
    have hX : Ideal D X := by
      intro j
      rw [mem,mem]
      by_cases ht : D.tail j ∈ B
      · rw [eq _ ht,eq _ ((hclosed j (mem_univ _)).mp ht)]
        exact hu.2.1 j
      rw [eq' _ ht,eq' _ (mt (hclosed j (mem_univ _)).mpr ht)]
      exact id
    have hex : e ∈ outEdges D X := by
      have ht : D.tail e ∈ B := own _ _ _
      rw [mem_out,mem,mem,eq _ ht,eq _ ((hclosed e (mem_univ _)).mp ht)]
      exact mem_out.mp he
    have hs (x y) (he' : point π x = point π y) : x ∈ X ↔ y ∈ X := by
      rw [mem,mem,show π x = π y from congrArg Subtype.val he']
    obtain ⟨hi,hout⟩ := descend_cut (point π) (dicut_of_out hX ⟨e,hex⟩) hs
    obtain ⟨j,hj,hji⟩ := hc r _ hi i
    change j ∈ outEdges (project D (point π)) (X.image (point π)) at hj
    rw [hout,mem_out,mem,mem] at hj
    have ht : D.tail j ∈ B := by
      by_contra h'
      rw [eq' _ h',eq' _ (mt (hclosed j (mem_univ _)).mpr h')] at hj
      exact hj.2 hj.1
    rw [eq _ ht,eq _ ((hclosed j (mem_univ _)).mp ht)] at hj
    exact ⟨j,mem_out.mpr hj,by dsimp only; rw [block_eq ht]; exact hji⟩
  exact ⟨fun _ => ⟨0,hk⟩,fun U hu => (hn (let ⟨v,_⟩ := hu.1.1; ⟨v⟩)).elim⟩

theorem dicut_of_failure {D : Net V A} {k : ℕ} (hk : 0 < k) (h : ¬Packs D k) :
    ∃ U, IsDicut D U := by
  by_contra hn
  exact h ⟨fun _ => ⟨0,hk⟩,fun U hu => (hn ⟨U,hu⟩).elim⟩

theorem find_mixed {D : Net V A} {t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    (hc : Spans D univ) (h : ¬EdgeConn D 3) :
    ∃ e f P, Mixed D e f P ∧ D.tail e ≠ D.head e := by
  unfold EdgeConn at h
  push Not at h
  obtain ⟨P,hp,hb⟩ := h
  obtain ⟨x,hx⟩ := hp.1
  have hn : 0 < (boundary D P).card := by
    by_contra! hz
    have he : ClosedOn D univ P := by
      intro e _
      by_contra h'
      exact (card_pos.mpr (show (boundary D P).Nonempty from ⟨e,mem_boundary.mpr h'⟩)).not_ge hz
    exact hp.2 (eq_univ_of_forall fun v => (hc x v P he).mp hx)
  have hs := split_small hl hn (by omega)
  have he := boundary_size D P
  obtain ⟨e,he'⟩ := card_eq_one.mp (by omega : (outEdges D P).card = 1)
  obtain ⟨f,hf⟩ := card_eq_one.mp (by omega : (outEdges D.rev P).card = 1)
  have hmem := mem_out.mp (show e ∈ outEdges D P by rw [he'];simp)
  exact ⟨e,f,P,⟨he',hf⟩,fun heq => hmem.2 (heq ▸ hmem.1)⟩

theorem reduce_failure {D : Net V A} {k t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    {π : V → V} (hc : Spans (reduced D π) univ) (hn : ¬Packs (reduced D π) k) :
    ∃ σ, Relation.ReflTransGen (Step D) π σ ∧ EdgeConn (reduced D σ) 3 ∧
      ¬Packs (reduced D σ) k ∧ (MinimumCut (reduced D π) t → MinimumCut (reduced D σ) t) := by
  generalize hsize : (univ.image π).card = n
  induction n using Nat.strong_induction_on generalizing π with
  | h n ih =>
    by_cases he : EdgeConn (reduced D π) 3
    · exact ⟨π,.refl,he,hn,id⟩
    obtain ⟨e,f,P,hm,hne⟩ := find_mixed ht (project_lower hl (point π)) hc he
    obtain ⟨hlt,g,hg,hproj,hfib⟩ := merge_map D π e (fun he' => hne (Subtype.ext he'))
    obtain ⟨_,hmi,hpa⟩ := mixed_two_cut hm g hfib
    let σ := merge D π e
    have hc' : Spans (reduced D σ) univ := by
      change Spans (reduced D (merge D π e)) univ
      rw [hproj]
      exact spans_project hc hg
    have hn' : ¬Packs (reduced D σ) k := by
      change ¬Packs (reduced D (merge D π e)) k
      rw [hproj]
      exact fun h => hn (hpa k h)
    obtain ⟨ρ,hs,hρ,hρ',hρm⟩ := ih _ (hlt.trans_eq hsize) hc' hn' rfl
    refine ⟨ρ,Relation.ReflTransGen.head (show Step D π σ from ⟨e,f,P,hm,rfl⟩) hs,
      hρ,hρ',fun hmin => hρm ?_⟩
    change MinimumCut (reduced D (merge D π e)) t
    rw [hproj]
    exact hmi t hmin

theorem failing_component {D : Net V A} {k t : ℕ} (ht : 4 ≤ t) (hl : Lower D t)
    (hk : 0 < k) (hn : ¬Packs D k) :
    ∃ r σ, ¬Packs (reduced D (start D r)) k ∧ Relation.ReflTransGen (Step D) (start D r) σ ∧
      EdgeConn (reduced D σ) 3 ∧ ¬Packs (reduced D σ) k ∧
      (MinimumCut (reduced D (start D r)) t → MinimumCut (reduced D σ) t) := by
  have h : ¬∀ r, Packs (reduced D (start D r)) k := fun h => hn (unite_components hk h)
  push Not at h
  obtain ⟨r,hr⟩ := h
  obtain ⟨σ,hs⟩ := reduce_failure ht hl (start_spans D r) hr
  exact ⟨r,σ,hr,hs⟩

end WoodallQuarter
