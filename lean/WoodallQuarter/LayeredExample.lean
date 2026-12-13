module

public import WoodallQuarter.Coexistence

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Layers

-- Parallel paths suffice for the asymptotic obstruction. Path i has p internal
-- vertices and two copies of each forward edge. There are three arcs at o.
abbrev Vertex (p : ℕ) := Option (Bool ⊕ (Fin p × Fin p))
abbrev Lane (p : ℕ) := Fin p × Bool
abbrev Arc (p : ℕ) := (Lane p × Fin (p+1)) ⊕ Option Bool

variable {p : ℕ}

def s : Vertex p := some (.inl false)
def t : Vertex p := some (.inl true)
def o : Vertex p := none

def x (i : Fin p) : ℕ → Vertex p
  | 0 => s
  | j+1 => if h : j < p then some (.inr (i,⟨j,h⟩)) else t

def rank : Vertex p → ℕ
  | none => 0
  | some (.inl false) => 0
  | some (.inl true) => p+1
  | some (.inr (_,j)) => j.val+1

@[simp] theorem last (i : Fin p) : x i (p+1) = t := by simp [x]

theorem level (i : Fin p) (j : ℕ) (hj : j ≤ p+1) : rank (x i j) = j := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j < p
    · simp [x,h,rank]
    rw [show j = p by omega,last]
    rfl

theorem away (i : Fin p) (j : ℕ) : x i j ≠ o := by
  cases j with
  | zero => exact nofun
  | succ j => dsimp [x]; split <;> simp [t,o]

def ends : Arc p → Vertex p × Vertex p
  | .inl ((i,_),j) => (x i j.val,x i (j.val+1))
  | .inr none => (s,o)
  | .inr (some _) => (o,t)

def graph (p : ℕ) : Net (Vertex p) (Arc p) := ⟨fun e => (ends e).1,fun e => (ends e).2⟩

theorem loopless (e : Arc p) : (graph p).tail e ≠ (graph p).head e := by
  rcases e with ⟨⟨i,b⟩,j⟩ | (_|b)
  · intro h
    have he : rank (x i j.val) = rank (x i (j.val+1)) := congrArg rank h
    rw [level i _ (by omega),level i _ (by omega)] at he
    omega
  · exact nofun
  exact nofun

theorem along {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → (P k ↔ P (k+1))) : P a ↔ P b := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (ih fun k hk hk' => h k hk (by omega)).trans (h n hn (by omega))

theorem connected (hp : 0 < p) : EdgeConn (graph p) 3 := by
  intro U hu
  by_contra! hs
  let B := boundary (graph p) U
  have pair (u v : Arc p) (h : u ≠ v) (hu' : u ∈ B) (hv : v ∈ B)
      (e : Arc p) (he : e ≠ u) (he' : e ≠ v) :
      (graph p).tail e ∈ U ↔ (graph p).head e ∈ U := by
    by_contra hn
    have ht : ({e,u,v} : Finset (Arc p)).card = 3 :=
      card_eq_three.mpr ⟨e,u,v,he,he',h,rfl⟩
    have hh : ({e,u,v} : Finset (Arc p)) ⊆ B :=
      insert_subset (mem_boundary.mpr hn) (insert_subset hu' (singleton_subset_iff.mpr hv))
    exact hs.not_ge (ht.symm.le.trans (card_le_card hh))
  have step (i : Fin p) (j : Fin (p+1)) : x i j.val ∈ U ↔ x i (j.val+1) ∈ U := by
    by_contra hn
    let u := (Sum.inl ((i,false),j) : Arc p)
    let v := (Sum.inl ((i,true),j) : Arc p)
    have h := pair u v (by simp [u,v]) (mem_boundary.mpr hn) (mem_boundary.mpr hn)
    have h₁ : s ∈ U ↔ o ∈ U := h (.inr none) (by simp [u]) (by simp [v])
    have h₂ : o ∈ U ↔ t ∈ U := h (.inr (some true)) (by simp [u]) (by simp [v])
    have same (k : ℕ) (hk : k < p+1) (hne : k ≠ j.val) :
        x i k ∈ U ↔ x i (k+1) ∈ U := by
      apply h (.inl ((i,false),⟨k,hk⟩))
      · intro he
        exact hne (congrArg (fun z => z.2.val) (Sum.inl.inj he))
      · simp [v]
    have a : s ∈ U ↔ x i j.val ∈ U := along (P := fun k => x i k ∈ U)
      (Nat.zero_le j.val) (fun k _ hk => same k (by omega) (by omega))
    have b : x i (j.val+1) ∈ U ↔ x i (p+1) ∈ U := along (P := fun k => x i k ∈ U)
      (by omega) (fun k hk hk' => same k hk' (by omega))
    rw [last] at b
    exact hn (a.symm.trans (h₁.trans (h₂.trans b.symm)))
  have layer (i : Fin p) (k : ℕ) (hk : k ≤ p+1) : s ∈ U ↔ x i k ∈ U :=
    along (P := fun n => x i n ∈ U) (Nat.zero_le k) (fun j _ hj => step i ⟨j,by omega⟩)
  have st := layer ⟨0,hp⟩ (p+1) le_rfl
  rw [last] at st
  have so : s ∈ U ↔ o ∈ U := by
    by_contra hn
    have hn' : ¬(o ∈ U ↔ t ∈ U) := fun h => hn (st.trans h.symm)
    exact hn (pair (.inr (some false)) (.inr (some true)) (by simp)
      (mem_boundary.mpr hn') (mem_boundary.mpr hn') (.inr none) (by simp) (by simp))
  have all (v : Vertex p) : s ∈ U ↔ v ∈ U := by
    rcases v with _ | ((_ | _) | ⟨i,j⟩)
    · exact so
    · exact Iff.rfl
    · exact st
    simpa [x,j.isLt] using layer i (j.val+1) (by omega)
  obtain ⟨v,hv⟩ := hu.1
  exact hu.2 (eq_univ_of_forall fun w => (all w).mp ((all v).mpr hv))

theorem ideals {U : Finset (Vertex p)} (h : IsDicut (graph p) U) : s ∈ U ∧ t ∉ U := by
  have hs : o ∈ U → s ∈ U := h.2.1 (.inr none)
  have ht : t ∈ U → o ∈ U := h.2.1 (.inr (some false))
  have back (i : Fin p) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p+1) :
      x i b ∈ U → x i a ∈ U := by
    induction b,hab using Nat.le_induction with
    | base => exact id
    | succ n _ ih => exact fun hn => ih (by omega) (h.2.1 (.inl ((i,false),⟨n,by omega⟩)) hn)
  constructor
  · obtain ⟨v,hv⟩ := h.1.1
    rcases v with _ | ((_ | _) | ⟨i,j⟩)
    · exact hs hv
    · exact hv
    · exact hs (ht hv)
    apply back i 0 (j.val+1) (by omega) (by omega)
    simpa [x,j.isLt] using hv
  intro hu
  apply h.1.2
  apply eq_univ_of_forall
  rintro (_ | ((_ | _) | ⟨i,j⟩))
  · exact ht hu
  · exact hs (ht hu)
  · exact hu
  have he := back i (j.val+1) (p+1) (by omega) le_rfl (by rw [last]; exact hu)
  simpa [x,j.isLt] using he

def paint : Arc p → Option (Lane p)
  | .inl (l,_) => some l
  | .inr _ => none

theorem full (p : ℕ) : Packs (graph p) (2*p+1) := by
  let α : Option (Lane p) ≃ Fin (2*p+1) := Fintype.equivFinOfCardEq (by simp [Lane,mul_comm])
  refine ⟨fun e => α (paint e),fun U hu k => ?_⟩
  obtain ⟨l,rfl⟩ := α.surjective k
  obtain ⟨hs,ht⟩ := ideals hu
  by_contra hn
  have eq (e : Arc p) (he : paint e = l) :
      (graph p).tail e ∈ U ↔ (graph p).head e ∈ U :=
    ⟨fun h => Classical.byContradiction fun hh =>
      hn ⟨e,mem_out.mpr ⟨h,hh⟩,congrArg α he⟩,hu.2.1 e⟩
  apply ht
  rcases l with _ | ⟨i,b⟩
  · exact (eq (.inr (some false)) rfl).mp ((eq (.inr none) rfl).mp hs)
  have h := along (P := fun n => x i n ∈ U) (Nat.zero_le (p+1))
    (fun j _ hj => eq (.inl ((i,b),⟨j,hj⟩)) rfl)
  rw [last] at h
  exact h.mp hs

def shore (b : Bool) (k : Fin (p+1)) :=
  univ.filter fun v : Vertex p => v ≠ o ∧ (rank v ≤ k.val ↔ b = true)

theorem mem_shore (b : Bool) (k : Fin (p+1)) (i : Fin p) (j : ℕ) (hj : j ≤ p+1) :
    x i j ∈ shore b k ↔ (j ≤ k.val ↔ b = true) := by
  simp [shore,away,level i j hj]

theorem row (b : Bool) (k : Fin (p+1)) : Row ((graph p).dir b) o (shore b k) := by
  have hs : s ∈ shore b k ↔ b = true := by cases b <;> simp [shore, s, o, rank]
  have ht : t ∈ shore b k ↔ b ≠ true := by
    have hk : ¬(p + 1 ≤ k.val) := Nat.not_le.mpr k.isLt
    have hk' : k.val ≤ p := Nat.le_of_lt_succ k.isLt
    cases b <;> simp [shore, t, o, rank, hk, hk']
  have ho : o ∉ shore b k := by simp [shore]
  refine ⟨?_,ho,?_⟩
  · cases b
    · exact ⟨t,ht.mpr (by decide)⟩
    exact ⟨s,hs.mpr rfl⟩
  rintro (⟨⟨i,c⟩,j⟩ | (_ | c))
  · have h₁ := mem_shore b k i j.val (by omega)
    have h₂ := mem_shore b k i (j.val+1) (by omega)
    cases b
    · change x i j.val ∈ shore false k → x i (j.val+1) ∈ shore false k
      rw [h₁,h₂]
      simp; omega
    change x i (j.val+1) ∈ shore true k → x i j.val ∈ shore true k
    rw [h₁,h₂]
    simp; omega
  · cases b
    · exact fun h => False.elim (Bool.noConfusion (hs.mp h))
    exact fun h => (ho h).elim
  cases b
  · exact fun h => (ho h).elim
  exact fun h => (ht.mp h rfl).elim

theorem in_row (b : Bool) (k : Fin (p+1)) (l : Lane p) (j : Fin (p+1)) :
    Sum.inl (l,j) ∈ outEdges ((graph p).dir b) (shore b k) ↔ j = k := by
  obtain ⟨i,c⟩ := l
  rw [mem_out,Fin.ext_iff]
  cases b
  · change (x i (j.val+1) ∈ shore false k ∧ x i j.val ∉ shore false k) ↔ _
    rw [mem_shore false k i (j.val+1) (by omega),mem_shore false k i j.val (by omega)]
    simp; omega
  change (x i j.val ∈ shore true k ∧ x i (j.val+1) ∉ shore true k) ↔ _
  rw [mem_shore true k i j.val (by omega),mem_shore true k i (j.val+1) (by omega)]
  simp; omega

theorem minimum (hp : 0 < p) : MinimumCut (graph p) (2*p+1) := by
  let k : Fin (p+1) := ⟨0,by omega⟩
  have hr : Row (graph p) o (shore true k) := row true k
  have hd := row_cut hr (connected hp)
  have hl := packing_le_cut (full p)
  refine ⟨hl,_,hd,le_antisymm ?_ (hl _ hd)⟩
  let f := fun l : Lane p => (Sum.inl (l,k) : Arc p)
  have sub : outEdges (graph p) (shore true k) ⊆ insert (.inr none) (univ.image f) := by
    rintro (⟨l,j⟩ | (_|b)) he
    · have h := (in_row true k l j).mp he
      subst j
      exact mem_insert_of_mem (mem_image_of_mem f (mem_univ _))
    · exact mem_insert_self _ _
    exact (hr.2.1 (mem_out.mp he).1).elim
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have h := card_image_le (s := univ) (f := f)
  simp [Lane] at h
  omega

end Layers
end WoodallQuarter
