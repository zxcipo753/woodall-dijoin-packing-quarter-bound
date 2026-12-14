module

public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 2400000

open Finset
open scoped Classical
open scoped Fin.NatCast

namespace WoodallQuarter.RingGraph

-- There are n+1 blocks, 2m+1 stages, q moving paths and r straight
-- paths. The gap q-r is zero or one. Arc identities include the path
-- label even at a stage with parallel arcs.
abbrev Vtx (n q m : ℕ) := Fin (n+1) × (Bool ⊕ (Fin q × Fin (2*m)))
abbrev Track (q r : ℕ) := Fin q ⊕ Fin r
abbrev StepArc (n q r m : ℕ) := Fin (n+1) × Track q r × Fin (2*m+1)
abbrev Extra (n q r m : ℕ) := Fin (n+1) × Fin (q-r) × Fin m
abbrev Link (n : ℕ) := Fin (n+1) × Bool
abbrev Edge (n q r m : ℕ) := (StepArc n q r m ⊕ Extra n q r m) ⊕ Link n

variable {n q r m : ℕ}

def nextBlock (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1,by omega⟩ else 0

theorem around {P : Fin (n+1) → Prop} (h : ∀ i, P i → P (nextBlock i)) (i j : Fin (n+1)) :
    P i → P j := by
  have climb (x y : Fin (n+1)) (hle : x.val ≤ y.val) : P x → P y := by
    obtain ⟨y,hy⟩ := y
    change x.val ≤ y at hle
    induction y,hle using Nat.le_induction with
    | base => exact id
    | succ k _ ih =>
      have eq : nextBlock (⟨k,by omega⟩ : Fin (n+1)) = ⟨k+1,hy⟩ := by
        simp [nextBlock,show k < n by omega]
      exact fun hx => eq ▸ h ⟨k,by omega⟩ (ih (by omega) hx)
  let z : Fin (n+1) := ⟨n,by omega⟩
  have hz : nextBlock z = 0 := by simp [nextBlock,z]
  intro hi
  exact climb 0 j (Nat.zero_le _) (hz ▸ h z (climb i z (Nat.le_of_lt_succ i.isLt) hi))

theorem backward {P : Fin (n+1) → Prop} (h : ∀ i, P (nextBlock i) → P i) (i j : Fin (n+1)) :
    P i → P j :=
  fun hi => Classical.byContradiction fun hj =>
    around (P := fun x => ¬ P x) (fun x => mt (h x)) j i hj hi

def src (i : Fin (n+1)) : Vtx n q m := (i,.inl false)
def snk (i : Fin (n+1)) : Vtx n q m := (i,.inl true)

def level : Vtx n q m → ℕ
  | (_,.inl false) => 0
  | (_,.inl true) => 2*m+1
  | (_,.inr (_,j)) => j.val+1

def atPos (i : Fin (n+1)) (x : Fin q) (k : ℕ) : Vtx n q m :=
  if k = 0 then src i else if h : k-1 < 2*m then (i,.inr (x,⟨k-1,h⟩)) else snk i

theorem at_block (i : Fin (n+1)) (x : Fin q) (k : ℕ) :
    (atPos i x k : Vtx n q m).1 = i := by
  unfold atPos
  split
  · rfl
  split <;> rfl

theorem at_level (i : Fin (n+1)) (x : Fin q) (k : ℕ) (h : k ≤ 2*m+1) :
    level (atPos i x k : Vtx n q m) = k := by
  unfold atPos
  split
  · rename_i he; subst k; rfl
  split
  · change k-1+1 = k; omega
  change 2*m+1 = k; omega

@[simp] theorem at_internal (i : Fin (n+1)) (x : Fin q) (j : Fin (2*m)) :
    atPos i x (j.val+1) = ((i,Sum.inr (x,j)) : Vtx n q m) := by
  simp [atPos,j.isLt]

variable [NeZero q]

def offset (q r k : ℕ) [NeZero q] : Fin q :=
  if q = r then 0 else ↑(k/2)

def position (l : Track q r) (k : ℕ) : Fin q :=
  match l with
  | .inl x => x + offset q r k
  | .inr j => Fin.ofNat q (j.val+(q-r))

def pointOn (i : Fin (n+1)) (l : Track q r) (k : ℕ) : Vtx n q m :=
  atPos i (position l k) k

@[simp] theorem path_first (i : Fin (n+1)) (l : Track q r) :
    (pointOn i l 0 : Vtx n q m) = src i := by simp [pointOn,atPos]

@[simp] theorem path_last (i : Fin (n+1)) (l : Track q r) :
    (pointOn i l (2*m+1) : Vtx n q m) = snk i := by simp [pointOn,atPos]

theorem through (i : Fin (n+1)) (x : Fin q) (j : Fin (2*m)) :
    (pointOn i (Sum.inl (x - offset q r (j.val+1)) : Track q r) (j.val+1) : Vtx n q m) = (i,.inr (x,j)) := by
  simp [pointOn,position]

def stage : StepArc n q r m ⊕ Extra n q r m → ℕ
  | .inl (_,_,k) => k.val
  | .inr (_,_,j) => 2*j.val+1

def owner : StepArc n q r m ⊕ Extra n q r m → Fin (n+1)
  | .inl (i,_,_) => i
  | .inr (i,_,_) => i

def endpoints : Edge n q r m → Vtx n q m × Vtx n q m
  | .inl (.inl (i,l,k)) => (pointOn i l k.val,pointOn i l (k.val+1))
  | .inl (.inr (i,_,j)) => (atPos i 0 (2*j.val+1),atPos i 0 (2*j.val+2))
  | .inr (i,_) => (src i,snk (nextBlock i))

def graph (n q r m : ℕ) [NeZero q] : Net (Vtx n q m) (Edge n q r m) :=
  ⟨fun e => (endpoints e).1,fun e => (endpoints e).2⟩

theorem internal (e : StepArc n q r m ⊕ Extra n q r m) :
    ((graph n q r m).tail (.inl e)).1 = owner e ∧
    ((graph n q r m).head (.inl e)).1 = owner e ∧
    level ((graph n q r m).tail (.inl e)) = stage e ∧
    level ((graph n q r m).head (.inl e)) = stage e + 1 := by
  rcases e with ⟨i,l,k⟩|⟨i,u,j⟩
  · exact ⟨at_block (m := m) i (position l k.val) k.val,
      at_block (m := m) i (position l (k.val+1)) (k.val+1),
      at_level (m := m) i (position l k.val) k.val (by omega),
      at_level (m := m) i (position l (k.val+1)) (k.val+1) (by omega)⟩
  exact ⟨at_block (m := m) i (0 : Fin q) (2*j.val+1),
    at_block (m := m) i (0 : Fin q) (2*j.val+2),
    at_level (m := m) i (0 : Fin q) (2*j.val+1) (by omega),
    at_level (m := m) i (0 : Fin q) (2*j.val+2) (by omega)⟩

theorem acyclic (e : Edge n q r m) :
    level ((graph n q r m).tail e) < level ((graph n q r m).head e) := by
  rcases e with e|⟨i,b⟩
  · rw [(internal e).2.2.1,(internal e).2.2.2]; omega
  exact Nat.zero_lt_succ _

def pathEdge (i : Fin (n+1)) (l : Track q r) (j : Fin (2*m+1)) : Edge n q r m :=
  .inl (.inl (i,l,j))

omit [NeZero q] in
theorem travel {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → P k → P (k+1)) : P a → P b := by
  induction b,hab using Nat.le_induction with
  | base => exact id
  | succ j hj ih => exact fun ha => h j hj (by omega) (ih (fun k hk ht => h k hk (by omega)) ha)

theorem sandwich {U : Finset (Vtx n q m)} (h : Ideal (graph n q r m) U) (v : Vtx n q m) :
    (v ∈ U → src v.1 ∈ U) ∧ (snk v.1 ∈ U → v ∈ U) := by
  have back (i : Fin (n+1)) (l : Track q r) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2*m+1) :
      pointOn i l b ∈ U → pointOn i l a ∈ U := by
    intro hv
    by_contra hn
    exact travel (P := fun k => pointOn i l k ∉ U) hab
      (fun k _ hk => mt (h (pathEdge i l ⟨k,by omega⟩))) hn hv
  have ends (i) : snk i ∈ U → src i ∈ U := by
    simpa only [path_first,path_last] using back i (.inl 0) 0 (2*m+1) (Nat.zero_le _) le_rfl
  rcases v with ⟨i,(_|_)|⟨x,j⟩⟩
  · exact ⟨id,ends i⟩
  · exact ⟨ends i,id⟩
  let l : Track q r := .inl (x - offset q r (j.val+1))
  have eq := through (r := r) i x j
  change pointOn i l (j.val+1) = _ at eq
  have h₁ := back i l 0 (j.val+1) (by omega) (by omega)
  have h₂ := back i l (j.val+1) (2*m+1) (by omega) le_rfl
  rw [eq,path_first] at h₁
  rw [eq,path_last] at h₂
  exact ⟨h₁,h₂⟩

theorem splits {U : Finset (Vtx n q m)} (h : IsDicut (graph n q r m) U) :
    (∃ i, src i ∈ U ∧ snk i ∉ U) ∧ (∃ i, src i ∈ U ∧ snk (nextBlock i) ∉ U) := by
  obtain ⟨v,hv⟩ := h.1.1
  have hs := (sandwich h.2.1 v).1 hv
  have back (i) : snk (nextBlock i) ∈ U → src i ∈ U := h.2.1 (.inr (i,false))
  have down (i) : snk i ∈ U → src i ∈ U := (sandwich h.2.1 (snk i)).1
  constructor
  · by_contra! hn
    apply h.1.2
    exact eq_univ_of_forall fun w => (sandwich h.2.1 w).2
      (hn w.1 (backward (P := fun i => src i ∈ U)
        (fun i hx => back i (hn _ hx)) v.1 w.1 hs))
  by_contra! hn
  apply h.1.2
  exact eq_univ_of_forall fun w => (sandwich h.2.1 w).2
    (around (P := fun i => snk i ∈ U)
      (fun i hx => hn i (down i hx)) (nextBlock v.1) w.1 (hn v.1 hs))

def paint : Edge n q r m → Track q r ⊕ Bool
  | .inl (.inl (_,l,_)) => .inl l
  | .inl (.inr _) => .inr false
  | .inr (_,b) => .inr b

theorem full (n q r m : ℕ) [NeZero q] : Packs (graph n q r m) (q+r+2) := by
  let α : (Track q r ⊕ Bool) ≃ Fin (q+r+2) := Fintype.equivFinOfCardEq (by simp [Track])
  refine ⟨fun e => α (paint e),fun U hu k => ?_⟩
  obtain ⟨a,rfl⟩ := α.surjective k
  obtain ⟨⟨i,hi,ht⟩,⟨j,hj,hk⟩⟩ := splits hu
  rcases a with l|b
  · by_contra hn
    have step (u : ℕ) (h : u < 2*m+1) : pointOn i l u ∈ U → pointOn i l (u+1) ∈ U :=
      fun hx => Classical.byContradiction fun hy =>
        hn ⟨pathEdge i l ⟨u,h⟩,mem_out.mpr ⟨hx,hy⟩,rfl⟩
    apply ht
    rw [← path_last (r := r) i l]
    exact travel (P := fun u => pointOn i l u ∈ U) (Nat.zero_le _)
      (fun u _ h => step u h) (by rw [path_first]; exact hi)
  exact ⟨.inr (j,b),mem_out.mpr ⟨hj,hk⟩,rfl⟩

theorem minimum (n q r m : ℕ) [NeZero q] : MinimumCut (graph n q r m) (q+r+2) := by
  let i : Fin (n+1) := 0
  let U : Finset (Vtx n q m) := {src i}
  have hl := packing_le_cut (full n q r m)
  have hu : IsDicut (graph n q r m) U := by
    apply dicut_of_out
    · intro e he
      have h := acyclic e
      rw [show (graph n q r m).head e = src i from mem_singleton.mp he] at h
      exact (Nat.not_lt_zero _ h).elim
    exact ⟨.inr (i,false),mem_out.mpr ⟨mem_singleton_self _,by simp [U,graph,endpoints,snk,src]⟩⟩
  let f : Track q r ⊕ Bool → Edge n q r m :=
    Sum.elim (fun l => pathEdge i l 0) (fun b => .inr (i,b))
  have sub : outEdges (graph n q r m) U ⊆ univ.image f := by
    intro e he
    have eq : (graph n q r m).tail e = src i := mem_singleton.mp (mem_out.mp he).1
    rcases e with a|⟨j,b⟩
    · have ho := (internal a).1.symm.trans (congrArg Prod.fst eq)
      have hs := (internal a).2.2.1.symm.trans (congrArg level eq)
      change owner a = i at ho
      change stage a = 0 at hs
      rcases a with ⟨j,l,k⟩|⟨j,u,k⟩
      · change j = i at ho
        have hk : k = 0 := Fin.ext hs
        subst j k
        exact mem_image.mpr ⟨.inl l,mem_univ _,rfl⟩
      change 2*k.val+1 = 0 at hs
      omega
    have hj : j = i := congrArg Prod.fst eq
    subst j
    exact mem_image.mpr ⟨.inr b,mem_univ _,rfl⟩
  refine ⟨hl,U,hu,le_antisymm ((card_le_card sub).trans ?_) (hl U hu)⟩
  simpa [Track] using (card_image_le (s := univ) (f := f))

end WoodallQuarter.RingGraph
