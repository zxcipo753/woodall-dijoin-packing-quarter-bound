module

public import WoodallQuarter.RingGraph

@[expose] public section

noncomputable section

set_option maxHeartbeats 2600000

open Finset
open scoped Classical
open scoped Fin.NatCast

namespace WoodallQuarter.RingGraph

variable {n q r m : ℕ}

def Flat (U : Finset (Vtx n q m)) : Prop :=
  ∀ i, (src i ∈ U ↔ src 0 ∈ U) ∧ (snk i ∈ U ↔ src 0 ∈ U)

theorem flat_compl (U : Finset (Vtx n q m)) : Flat Uᶜ ↔ Flat U := by
  simp only [Flat,mem_compl,not_iff_not]

-- Traverse a channel forward on its paths and backward on its links.
def follows (l : Track q r) (b : Bool) (e : Edge n q r m) : Prop :=
  (∃ i k, e = pathEdge i l k) ∨ ∃ i, e = .inr (i,b)

def forward (e : Edge n q r m) : Bool := e.isLeft

variable [NeZero q] {U : Finset (Vtx n q m)}

theorem channel (h : ¬Flat U) (l : Track q r) (b : Bool) :
    ∃ e : Edge n q r m, follows l b e ∧
      e ∈ outEdges ((graph n q r m).dir (forward e)) U := by
  by_contra hn
  have path (i : Fin (n+1)) : src i ∈ U → snk i ∈ U := by
    rw [← path_first (m := m) i l,← path_last (m := m) i l]
    apply travel (P := fun k => pointOn i l k ∈ U) (Nat.zero_le _)
    exact fun k _ hk hx => Classical.byContradiction fun hy =>
      hn ⟨pathEdge i l ⟨k,hk⟩,.inl ⟨i,_,rfl⟩,mem_out.mpr ⟨hx,hy⟩⟩
  have link (i) : snk (nextBlock i) ∈ U → src i ∈ U :=
    fun hx => Classical.byContradiction fun hy =>
      hn ⟨.inr (i,b),.inr ⟨i,rfl⟩,mem_out.mpr ⟨hx,hy⟩⟩
  have back := backward (P := fun i => src i ∈ U) (fun i hx => link i (path _ hx))
  have sinkBack := backward (P := fun i => snk i ∈ U) (fun i hx => path i (link i hx))
  exact h fun i => ⟨⟨back i 0,back 0 i⟩,⟨fun hu => link 0 (sinkBack i _ hu),
    fun hu => path i (back 0 i hu)⟩⟩

theorem two_channel (h : ¬Flat U) (l : Track q r) (b : Bool) :
    2 ≤ ((boundary (graph n q r m) U).filter (follows l b)).card := by
  obtain ⟨e,he,he'⟩ := channel h l b
  obtain ⟨f,hf,hf'⟩ := channel (mt (flat_compl U).mp h) l b
  have cross {W : Finset (Vtx n q m)} {a : Edge n q r m}
      (ha : a ∈ outEdges ((graph n q r m).dir (forward a)) W) :
      a ∈ boundary (graph n q r m) W := by
    rw [← boundary_dir _ (forward a)]
    exact mem_boundary.mpr fun h' => (mem_out.mp ha).2 (h'.mp (mem_out.mp ha).1)
  have hc := cross hf'
  rw [mem_boundary] at hc
  simp only [Cross,mem_compl,not_iff_not] at hc
  refine one_lt_card.mpr ⟨e,mem_filter.mpr ⟨cross he',he⟩,f,mem_filter.mpr
    ⟨mem_boundary.mpr hc,hf⟩,?_⟩
  intro eq
  subst f
  exact mem_compl.mp (mem_out.mp hf').1 (mem_out.mp he').1

omit [NeZero q] in
theorem four_of_two {E : Type} (B : Finset E) (p z : E → Prop)
    (hp : 2 ≤ (B.filter p).card) (hz : 2 ≤ (B.filter z).card)
    (hn : ∀ e, p e → z e → False) : 4 ≤ B.card := by
  classical
  have hd : Disjoint (B.filter p) (B.filter z) := disjoint_left.mpr
    fun e h g => hn e (mem_filter.mp h).2 (mem_filter.mp g).2
  have hc := card_le_card (union_subset (filter_subset p B) (filter_subset z B))
  rw [card_union_of_disjoint hd] at hc
  omega

theorem terminal (hr : 0 < r) (h : ¬Flat U) : 4 ≤ (boundary (graph n q r m) U).card := by
  apply four_of_two _ _ _ (two_channel h (.inl 0) true) (two_channel h (.inr ⟨0,hr⟩) false)
  intro e h₁ h₂
  rcases h₁ with ⟨i,j,rfl⟩|⟨i,rfl⟩ <;>
    rcases h₂ with ⟨x,y,he⟩|⟨x,he⟩ <;> simp [pathEdge] at he

def onPath (i : Fin (n+1)) (l : Track q r) (e : Edge n q r m) : Prop :=
  ∃ j, e = pathEdge i l j

theorem double_cross (hs : src (0 : Fin (n+1)) ∉ U) (hf : Flat U)
    (i : Fin (n+1)) (l : Track q r) (k : ℕ) (hk : k ≤ 2*m+1) (hv : pointOn i l k ∈ U) :
    2 ≤ ((boundary (graph n q r m) U).filter (onPath i l)).card := by
  have a : ∃ j : Fin (2*m+1), j.val < k ∧ pathEdge i l j ∈ boundary (graph n q r m) U := by
    by_contra! hn
    apply hs
    apply (hf i).1.mp
    rw [← path_first (m := m) i l]
    refine (Layers.along (P := fun u => pointOn i l u ∈ U) (Nat.zero_le k) ?_).mpr hv
    intro u _ hu
    exact Classical.byContradiction fun h => hn ⟨u,by omega⟩ hu (mem_boundary.mpr h)
  have b : ∃ j : Fin (2*m+1), k ≤ j.val ∧ pathEdge i l j ∈ boundary (graph n q r m) U := by
    by_contra! hn
    apply hs
    apply (hf i).2.mp
    rw [← path_last (m := m) i l]
    refine (Layers.along (P := fun u => pointOn i l u ∈ U) hk ?_).mp hv
    intro u hu hj
    exact Classical.byContradiction fun h => hn ⟨u,hj⟩ hu (mem_boundary.mpr h)
  obtain ⟨x,hx,hx'⟩ := a
  obtain ⟨y,hy,hy'⟩ := b
  refine one_lt_card.mpr ⟨_,mem_filter.mpr ⟨hx',⟨x,rfl⟩⟩,_,mem_filter.mpr ⟨hy',⟨y,rfl⟩⟩,?_⟩
  intro h
  have he : x = y := congrArg (fun e : StepArc n q r m => e.2.2) (Sum.inl.inj (Sum.inl.inj h))
  omega

theorem flat_size (hr : 0 < r) (ht : q = r ∨ q = r+1)
    (hU : U.Nonempty) (hf : Flat U) (hs : src (0 : Fin (n+1)) ∉ U) :
    3 ≤ (boundary (graph n q r m) U).card ∧ (q = r → 4 ≤ (boundary (graph n q r m) U).card) := by
  let B := boundary (graph n q r m) U
  have two_paths (i : Fin (n+1)) (j : Fin (2*m)) (x : Fin q) (hv : (i,Sum.inr (x,j)) ∈ U)
      (hx : q-r ≤ x.val) : 4 ≤ B.card := by
    let l : Track q r := .inl (x - offset q r (j.val+1))
    let y : Fin r := ⟨x.val-(q-r),by omega⟩
    have he : position (Sum.inr y : Track q r) (j.val+1) = x := by
      apply Fin.ext
      change (y.val+(q-r)) % q = x.val
      rw [show y.val+(q-r) = x.val from Nat.sub_add_cancel hx,Nat.mod_eq_of_lt x.isLt]
    have h₁ : pointOn i l (j.val+1) ∈ U := by
      rw [show (pointOn i l (j.val+1) : Vtx n q m) = _ from through (r := r) i x j]
      exact hv
    have h₂ : pointOn i (Sum.inr y : Track q r) (j.val+1) ∈ U := by
      rw [pointOn,he,at_internal]; exact hv
    apply four_of_two _ _ _ (double_cross hs hf i l _ (by omega) h₁)
      (double_cross hs hf i _ _ (by omega) h₂)
    rintro _ ⟨k,rfl⟩ ⟨u,h⟩
    simp [pathEdge,l] at h
  obtain ⟨⟨i,v⟩,hv⟩ := hU
  rcases v with (_|_)|⟨x,j⟩
  · exact (hs ((hf i).1.mp hv)).elim
  · exact (hs ((hf i).2.mp hv)).elim
  by_cases high : 4 ≤ B.card
  · exact ⟨le_trans (by decide : 3 ≤ 4) high,fun _ => high⟩
  have low : x.val < q-r := lt_of_not_ge (fun hx => high (two_paths i j x hv hx))
  have gap : q = r+1 := by omega
  have hzero : x = 0 := Fin.ext (show x.val = 0 by omega)
  subst x
  refine ⟨?_,fun he => (by omega : False).elim⟩
  let a : Fin m := ⟨j.val/2,by omega⟩
  let j₁ : Fin (2*m) := ⟨2*a.val,by omega⟩
  let j₂ : Fin (2*m) := ⟨2*a.val+1,by omega⟩
  let e : Edge n q r m := .inl (.inr (i,⟨0,by omega⟩,a))
  by_contra! small
  have single (l : Track q r) (u : Fin (2*m)) (h : pointOn i l (u.val+1) ∈ U) :
      B ⊆ B.filter (onPath i l) := by
    have bound := double_cross hs hf i l (u.val+1) (by omega) h
    exact (eq_of_subset_of_card_le (filter_subset (onPath i l) B)
      ((Nat.lt_succ_iff.mp small).trans bound)).symm.subset
  let lane := fun u : Fin (2*m) => (Sum.inl (0 - offset q r (u.val+1)) : Track q r)
  have mem (u : Fin (2*m)) (h : (i,Sum.inr (0,u)) ∈ U) :
      pointOn i (lane u) (u.val+1) ∈ U := by
    unfold lane
    rw [through]; exact h
  have he : e ∉ B := by
    intro he'
    obtain ⟨k,hk⟩ := (mem_filter.mp (single _ j (mem _ hv) he')).2
    simp [e,pathEdge] at hk
  have cross : ((graph n q r m).tail e ∈ U ↔ (graph n q r m).head e ∈ U) :=
    Classical.byContradiction fun h => he (mem_boundary.mpr h)
  change atPos i 0 (j₁.val+1) ∈ U ↔ atPos i 0 (j₂.val+1) ∈ U at cross
  rw [at_internal,at_internal] at cross
  have hj : j = j₁ ∨ j = j₂ := by
    simp only [Fin.ext_iff,j₁,j₂,a]
    omega
  have hits : (i,Sum.inr (0,j₁)) ∈ U ∧ (i,Sum.inr (0,j₂)) ∈ U := by
    rcases hj with h|h <;> rw [h] at hv
    · exact ⟨hv,cross.mp hv⟩
    exact ⟨cross.mpr hv,hv⟩
  have h₁ := mem j₁ hits.1
  have h₂ := mem j₂ hits.2
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (double_cross hs hf i _ _ (by omega) h₁))
  obtain ⟨k,hk⟩ := (mem_filter.mp hz).2
  obtain ⟨u,hu⟩ := (mem_filter.mp (single _ j₂ h₂ (mem_filter.mp hz).1)).2
  have heq : lane j₁ = lane j₂ :=
    congrArg (fun p : StepArc n q r m => p.2.1) (Sum.inl.inj (Sum.inl.inj (hk.symm.trans hu)))
  have diff : offset q r (j₂.val+1) = offset q r (j₁.val+1) + 1 := by
    have div : (j₂.val+1)/2 = (j₁.val+1)/2+1 := by simp only [j₁,j₂]; omega
    simp only [offset,ite_eq_right (by omega : q ≠ r),div,Nat.cast_add,Nat.cast_one]
  have he' : 0 - offset q r (j₁.val+1) = 0 - offset q r (j₂.val+1) := Sum.inl.inj heq
  rw [diff,sub_right_inj] at he'
  have hn : (1 : Fin q) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change 1 % q = 0 at hh
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hh
    contradiction
  exact hn (add_left_cancel ((add_zero _).trans he') |>.symm)

theorem connected (n q r m : ℕ) [NeZero q] (hr : 0 < r) (ht : q = r ∨ q = r+1) :
    EdgeConn (graph n q r m) 3 ∧ (q = r → EdgeConn (graph n q r m) 4) := by
  have both (W : Finset (Vtx n q m)) (hw : Shore W) :
      3 ≤ (boundary (graph n q r m) W).card ∧ (q = r → 4 ≤ (boundary (graph n q r m) W).card) := by
    by_cases hf : Flat W
    · by_cases hs : src (0 : Fin (n+1)) ∈ W
      · have hne : Wᶜ.Nonempty := by
          by_contra hn
          exact hw.2 (eq_univ_of_forall fun v => Classical.byContradiction fun h =>
            hn ⟨v,mem_compl.mpr h⟩)
        have eq : boundary (graph n q r m) Wᶜ = boundary (graph n q r m) W := by
          ext e
          simp only [mem_boundary,Cross,mem_compl,not_iff_not]
        rw [← eq]
        exact flat_size hr ht hne ((flat_compl _).mpr hf) (fun h => mem_compl.mp h hs)
      exact flat_size hr ht hw.1 hf hs
    have hi := terminal hr hf
    exact ⟨le_trans (by decide : 3 ≤ 4) hi,fun _ => hi⟩
  exact ⟨fun W hw => (both W hw).1,fun he W hw => (both W hw).2 he⟩

theorem no_five (hr : 0 < r) (o : Vtx n q m) : ¬Five (graph n q r m) o := by
  rintro ⟨F,hF,hel,dis⟩
  have all (Q) (hq : Q ∈ F) : src (0 : Fin (n+1)) ∈ Q := by
    obtain ⟨_,_,hb,b,_,S,hs,hS,_⟩ := hel Q hq
    have flat : Flat Q := Classical.byContradiction fun hn => by
      have h := terminal hr hn
      omega
    obtain ⟨v,hv⟩ := hS.1
    cases b
    · have h : Ideal (graph n q r m) Sᶜ := fun e => by
        simp only [mem_compl]
        exact mt (hS.2.1 e)
      apply (flat v.1).2.mp
      apply hs
      by_contra hn
      exact mem_compl.mp ((sandwich h v).2 (mem_compl.mpr hn)) hv
    exact (flat v.1).1.mp (hs ((sandwich (show Ideal (graph n q r m) S from hS.2.1) v).1 hv))
  have hsmall : F.card ≤ 1 := card_le_one.mpr fun Q hq P hp =>
    Classical.byContradiction fun hn => disjoint_left.mp (dis Q hq P hp hn) (all Q hq) (all P hp)
  omega

end WoodallQuarter.RingGraph
