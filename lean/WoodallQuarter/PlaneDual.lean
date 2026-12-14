module

public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 2600000

open Finset
open scoped Classical

namespace WoodallQuarter.Plane

variable {V F A : Type} [Fintype V] [Fintype F] [Fintype A]
  [DecidableEq V] [DecidableEq F] [DecidableEq A]

-- Combinatorial plane data. The last equation is the signed corner
-- incidence at one vertex of one facial walk, including repeated visits.
def PlanePair (D : Net V A) (E : Net F A) : Prop :=
  Spans D univ ∧ Spans E univ ∧ Fintype.card V + Fintype.card F = Fintype.card A + 2 ∧
    ∀ v f, ∑ e, signAt D {v} e * signAt E {f} e = 0

def balanced (E : Net F A) (x : A → ℝ) : Prop := ∀ Y, flux E Y x = 0

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem sign_sum (D : Net V A) (X : Finset V) (e : A) :
    ∑ v ∈ X, signAt D {v} e = signAt D X e := by
  simp [signAt,bit,sum_sub_distrib]

omit [DecidableEq A] in
theorem orthogonal {D : Net V A} {E : Net F A} (h : PlanePair D E)
    (X : Finset V) (Y : Finset F) : ∑ e, signAt D X e * signAt E Y e = 0 := by
  simp_rw [← sign_sum D X,← sign_sum E Y]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro v _
  rw [sum_comm]
  exact sum_eq_zero fun f _ => h.2.2.2 v f

omit [DecidableEq A] in
theorem telescope {D : Net V A} {E : Net F A} (h : PlanePair D E)
    (p : V → ℝ) : balanced E (fun e => p (D.tail e) - p (D.head e)) := by
  intro Y
  have eq (e) : p (D.tail e) - p (D.head e) = ∑ v, p v * signAt D {v} e := by
    simp [signAt,bit,mul_sub,mul_ite,sum_sub_distrib]
  unfold flux
  simp_rw [eq]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  calc
    _ = p v * ∑ e, signAt D {v} e * signAt E Y e := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = 0 := by rw [orthogonal h,mul_zero]

theorem primal_tree {D : Net V A} {E : Net F A} (h : PlanePair D E) :
    ∃ T, Tree D T ∧ Spans E Tᶜ := by
  obtain ⟨T,_,link,hh⟩ := kruskal D (fun _ => 0) univ
  have tree : Tree D T := by
    refine ⟨fun x y U hu => h.1 x y U (fun e he => link e he U hu),fun e he => ?_⟩
    obtain ⟨X,hx,hn,_⟩ := hh e he
    exact ⟨X,hx,hn⟩
  refine ⟨T,tree,fun x y Y hy => h.2.1 x y Y (fun e _ => ?_)⟩
  by_cases he : e ∈ T
  · by_contra hcross
    obtain ⟨X,hx,hn⟩ := tree.2 e he
    have eq := orthogonal h X Y
    rw [sum_eq_single e] at eq
    · exact (mul_ne_zero (fun hz => sign_zero.mp hz hx) (fun hz => sign_zero.mp hz hcross)) eq
    · intro j _ hj
      by_cases ht : j ∈ T
      · rw [sign_zero.mpr (hn j ht hj),zero_mul]
      rw [sign_zero.mpr (show ¬Cross E Y j from fun h' => h' (hy j (mem_compl.mpr ht))),mul_zero]
    simp
  exact hy e (mem_compl.mpr he)

theorem tension {D : Net V A} {E : Net F A} (h : PlanePair D E)
    (o : V) (r : F) (x : A → ℝ) (hx : balanced E x) :
    ∃ p : V → ℝ, ∀ e, x e = p (D.tail e) - p (D.head e) := by
  obtain ⟨T,tree,span⟩ := primal_tree h
  have cuts : ∀ i : A, ∃ X, i ∈ T → Cross D X i ∧ ∀ j ∈ T, j ≠ i → ¬Cross D X j := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨X,hX⟩ := tree.2 i hi
      exact ⟨X,fun _ => hX⟩
    exact ⟨∅,fun hh => (hi hh).elim⟩
  choose X hX using cuts
  let p := fun v => ∑ i ∈ T, x i * signAt D (X i) i * bit (X i) v
  let y := fun e => p (D.tail e) - p (D.head e)
  have same (e) (he : e ∈ T) : x e = y e := by
    unfold y p
    rw [← sum_sub_distrib,sum_eq_single_of_mem e he]
    · rw [← mul_sub]
      change x e = x e * signAt D (X e) e * signAt D (X e) e
      rw [mul_assoc,sign_sq (hX e he).1,mul_one]
    intro i hi hn
    rw [← mul_sub]
    change x i * signAt D (X i) i * signAt D (X i) e = 0
    rw [sign_zero.mpr ((hX i hi).2 e he hn.symm),mul_zero]
  have small : (Tᶜ).card + 1 ≤ Fintype.card F := by
    have a := spanning_size tree.1 o
    have b := h.2.2.1
    have c := card_le_univ T
    rw [card_compl]
    omega
  refine ⟨p,fun e => ?_⟩
  by_cases he : e ∈ T
  · exact same e he
  have miss : ¬Spans E ((Tᶜ).erase e) := by
    intro h'
    have a := spanning_size h' r
    have b := card_erase_add_one (mem_compl.mpr he)
    omega
  unfold Spans Linked at miss
  obtain ⟨u,hu⟩ := not_forall.mp miss
  obtain ⟨v,hv⟩ := not_forall.mp hu
  obtain ⟨Y,hy⟩ := not_forall.mp hv
  obtain ⟨closed,hn⟩ := not_imp.mp hy
  have cross : Cross E Y e := by
    intro h'
    apply hn
    apply span u v Y
    intro j hj
    by_cases hj' : j = e
    · subst j; exact h'
    exact closed j (mem_erase.mpr ⟨hj',hj⟩)
  have eq : (∑ j, signAt E Y j * (x j - y j)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((hx Y).trans (telescope h p Y).symm)
  rw [sum_eq_single e] at eq
  · exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left fun hz => sign_zero.mp hz cross)
  · intro j _ hj
    by_cases ht : j ∈ T
    · rw [same j ht,sub_self,mul_zero]
    have hh : ¬Cross E Y j := fun ha => ha (closed j (mem_erase.mpr ⟨hj,mem_compl.mpr ht⟩))
    rw [sign_zero.mpr hh,zero_mul]
  simp

-- Minimal nonempty sets closed under taking a directed successor
-- are precisely the directed circuits. This definition retains loops.
def Live (E : Net F A) (B : Finset A) : Prop :=
  B.Nonempty ∧ ∀ e ∈ B, ∃ j ∈ B, E.head e = E.tail j

def Circuit (E : Net F A) (B : Finset A) : Prop :=
  Live E B ∧ ∀ W ⊆ B, Live E W → W = B

omit [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] in
theorem minimal {E : Net F A} {B : Finset A} (h : Live E B) : ∃ W ⊆ B, Circuit E W := by
  let L := B.powerset.filter (Live E)
  obtain ⟨W,hw,hm⟩ := L.exists_min_image card
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨hw',hl⟩ := mem_filter.mp hw
  have sub := mem_powerset.mp hw'
  exact ⟨W,sub,hl,fun U hu hh => eq_of_subset_of_card_le hu
    (hm U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans sub),hh⟩))⟩

omit [Fintype F] in
theorem circulation {E : Net F A} {B : Finset A} (h : Circuit E B) :
    balanced E (fun e => if e ∈ B then 1 else 0) := by
  have successor : ∀ e, ∃ j, e ∈ B → j ∈ B ∧ E.head e = E.tail j := by
    intro e
    by_cases he : e ∈ B
    · obtain ⟨j,hj⟩ := h.1.2 e he
      exact ⟨j,fun _ => hj⟩
    exact ⟨e,fun hh => (he hh).elim⟩
  choose a ha using successor
  have sub : B.image a ⊆ B := image_subset_iff.mpr fun e he => (ha e he).1
  have eq := h.2 (B.image a) sub ⟨h.1.1.image a,fun j hj =>
    ⟨a j,mem_image_of_mem a (sub hj),(ha j (sub hj)).2⟩⟩
  have inj : Set.InjOn a B := card_image_iff.mp (congrArg card eq)
  intro U
  unfold flux
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_of_subset (subset_univ _)]
  unfold signAt
  rw [sum_sub_distrib,sub_eq_zero]
  calc
    _ = ∑ e ∈ B.image a, bit U (E.tail e) := by rw [eq]
    _ = _ := by rw [sum_image inj]; exact sum_congr rfl fun j hj => by rw [(ha j hj).2]

theorem circuit_cut {D : Net V A} {E : Net F A} (h : PlanePair D E) (o : V) (r : F)
    {B : Finset A} (hc : Circuit E B) : ∃ X, IsDicut D X ∧ outEdges D X ⊆ B := by
  obtain ⟨p,hp⟩ := tension h o r _ (circulation hc)
  obtain ⟨a,ha⟩ := hc.1.1
  let X := univ.filter fun v => p (D.head a) < p v
  have mem (v) : v ∈ X ↔ p (D.head a) < p v := by simp [X]
  have le (e) : p (D.head e) ≤ p (D.tail e) := by
    have := hp e
    split at this <;> linarith
  have hi : Ideal D X := fun e he => (mem _).mpr (((mem _).mp he).trans_le (le _))
  have ht := hp a
  rw [ite_eq_left ha] at ht
  refine ⟨X,dicut_of_out hi ⟨a,mem_out.mpr ⟨(mem _).mpr (by linarith),
    fun h' => (lt_irrefl _) ((mem _).mp h')⟩⟩,fun e he => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_out.mp he
  rw [mem] at h₁ h₂
  by_contra hn
  have := hp e
  rw [ite_eq_right hn] at this
  linarith

omit [DecidableEq A] in
theorem cut_live {D : Net V A} {E : Net F A} (h : PlanePair D E)
    {X : Finset V} (hx : IsDicut D X) : Live E (outEdges D X) := by
  have nonneg (e) : 0 ≤ signAt D X e := by
    have hi := hx.2.1 e
    unfold signAt bit
    by_cases ht : D.tail e ∈ X <;> by_cases hh : D.head e ∈ X
    · simp [ht,hh]
    · simp [ht,hh]
    · exact (ht (hi hh)).elim
    · simp [ht,hh]
  refine ⟨hx.2.2,fun e he => ?_⟩
  by_contra hn
  let Y := ({E.head e} : Finset F)
  have le (a) (_ : a ∈ (univ : Finset A)) : signAt D X a * signAt E Y a ≤ 0 := by
    by_cases ha : a ∈ outEdges D X
    · have ht : E.tail a ∉ Y := fun h' => hn ⟨a,ha,(mem_singleton.mp h').symm⟩
      apply mul_nonpos_of_nonneg_of_nonpos (nonneg _)
      unfold signAt bit
      rw [ite_eq_right ht]
      split <;> norm_num
    rw [out_eq_boundary hx.2.1] at ha
    exact (mul_eq_zero_of_left (sign_zero.mpr (mt mem_boundary.mpr ha)) _).le
  have lt : signAt D X e * signAt E Y e < 0 := by
    obtain ⟨ht,hh⟩ := mem_out.mp he
    have ht' : E.tail e ∉ Y := fun h' => hn ⟨e,he,(mem_singleton.mp h').symm⟩
    have hh' : E.head e ∈ Y := mem_singleton_self _
    simp [signAt,bit,ht,hh,ht',hh']
  have bad := sum_lt_sum le ⟨e,mem_univ _,lt⟩
  rw [orthogonal h,sum_const_zero] at bad
  exact (lt_irrefl _) bad

end WoodallQuarter.Plane
