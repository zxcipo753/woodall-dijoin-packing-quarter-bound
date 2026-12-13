module

public import WoodallQuarter.DigraphCore

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

namespace Separation

variable {S : Type}

def evalRows (F : Finset S) (p : S → ℝ) (u : S → ℤ) : ℝ :=
  ∑ s ∈ F, p s * (u s : ℝ)

-- Cancel a positive and a negative entry by taking integral copies of the two rows.
def cancelAt (s : S) (u v : S → ℤ) : S → ℤ :=
  fun j => -v s * u j + u s * v j

theorem interval (R : Finset (S → ℤ)) (s : S) (f : (S → ℤ) → ℝ)
    (hn : ∀ v ∈ R, v s ≤ 0 → 0 < f v)
    (hp : ∀ u ∈ R, 0 < u s → ∀ v ∈ R, v s < 0 →
      0 < -(v s : ℝ) * f u + (u s : ℝ) * f v) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ u ∈ R, 0 < a * u s + f u := by
  let L := insert 0 ((R.filter (fun u => 0 < u s)).image (fun u => -(f u) / (u s : ℝ)))
  let H := (R.filter (fun v => v s < 0)).image (fun v => f v / -(v s : ℝ))
  have sep : ∀ x ∈ L, ∀ y ∈ H, x < y := by
    intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨hv', hvlt⟩ := mem_filter.mp hv
    have hvr : (v s : ℝ) < 0 := by exact_mod_cast hvlt
    rcases mem_insert.mp hx with rfl|hx
    · exact div_pos (hn _ hv' hvlt.le) (neg_pos.mpr hvr)
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hu', hult⟩ := mem_filter.mp hu
    have hur : 0 < (u s : ℝ) := by exact_mod_cast hult
    apply (div_lt_div_iff₀ hur (neg_pos.mpr hvr)).mpr
    linarith [hp u hu' hult v hv' hvlt]
  obtain ⟨x, hx, hx'⟩ := L.exists_max_image id ⟨_, mem_insert_self _ _⟩
  have ha : ∃ a, x < a ∧ ∀ y ∈ H, a < y := by
    rcases H.eq_empty_or_nonempty with h|h
    · exact ⟨x+1, by linarith, by rw [h]; simp⟩
    obtain ⟨y, hy, hy'⟩ := H.exists_min_image id h
    obtain ⟨a, h₁, h₂⟩ := exists_between (sep x hx y hy)
    exact ⟨a, h₁, fun z hz => h₂.trans_le (hy' z hz)⟩
  obtain ⟨a, ha, hb⟩ := ha
  have ha' : 0 ≤ a := le_trans (hx' 0 (mem_insert_self _ _)) ha.le
  refine ⟨a, ha', fun u hu => ?_⟩
  rcases lt_trichotomy (u s) 0 with h|h|h
  · have hh := hb _ (mem_image_of_mem _ (mem_filter.mpr ⟨hu, h⟩))
    have hr : (u s : ℝ) < 0 := by exact_mod_cast h
    linarith [(lt_div_iff₀ (neg_pos.mpr hr)).mp hh]
  · simpa [h] using hn u hu h.le
  · have hh : -f u / (u s : ℝ) < a :=
      lt_of_le_of_lt (hx' _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hu, h⟩)))) ha
    have hr : 0 < (u s : ℝ) := by exact_mod_cast h
    linarith [(div_lt_iff₀ hr).mp hh]

-- A constructive finite strict separation alternative, eliminating one strategy at a time.
theorem separate (F : Finset S) (P : (S → ℤ) → Prop)
    (hc : ∀ u v, P u → P v → ∀ s, 0 < u s → v s < 0 → P (cancelAt s u v))
    (hw : ∀ u, P u → ∃ s ∈ F, 0 < u s)
    (R : Finset (S → ℤ)) (hr : ∀ u ∈ R, P u) :
    ∃ p : S → ℝ, (∀ s, 0 ≤ p s) ∧ ∀ u ∈ R, 0 < evalRows F p u := by
  classical
  induction F using Finset.induction_on generalizing P R with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun u hu => ?_⟩
    obtain ⟨i, hi, _⟩ := hw _ (hr u hu)
    exact (notMem_empty i hi).elim
  | @insert s F hs ih =>
    let Q := fun u => P u ∧ u s ≤ 0
    let N := R.filter fun u => u s ≤ 0
    let B := (R ×ˢ R).filter fun z => 0 < z.1 s ∧ z.2 s < 0
    let R' := N ∪ B.image fun z => cancelAt s z.1 z.2
    have hQ : ∀ u v, Q u → Q v → ∀ j, 0 < u j → v j < 0 → Q (cancelAt j u v) := by
      intro u v hu hv j hj h'
      exact ⟨hc _ _ hu.1 hv.1 _ hj h', add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by omega) hu.2)
        (mul_nonpos_of_nonneg_of_nonpos hj.le hv.2)⟩
    have win : ∀ u, Q u → ∃ j ∈ F, 0 < u j := by
      intro u hu
      obtain ⟨j, hj, hj'⟩ := hw _ hu.1
      exact ⟨j, (mem_insert.mp hj).resolve_left (fun h => hu.2.not_gt (h ▸ hj')), hj'⟩
    have sub : ∀ u ∈ R', Q u := by
      intro u hu
      rcases mem_union.mp hu with h|h
      · exact ⟨hr _ (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      obtain ⟨⟨v,z⟩, h', rfl⟩ := mem_image.mp h
      obtain ⟨hm, ha, hb⟩ := mem_filter.mp h'
      obtain ⟨hv, hz⟩ := mem_product.mp hm
      exact ⟨hc _ _ (hr _ hv) (hr _ hz) _ ha hb, by dsimp [cancelAt]; nlinarith⟩
    obtain ⟨p, hp, hp'⟩ := ih Q hQ win R' sub
    have hneg (v) (hv : v ∈ R) (h : v s ≤ 0) :=
      hp' v (mem_union_left _ (mem_filter.mpr ⟨hv,h⟩))
    have hpair (u) (hu : u ∈ R) (ha : 0 < u s) (v) (hv : v ∈ R) (hb : v s < 0) :
        0 < -(v s : ℝ) * evalRows F p u + (u s : ℝ) * evalRows F p v := by
      have hm : (u,v) ∈ B := mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩, ha, hb⟩
      apply lt_of_lt_of_eq (hp' _ (mem_union_right N (mem_image_of_mem _ hm)))
      simp only [evalRows, cancelAt, Int.cast_add, Int.cast_neg, Int.cast_mul, mul_sum,
        ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    obtain ⟨a, ha, h⟩ := interval R s (evalRows F p) hneg hpair
    refine ⟨Function.update p s a, fun j => ?_, fun u hu => ?_⟩
    · by_cases hj : j = s <;> simp [hj, ha, hp]
    · unfold evalRows
      rw [sum_insert hs, Function.update_self]
      refine lt_of_lt_of_eq (h u hu) (congrArg (fun r => a * (u s : ℝ) + r) ?_)
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hs)]

def Copies (R : Finset (S → ℤ)) (u : S → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → S → ℤ),
    (∀ i, g i ∈ R) ∧ ∀ s, u s = ∑ i, g i s

theorem alternative [Fintype S] (R : Finset (S → ℤ)) (hne : R.Nonempty)
    (h : ∀ (I : Type) [Fintype I] [Nonempty I] (g : I → S → ℤ),
      (∀ i, g i ∈ R) → ∃ s, 0 < ∑ i, g i s) :
    ∃ p : S → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧ ∀ u ∈ R, 0 < evalRows univ p u := by
  have hc : ∀ u v, Copies R u → Copies R v → ∀ s, 0 < u s → v s < 0 →
      Copies R (cancelAt s u v) := by
    rintro u v ⟨I, iF, ine, f, hf, he⟩ ⟨J, jF, jne, g, hg, hd⟩ s hu hv
    have : Nonempty (Fin (-(v s)).toNat) := ⟨⟨0, by omega⟩⟩
    let K := (Fin (-(v s)).toNat × I) ⊕ (Fin (u s).toNat × J)
    let w : K → S → ℤ := Sum.elim (fun z => f z.2) (fun z => g z.2)
    refine ⟨K, inferInstance, inferInstance, w, ?_, ?_⟩
    · rintro (z|z)
      · exact hf _
      · exact hg _
    · intro j
      change -v s * u j + u s * v j = ∑ a : (Fin (-(v s)).toNat × I) ⊕ (Fin (u s).toNat × J), w a j
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
      simp only [w,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg (neg_nonneg.mpr hv.le)]
      rw [he j,hd j]
  have hw : ∀ u, Copies R u → ∃ s ∈ univ, 0 < u s := by
    rintro u ⟨I, iF, ine, g, hg, he⟩
    obtain ⟨s, hs⟩ := h I g hg
    exact ⟨s, mem_univ _, by rw [he]; exact hs⟩
  obtain ⟨p, hp, hp'⟩ := separate univ _ hc hw R
    (fun u hu => ⟨Unit, inferInstance, inferInstance, fun _ => u, fun _ => hu, by simp⟩)
  have ht : 0 < ∑ s, p s := by
    obtain ⟨u, hu⟩ := hne
    by_contra! hn
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := p) (fun i _ => hp i)).mp
      (le_antisymm hn (sum_nonneg fun i _ => hp i))
    exact (hp' _ hu).ne (by simp [evalRows, fun i => hz i (mem_univ _)])
  refine ⟨fun s => p s / ∑ i, p i, fun s => div_nonneg (hp s) ht.le, ?_, fun u hu => ?_⟩
  · rw [← sum_div, div_self ht.ne']
  · simp only [evalRows, div_mul_eq_mul_div, ← sum_div]
    exact div_pos (hp' u hu) ht

end Separation

variable {V A I : Type} [DecidableEq V] [Fintype A]

def load (D : Net V A) (F : Finset I) (R : I → Finset V) (e : A) : ℕ :=
  (F.filter fun i => e ∈ outEdges D (R i)).card

def Clean (D : Net V A) (o : V) (F : Finset I) (R : I → Finset V) : Prop :=
  (∀ i ∈ F, Row D o (R i) ∧ Internal D (R i)) ∧
    ∀ i ∈ F, ∀ j ∈ F, ¬Disjoint (R i) (R j) → R i ⊆ R j ∨ R j ⊆ R i

omit [Fintype A] [DecidableEq V] in
theorem single_change [DecidableEq I] (F : Finset I) (R : I → Finset V)
    (i : I) (hi : i ∈ F) (U : Finset V) (f : Finset V → ℕ) :
    (∑ j ∈ F, f (Function.update R i U j)) + f (R i) = (∑ j ∈ F, f (R j)) + f U := by
  rw [← sum_erase_add _ (fun j => f (Function.update R i U j)) hi,
    ← sum_erase_add _ (fun j => f (R j)) hi, Function.update_self]
  have he : (∑ j ∈ F.erase i, f (Function.update R i U j)) = ∑ j ∈ F.erase i, f (R j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  omega

theorem uncross [Fintype V] [Fintype I] (D : Net V A) (o : V) (F : Finset I)
    (W : I → Finset V) (hw : ∀ i ∈ F, Row D o (W i)) :
    ∃ R, Clean D o F R ∧ ∀ e, load D F R e ≤ load D F W e := by
  classical
  let good := fun R : I → Finset V => (∀ i ∈ F, Row D o (R i)) ∧ ∀ e, load D F R e ≤ load D F W e
  let size := fun R : I → Finset V => ∑ i ∈ F, (R i).card
  let sq := fun R : I → Finset V => ∑ i ∈ F, (R i).card ^ 2
  let G := univ.filter good
  obtain ⟨P, hP, hmin⟩ := G.exists_min_image size
    ⟨W, mem_filter.mpr ⟨mem_univ _, hw, fun _ => le_rfl⟩⟩
  obtain ⟨R, hR, hmax⟩ := (G.filter fun R => size R = size P).exists_max_image sq
    ⟨P, mem_filter.mpr ⟨hP, rfl⟩⟩
  obtain ⟨hg, he⟩ := mem_filter.mp hR
  obtain ⟨hr, hl⟩ := (mem_filter.mp hg).2
  have ht (i) (hi : i ∈ F) (U : Finset V) (e : A) :
      load D F (Function.update R i U) e + (if e ∈ outEdges D (R i) then 1 else 0) =
      load D F R e + (if e ∈ outEdges D U then 1 else 0) := by
    simpa only [sum_boole, Nat.cast_id, load] using
      single_change F R i hi U (fun T => if e ∈ outEdges D T then 1 else 0)
  refine ⟨R, ⟨fun i hi => ⟨hr i hi, ?_⟩, ?_⟩, hl⟩
  · intro U hn hs
    by_contra! hb
    have ha := (hr i hi).2.2
    have hu : Row D o U := by
      refine ⟨hn, fun ho => (hr i hi).2.1 (hs.1 ho), fun e hh => ?_⟩
      have hd := hb e (ha e (hs.1 hh)) (hs.1 hh)
      exact (not_not.mp hd).mpr hh
    have hu' : Function.update R i U ∈ G := by
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_, fun e => ?_⟩
      · by_cases hj' : j = i
        · simpa [hj'] using hu
        · simpa [hj'] using hr j hj
      · have hsub : e ∈ outEdges D U → e ∈ outEdges D (R i) := by
          intro h
          obtain ⟨a,b⟩ := mem_out.mp h
          exact mem_out.mpr ⟨hs.1 a, fun c => b ((not_not.mp (hb e (hs.1 a) c)).mp a)⟩
        have a := ht i hi U e
        have b := hl e
        split_ifs at a <;> grind
    have h₁ := hmin _ hu'
    have h₂ := single_change F R i hi U card
    have h₃ := card_lt_card hs
    unfold size at h₁ he
    omega
  · intro i hi j hj hn
    by_contra! h
    obtain ⟨hn₁, hn₂⟩ := h
    have hij : i ≠ j := by rintro rfl; exact hn₁ (Subset.refl _)
    let X := R i ∩ R j
    let Y := R i ∪ R j
    let Z := Function.update R i X
    let B := Function.update Z j Y
    have hz : Z j = R j := Function.update_of_ne hij.symm _ _
    have diff (f : Finset V → ℕ) :
        (∑ k ∈ F, f (B k)) + f (R i) + f (R j) =
        (∑ k ∈ F, f (R k)) + f X + f Y := by
      have h₁ := single_change F R i hi X f
      have h₂ := single_change F Z j hj Y f
      rw [hz] at h₂
      change (∑ k ∈ F, f (B k)) + f (R j) = (∑ k ∈ F, f (Z k)) + f Y at h₂
      change (∑ k ∈ F, f (Z k)) + f (R i) = _ at h₁
      omega
    have hcard : Y.card + X.card = (R i).card + (R j).card := card_union_add_card_inter _ _
    have hx : X.Nonempty := by
      by_contra h'
      exact hn (disjoint_left.mpr fun v hv hw' => h' ⟨v, mem_inter.mpr ⟨hv, hw'⟩⟩)
    obtain ⟨hi₁,hi₂,hi₃⟩ := hr i hi
    obtain ⟨_,hj₂,hj₃⟩ := hr j hj
    have hB : B ∈ G := by
      refine mem_filter.mpr ⟨mem_univ _, fun k hk => ?_, fun e => ?_⟩
      · by_cases hkj : k = j
        · subst k
          simp only [B, Function.update_self]
          exact ⟨hi₁.mono subset_union_left, by simp [Y, hi₂, hj₂], fun e ha => by
            rcases mem_union.mp ha with ha|ha
            · exact mem_union_left _ (hi₃ e ha)
            · exact mem_union_right _ (hj₃ e ha)⟩
        by_cases hki : k = i
        · subst k
          simp only [B, Z, Function.update_of_ne hij, Function.update_self]
          exact ⟨hx, by simp [X, hi₂], fun e ha =>
            mem_inter.mpr ⟨hi₃ e (mem_inter.mp ha).1, hj₃ e (mem_inter.mp ha).2⟩⟩
        simpa [B, Z, hkj, hki] using hr k hk
      · have hd := diff (fun T => if e ∈ outEdges D T then 1 else 0)
        simp only [sum_boole, Nat.cast_id] at hd
        have a := hl e
        have b := hi₃ e
        have c := hj₃ e
        unfold load at a ⊢
        have heq : (if e ∈ outEdges D X then 1 else 0 : ℕ) +
            (if e ∈ outEdges D Y then 1 else 0) =
            (if e ∈ outEdges D (R i) then 1 else 0) +
            (if e ∈ outEdges D (R j) then 1 else 0) := by
          simp only [mem_out, X, Y, mem_inter, mem_union]
          split_ifs <;> grind
        omega
    have hsz : size B = size P := by
      have := diff card
      unfold size at he ⊢
      omega
    have hb := hmax B (mem_filter.mpr ⟨hB, hsz⟩)
    have hd := diff (fun U => U.card ^ 2)
    have hl₁ : X.card < (R i).card :=
      card_lt_card ⟨inter_subset_left, fun h' => hn₁ (h'.trans inter_subset_right)⟩
    have hl₂ : X.card < (R j).card :=
      card_lt_card ⟨inter_subset_right, fun h' => hn₂ (h'.trans inter_subset_left)⟩
    have hh : (R i).card ^ 2 + (R j).card ^ 2 < X.card ^ 2 + Y.card ^ 2 := by
      zify at hcard hl₁ hl₂ ⊢
      nlinarith [mul_pos (sub_pos.mpr hl₁) (sub_pos.mpr hl₂),
        congrArg (fun n : ℤ => n^2) hcard, congrArg (fun n : ℤ => n * (X.card : ℤ)) hcard]
    unfold sq at hb
    omega

end WoodallQuarter
