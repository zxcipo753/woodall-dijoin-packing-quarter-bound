module

public import WoodallQuarter.ErikssonData

@[expose] public section

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Finset
open scoped Classical

namespace WoodallQuarter.Eriksson

open WoodallQuarter.Incidence

def number (b : Bool) : ℕ := if b then 1 else 0
def loss (a b c : Bool) : ℕ :=
  number a + number b + number c - 3 * number (a && b && c)
def pairLoss (a b : Bool) : ℕ := if a == b then 0 else 1
def blockLoss (a b c d e f' : Bool) :=
  pairLoss c f' + pairLoss a c + pairLoss a d + pairLoss a d +
  pairLoss b d + loss b e f' + loss b e f' + loss c e f'

def floorLoss (k : ℕ) := if k = 0 ∨ k = 6 then 0 else if k = 5 then 3 else 2

-- Exactly 64 patterns. In the first five triples the external supplier
-- can only increase the loss above the two-local-supplier contribution.
theorem local_test : ∀ a b c d e f' : Bool,
    floorLoss (number a + number b + number c + number d + number e + number f') ≤
      blockLoss a b c d e f' := by decide +kernel

theorem external_test : ∀ a b c : Bool, pairLoss a b ≤ loss a b c := by decide

def mark (X : Finset S) (s : S) := decide (s ∈ X)
def termAt (X : Finset S) (t : T) :=
  loss (mark X (suppliers t 0)) (mark X (suppliers t 1)) (mark X (suppliers t 2))

def sizeAt (X : Finset S) (i : Fin 3) := (X ∩ group requested i).card
def pos6 (i : Fin 3) (j : Fin 6) : S := ⟨6*i.val+j.val,by omega⟩
def pos8 (i : Fin 3) (j : Fin 8) : T := ⟨8*i.val+j.val,by omega⟩

theorem size_formula (X : Finset S) (i : Fin 3) :
    sizeAt X i = ∑ j : Fin 6, number (mark X (pos6 i j)) := by
  have eq : X ∩ group requested i =
      (univ.filter fun j => pos6 i j ∈ X).image (pos6 i) := by
    ext s
    simp only [mem_inter,group,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨hs,he⟩
      have h : s.val/6 = i.val := congrArg Fin.val he
      let j : Fin 6 := ⟨s.val%6,by omega⟩
      have e : pos6 i j = s := by
        apply Fin.ext; simp only [pos6,j]; omega
      exact ⟨j,by rw [e]; exact hs,e⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨hj,by apply Fin.ext; simp only [requested,pos6]; omega⟩
  have inj : Function.Injective (pos6 i) := by
    intro u v h
    have he := congrArg Fin.val h
    simp only [pos6] at he
    exact Fin.ext (Nat.add_left_cancel he)
  unfold sizeAt
  rw [eq,card_image_of_injective _ inj]
  simp [number,mark]

theorem small_block (X : Finset S) (i : Fin 3) :
    floorLoss (sizeAt X i) ≤ ∑ j : Fin 8, termAt X (pos8 i j) := by
  let h := fun j => mark X (pos6 i j)
  have eq : sizeAt X i = number (h 0) + number (h 1) + number (h 2) +
      number (h 3) + number (h 4) + number (h 5) := by
    rw [size_formula]
    change (∑ j : Fin 6, number (h j)) = _
    simp [Fin.sum_univ_succ,add_assoc]
  rw [eq]
  apply (local_test (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)).trans
  let Z := fun j => termAt X (pos8 i j)
  have expand : (∑ j : Fin 8, Z j) =
      Z 0 + Z 1 + Z 2 + Z 3 + Z 4 + Z 5 + Z 6 + Z 7 := by
    simp [Fin.sum_univ_succ,add_assoc]
  change _ ≤ ∑ j : Fin 8, Z j
  rw [expand]
  have b (j : Fin 8) : pairLoss (mark X (suppliers (pos8 i j) 0))
      (mark X (suppliers (pos8 i j) 1)) ≤ Z j := external_test _ _ _
  have h' := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (b 0) (b 1)) (b 2))
      (b 3)) (b 4)) (le_refl (Z 5))) (le_refl (Z 6))) (le_refl (Z 7))
  fin_cases i <;> exact h'

theorem term_formula (X : Finset S) (t : T) :
    termAt X t + 3 * (if t ∈ inside f g univ X then 1 else 0) =
      ∑ i : Fin 3, number (mark X (suppliers t i)) := by
  have e : t ∈ inside f g univ X ↔
      (mark X (suppliers t 0) && mark X (suppliers t 1) && mark X (suppliers t 2)) = true := by
    simp only [mark,Bool.and_eq_true,decide_eq_true_eq,mem_inside]
    constructor
    · intro h
      exact ⟨⟨h (t,0) (mem_univ _) rfl,h (t,1) (mem_univ _) rfl⟩,
        h (t,2) (mem_univ _) rfl⟩
    rintro ⟨⟨h₀,h₁⟩,h₂⟩ ⟨u,i⟩ _ he
    change u = t at he
    subst u
    fin_cases i
    · exact h₀
    · exact h₁
    exact h₂
  simp only [e]
  rw [Fin.sum_univ_three]
  unfold termAt
  exact (show ∀ a b c : Bool, loss a b c + 3 * (if a && b && c then 1 else 0) =
    number a + number b + number c by decide) _ _ _

theorem count_formula (X : Finset S) :
    (∑ t, termAt X t) + 3 * (inside f g univ X).card = 4 * X.card := by
  have eq := sum_congr (s₁ := univ) rfl (fun t _ => term_formula X t)
  rw [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_of_subset (subset_univ _)] at eq
  rw [eq]
  change (∑ t : T, ∑ i : Fin 3, number (mark X (f (t,i)))) = _
  rw [← Fintype.sum_prod_type (fun a : A => number (mark X (f a)))]
  have e : (∑ a : A, number (mark X (f a))) = (arcs f univ X).card := by
    simp [arcs,number,mark]
  rw [e,tally]
  simp [quartic,mul_comm]

theorem blocks (X : Finset S) :
    floorLoss (sizeAt X 0) + floorLoss (sizeAt X 1) + floorLoss (sizeAt X 2) ≤
      ∑ t, termAt X t := by
  let p := fun u : Fin 3 × Fin 8 => pos8 u.1 u.2
  have bij : Function.Bijective p := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [T]⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have h := congrArg Fin.val he
    simp only [p,pos8] at h
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  have eq := Equiv.sum_comp (Equiv.ofBijective p bij) (termAt X)
  rw [← eq,Fintype.sum_prod_type,Fin.sum_univ_three]
  exact Nat.add_le_add (Nat.add_le_add (small_block X 0) (small_block X 1)) (small_block X 2)

theorem arithmetic (x a b c m : ℕ)
    (hn : 0 < x) (hu : x < 18) (hs : a+b+c = x)
    (ha : m < x+a) (hb : m < x+b) (hc : m < x+c)
    (hl : floorLoss a + floorLoss b + floorLoss c + 3*m ≤ 4*x)
    (h : 4*x ≤ 3*m + 4) : x = 1 := by
  have spread : (x ≤ 3*a+1 ∧ 3*a ≤ x+2) ∧ (x ≤ 3*b+1 ∧ 3*b ≤ x+2) ∧
      (x ≤ 3*c+1 ∧ 3*c ≤ x+2) := by omega
  have pos (u : ℕ) (h₁ : 0 < u) (h₂ : u < 6) : 2 ≤ floorLoss u := by
    unfold floorLoss; split_ifs <;> omega
  by_cases high : x ≥ 16
  · have eq : a = 5 ∨ a = 6 := by omega
    have eq' : b = 5 ∨ b = 6 := by omega
    have eq'' : c = 5 ∨ c = 6 := by omega
    rcases eq with rfl|rfl <;> rcases eq' with rfl|rfl <;> rcases eq'' with rfl|rfl <;>
      norm_num [floorLoss] at hl <;> omega
  by_contra he
  have p := pos a (by omega) (by omega)
  have q := pos b (by omega) (by omega)
  have r := pos c (by omega) (by omega)
  omega

theorem all_cuts (X : Finset S) (hx : Shore X) :
    3*(inside f g univ X).card + 4 ≤ 4*X.card ∧
      (3*(inside f g univ X).card + 4 = 4*X.card ↔ X.card = 1) := by
  have tally' : sizeAt X 0 + sizeAt X 1 + sizeAt X 2 = X.card := by
    have h := total requested X
    have eq (i) : deg requested X i = sizeAt X i := by
      unfold deg sizeAt
      congr 1
      ext; simp [group]
    rw [Fin.sum_univ_three,eq,eq,eq] at h
    exact h
  have formula := count_formula X
  have bound := blocks X
  have lim := card_lt_card (ssubset_univ_iff.mpr hx.2)
  rw [card_univ,Fintype.card_fin] at lim
  have sm := arithmetic X.card (sizeAt X 0) (sizeAt X 1) (sizeAt X 2) (inside f g univ X).card
    (card_pos.mpr hx.1) lim tally' (prescribed 0 X hx) (prescribed 1 X hx)
    (prescribed 2 X hx) (by omega)
  have ha : X.card = 1 → (inside f g univ X).card = 0 := by
    intro he
    have p : (inside f g univ X).card < X.card + sizeAt X 0 := prescribed 0 X hx
    have q : (inside f g univ X).card < X.card + sizeAt X 1 := prescribed 1 X hx
    omega
  omega

theorem only_stars (U : Finset (S ⊕ T)) (hu : IsDicut net U) :
    (outEdges net U).card = 3 ↔ ∃ t : T, U = ({Sum.inr t} : Finset (S ⊕ T))ᶜ := by
  have h := cut_count (f := f) (g := g) hu.2.1 univ
  rw [univ_inter] at h
  simp only [cubic,quartic,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  change (outEdges net U).card + (sinks U).card * 3 = (sources U).card * 4 at h
  constructor
  · intro ht
    have he : sources U = univ := by
      by_contra hn
      have h₁ := (all_cuts _ ⟨(extremes (f := f) (g := g) hu).1,hn⟩).1
      have h₂ := card_le_card (induced (f := f) (g := g) hu.2.1)
      omega
    rw [he,card_univ,Fintype.card_fin] at h
    have eq : ((sinks U)ᶜ).card = 1 := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨t,ht'⟩ := card_eq_one.mp eq
    refine ⟨t,?_⟩
    ext v
    rcases v with s|s
    · have hs : Sum.inl s ∈ U := ((selections U).1 s).mp (by rw [he]; exact mem_univ _)
      simp [hs]
    have hs := Finset.ext_iff.mp ht' s
    simp only [mem_compl,mem_singleton,(selections U).2] at hs
    simp only [mem_compl,mem_singleton,Sum.inr.injEq]
    tauto
  rintro ⟨t,rfl⟩
  rw [out_compl]
  have e : outEdges net.rev {Sum.inr t} = univ.filter fun a => g a = t := by
    ext a; simp [net,graph,Net.rev]
  rw [e]; exact cubic t

-- The source universe is counted symbolically. No set of 262144 masks
-- is reduced by the kernel in these proofs.
theorem number_of_shores : (@Finset.filter (Finset S) Shore (fun _ => Classical.propDecidable _) univ).card = 262142 := by
  have he : (@Finset.filter (Finset S) Shore (fun _ => Classical.propDecidable _) univ) =
      ((univ : Finset (Finset S)).erase ∅).erase univ := by
    ext X
    simp only [Shore,mem_filter,mem_univ,true_and,mem_erase, and_true,nonempty_iff_ne_empty]
    exact and_comm
  have hu : (univ : Finset S) ∈ (univ : Finset (Finset S)).erase ∅ :=
    mem_erase.mpr ⟨univ_nonempty.ne_empty,mem_univ _⟩
  rw [he,card_erase_of_mem hu,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,
    Fintype.card_fin]
  norm_num

theorem singleton_minimizers :
    ((@Finset.filter (Finset S) Shore (fun _ => Classical.propDecidable _) univ).filter fun X =>
      3*(inside f g univ X).card + 4 = 4*X.card).card = 18 := by
  let sing := fun s : S => ({s} : Finset S)
  have eq : ((@Finset.filter (Finset S) Shore (fun _ => Classical.propDecidable _) univ).filter fun X =>
      3*(inside f g univ X).card + 4 = 4*X.card) = univ.image sing := by
    ext X
    constructor
    · intro h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨hX, hm⟩ := h
      obtain ⟨s, hs⟩ := card_eq_one.mp ((all_cuts X hX).2.mp hm)
      exact mem_image.mpr ⟨s, mem_univ _, hs.symm⟩
    intro h
    obtain ⟨s, _, rfl⟩ := mem_image.mp h
    have hs : Shore (sing s) := by
      refine ⟨singleton_nonempty _, fun he => ?_⟩
      have hcard : ({s} : Finset S).card = 18 := by
        simpa [sing, Fintype.card_fin] using congrArg Finset.card he
      rw [card_singleton] at hcard
      exact (by decide : 1 ≠ 18) hcard
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hs, (all_cuts _ hs).2.mpr (card_singleton _)⟩
  have hinj : Function.Injective sing := fun _ _ he => singleton_inj.mp he
  rw [eq,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]

theorem all_ideals (U : Finset (S ⊕ T)) (hu : Shore U) (hi : Ideal net U) :
    3 ≤ (outEdges net U).card := by
  have eq := cut_count (f := f) (g := g) hi univ
  rw [univ_inter] at eq
  simp only [cubic,quartic,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  change (outEdges net U).card + (sinks U).card * 3 = (sources U).card * 4 at eq
  have hn : (sources U).Nonempty := by
    obtain ⟨v,hv⟩ := hu.1
    rcases v with s|t
    · exact ⟨s,((selections U).1 _).mpr hv⟩
    exact ⟨_,((selections U).1 _).mpr (hi (t,0) hv)⟩
  by_cases full : sources U = univ
  · have miss : sinks U ≠ univ := by
      intro he
      apply hu.2
      apply eq_univ_of_forall
      rintro (s|t)
      · exact ((selections U).1 _).mp (by rw [full]; exact mem_univ _)
      exact ((selections U).2 _).mp (by rw [he]; exact mem_univ _)
    have lt := card_lt_card (ssubset_univ_iff.mpr miss)
    rw [card_univ,Fintype.card_fin] at lt
    rw [full,card_univ,Fintype.card_fin] at eq
    omega
  have h₁ := (all_cuts _ ⟨hn,full⟩).1
  have h₂ := card_le_card (induced (f := f) (g := g) hi)
  omega

theorem tight_count :
    (@Finset.filter (Finset (S ⊕ T)) (fun U => IsDicut net U ∧ (outEdges net U).card = 3)
      (fun _ => Classical.propDecidable _) univ).card = 24 := by
  let side := fun t : T => ({Sum.inr t} : Finset (S ⊕ T))ᶜ
  have eq : (@Finset.filter (Finset (S ⊕ T)) (fun U => IsDicut net U ∧ (outEdges net U).card = 3)
      (fun _ => Classical.propDecidable _) univ) =
      univ.image side := by
    ext U
    constructor
    · intro h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨hu, he⟩ := h
      obtain ⟨t, ht⟩ := (only_stars U hu).mp he
      exact mem_image.mpr ⟨t, mem_univ _, ht.symm⟩
    intro h
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    have hi : Ideal net.rev {Sum.inr t} := by intro a; simp [net, graph, Net.rev]
    have he : outEdges net.rev {Sum.inr t} = univ.filter fun a => g a = t := by
      ext a; simp [net, graph, Net.rev]
    have hc := (congrArg card he).trans (cubic t)
    have hd := dicut_rev (D := net) (dicut_of_out hi (card_pos.mp (by omega)))
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hd, (only_stars _ hd).mpr ⟨t, rfl⟩⟩
  have hinj : Function.Injective side := by
    intro i j he
    exact Sum.inr.inj (singleton_inj.mp (compl_injective he))
  rw [eq,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]

end WoodallQuarter.Eriksson
