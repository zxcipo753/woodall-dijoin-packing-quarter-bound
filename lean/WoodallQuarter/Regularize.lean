module

public import WoodallQuarter.HeightTwo
public import WoodallQuarter.RingLimit

@[expose] public section

noncomputable section

set_option maxHeartbeats 2800000

open Finset
open scoped Classical

namespace WoodallQuarter.Normalize

open WoodallQuarter.Incidence

variable {S T A : Type}

def Cycles (f : A → S) (p : Equiv.Perm A) : Prop :=
  (∀ a, f (p a) = f a) ∧ ∀ L : A → Prop, (∀ a, L a → L (p a)) →
    ∀ a b, f a = f b → L a → L b

theorem cycles [Fintype A] [DecidableEq S] (f : A → S) (h : ∀ s, 0 < deg f univ s) :
    ∃ p, Cycles f p := by
  let C := fun s => univ.filter fun a => f a = s
  let n := fun s => (C s).card-1
  let E := fun s => (Fintype.equivFinOfCardEq (show Fintype.card ↥(C s) = n s + 1 by
    rw [Fintype.card_coe]; exact (Nat.sub_add_cancel (h s)).symm) : ↥(C s) ≃ Fin (n s+1))
  let atIndex := fun (s : S) (i : Fin (n s+1)) => ((E s).symm i).val
  have owner (s : S) (i : Fin (n s+1)) : f (atIndex s i) = s := (mem_filter.mp ((E s).symm i).property).2
  have inj (s) : Function.Injective (atIndex s) :=
    fun _ _ he => (E s).symm.injective (Subtype.ext he)
  have all (s) (a) (ha : f a = s) : ∃ i, atIndex s i = a :=
    ⟨E s ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,congrArg Subtype.val ((E s).symm_apply_apply _)⟩
  choose k hk using fun a => all (f a) a rfl
  let p := fun a => atIndex (f a) (RingGraph.nextBlock (k a))
  have step (s : S) (i : Fin (n s+1)) : p (atIndex s i) = atIndex s (RingGraph.nextBlock i) := by
    generalize he : atIndex s i = a
    have ha : f a = s := he ▸ owner s i
    unfold p
    have heq (t : S) (j : Fin (n t+1)) (hh : atIndex t j = a) (ht : t = s) :
        atIndex t (RingGraph.nextBlock j) = atIndex s (RingGraph.nextBlock i) := by
      subst t
      rw [inj s (hh.trans he.symm)]
    exact heq _ _ (hk a) ha
  have ip : Function.Injective p := by
    intro a b he
    have hab : f a = f b := (owner (f a) (RingGraph.nextBlock (k a))).symm.trans
      ((congrArg f he).trans (owner (f b) (RingGraph.nextBlock (k b))))
    obtain ⟨i,rfl⟩ := all (f a) b hab.symm
    have ha := hk a
    have hh : p (atIndex (f a) (k a)) = p (atIndex (f a) i) :=
      (congrArg p ha).trans he
    rw [step,step] at hh
    exact ha.symm.trans (congrArg (atIndex (f a)) (RingGraph.next_inj (inj _ hh)))
  let σ := Equiv.ofBijective p (show Function.Bijective p from ⟨ip,Finite.surjective_of_injective ip⟩)
  refine ⟨σ,fun a => owner (f a) (RingGraph.nextBlock (k a)),fun L hL a b hab ha => ?_⟩
  obtain ⟨j,hj⟩ := all (f a) b hab.symm
  rw [← hj]
  exact RingGraph.around (P := fun i => L (atIndex (f a) i))
    (fun i hi => by rw [← step]; exact hL _ hi) (k a) j (by rw [hk]; exact ha)

abbrev Copies (A : Type) := A ⊕ (A × Fin 3)

def supplier (p : Equiv.Perm A) : Copies A → A :=
  Sum.elim id (fun z => if z.2 = 2 then p z.1 else z.1)

def customer (g : A → T) : Copies A → T ⊕ A :=
  Sum.elim (fun a => .inl (g a)) (fun z => .inr z.1)

def regular (g : A → T) (p : Equiv.Perm A) := graph (supplier p) (customer g)

variable [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

omit [Fintype T] in
theorem degrees (g : A → T) (p : Equiv.Perm A) (ht : ∀ t, deg g univ t = 3) :
    (∀ a, deg (supplier p) univ a = 4) ∧ ∀ t, deg (customer g) univ t = 3 := by
  constructor
  · intro a
    have eq : univ.filter (fun e => supplier p e = a) =
        {.inl a,.inr (a,0),.inr (a,1),.inr (p.symm a,2)} := by
      ext e
      rw [mem_filter]
      rcases e with b|⟨b,i⟩
      · simp [supplier]
      fin_cases i <;> simp [supplier,Equiv.eq_symm_apply]
    rw [deg,eq]
    simp
  rintro (t|a)
  · have eq : univ.filter (fun e => customer g e = Sum.inl t) =
        (univ.filter fun e => g e = t).image Sum.inl := by
      ext e; rw [mem_filter]; rcases e with e|⟨e,i⟩ <;> simp [customer]
    rw [deg,eq,card_image_of_injective _ Sum.inl_injective]; exact ht t
  have eq : univ.filter (fun e => customer g e = Sum.inr a) =
      {.inr (a,0),.inr (a,1),.inr (a,2)} := by
    ext e
    rw [mem_filter]
    rcases e with b|⟨b,i⟩
    · simp [customer]
    fin_cases i <;> simp [customer]
  rw [deg,eq]
  simp

theorem regular_wide {f : A → S} {g : A → T} {p : Equiv.Perm A}
    (hp : Cycles f p) (h : Wide (graph f g)) : Wide (regular g p) := by
  intro U hu hi
  let L := fun a : A => (Sum.inl a : A ⊕ (T ⊕ A)) ∈ U
  let R := fun a : A => (Sum.inr (.inr a) : A ⊕ (T ⊕ A)) ∈ U
  let B := outEdges (regular g p) U
  have forced (a) (ha : R a) : L a ∧ L (p a) :=
    ⟨hi (.inr (a,0)) ha,hi (.inr (a,2)) ha⟩
  by_cases step : ∀ a, L a → L (p a)
  · have constant := hp.2 L step
    by_cases agree : ∀ a, L a → R a
    · let X := univ.filter fun x : S ⊕ T => Sum.elim
        (fun s => ∃ a, f a = s ∧ L a) (fun t => Sum.inr (Sum.inl t) ∈ U) x
      have hl (a) : Sum.inl (f a) ∈ X ↔ L a := by
        simp only [X,mem_filter,mem_univ,true_and,Sum.elim_inl]
        exact ⟨fun ⟨b,hb,he⟩ => constant b a hb he,fun ha => ⟨a,rfl,ha⟩⟩
      have hr (t) : Sum.inr t ∈ X ↔ Sum.inr (Sum.inl t) ∈ U := by simp [X]
      have ideal : Ideal (graph f g) X := fun a ha => (hl a).mpr (hi (.inl a) ((hr _).mp ha))
      have shore : Shore X := by
        constructor
        · obtain ⟨v,hv⟩ := hu.1
          rcases v with a|(t|a)
          · exact ⟨_,(hl a).mpr hv⟩
          · exact ⟨_,(hr t).mpr hv⟩
          exact ⟨_,(hl a).mpr (forced a hv).1⟩
        intro he
        apply hu.2
        apply eq_univ_of_forall
        rintro (a|(t|a))
        · exact (hl a).mp (by rw [he]; exact mem_univ _)
        · exact (hr t).mp (by rw [he]; exact mem_univ _)
        exact agree a ((hl a).mp (by rw [he]; exact mem_univ _))
      have sub : Set.MapsTo (Sum.inl : A → Copies A) (outEdges (graph f g) X) B := by
        intro a ha
        obtain ⟨ht,hh⟩ := mem_out.mp ha
        exact mem_out.mpr ⟨(hl a).mp ht,mt (hr _).mpr hh⟩
      exact (h X shore ideal).trans (card_le_card_of_injOn _ sub Sum.inl_injective.injOn)
    push Not at agree
    obtain ⟨a,ha,hr⟩ := agree
    have h₀ : Sum.inr (a,0) ∈ B := mem_out.mpr ⟨ha,hr⟩
    have h₁ : Sum.inr (a,1) ∈ B := mem_out.mpr ⟨ha,hr⟩
    have h₂ : Sum.inr (a,2) ∈ B := mem_out.mpr ⟨step a ha,hr⟩
    exact three (by simp) (by simp) (by simp) h₀ h₁ h₂
  push Not at step
  obtain ⟨a,ha,hn⟩ := step
  have hr : ¬ R a := fun hh => hn (forced a hh).2
  have back : ¬∀ b, ¬ L b → ¬ L (p b) := fun hb =>
    hp.2 (fun x => ¬ L x) hb (p a) a (hp.1 a) hn ha
  push Not at back
  obtain ⟨b,hb,hy⟩ := back
  have h₀ : Sum.inr (a,0) ∈ B := mem_out.mpr ⟨ha,hr⟩
  have h₁ : Sum.inr (a,1) ∈ B := mem_out.mpr ⟨ha,hr⟩
  have h₂ : Sum.inr (b,2) ∈ B := mem_out.mpr ⟨hy,fun h' => hb (forced b h').1⟩
  exact three (by simp) (by simp) (by simp) h₀ h₁ h₂

theorem regular_project {f : A → S} {g : A → T} {p : Equiv.Perm A}
    (hp : Cycles f p) (h : Packs (regular g p) 3) : Packs (graph f g) 3 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun a => c (.inl a),fun X hx i => ?_⟩
  let v : A ⊕ (T ⊕ A) → S ⊕ T :=
    Sum.elim (fun a => .inl (f a)) (Sum.elim Sum.inr (fun a => .inl (f a)))
  let U := univ.filter fun x => v x ∈ X
  have mem (x) : x ∈ U ↔ v x ∈ X := by simp [U]
  have priv (a) (k) : (regular g p).tail (.inr (a,k)) ∈ U ↔
      (regular g p).head (.inr (a,k)) ∈ U := by
    rw [mem,mem]
    change Sum.inl (f (if k = 2 then p a else a)) ∈ X ↔ Sum.inl (f a) ∈ X
    split
    · rw [hp.1]
    rfl
  have hi : Ideal (regular g p) U := by
    rintro (a|⟨a,k⟩) hh
    · exact (mem _).mpr (hx.2.1 a ((mem _).mp hh))
    exact (priv a k).mpr hh
  obtain ⟨a,ha⟩ := hx.2.2
  have hn : Sum.inl a ∈ outEdges (regular g p) U := mem_out.mpr
    ⟨(mem _).mpr (mem_out.mp ha).1,mt (mem _).mp (mem_out.mp ha).2⟩
  obtain ⟨b,hb,he⟩ := hc U (dicut_of_out hi ⟨_,hn⟩) i
  obtain ⟨ht,hh⟩ := mem_out.mp hb
  rcases b with b|⟨b,k⟩
  · exact ⟨b,mem_out.mpr ⟨(mem _).mp ht,mt (mem (.inr (.inl (g b)))).mpr hh⟩,he⟩
  exact (hh ((priv b k).mp ht)).elim

theorem normalize (D : Net S A) (ha : Nonempty A) (h : Wide D) :
    ∃ p : Equiv.Perm (A × Fin 3), Cycles (feeder D) p ∧
      (∀ a, deg (supplier p) univ a = 4) ∧
      (∀ t, deg (customer (Prod.fst : A × Fin 3 → A)) univ t = 3) ∧
      Wide (regular (Prod.fst : A × Fin 3 → A) p) ∧
      (Packs (regular (Prod.fst : A × Fin 3 → A) p) 3 → Packs D 3) := by
  have hh : Wide (graph (feeder D) Prod.fst) := height_wide h
  obtain ⟨p,hp⟩ := cycles (feeder D) (fun s => lt_of_lt_of_le (by decide : 0 < 3)
    (source_low hh ha.some s))
  have hd := degrees Prod.fst p height_sinks
  exact ⟨p,hp,hd.1,hd.2,regular_wide hp hh,fun hk => height_project (regular_project hp hk)⟩

end WoodallQuarter.Normalize
