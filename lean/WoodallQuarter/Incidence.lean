module

public import WoodallQuarter.MainProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 2200000

open Finset
open scoped Classical

namespace WoodallQuarter.Incidence

variable {A S T : Type}

def arcs [DecidableEq S] (f : A → S) (B : Finset A) (X : Finset S) := B.filter fun e => f e ∈ X
def deg [DecidableEq S] (f : A → S) (B : Finset A) (s : S) := (B.filter fun e => f e = s).card

theorem tally [DecidableEq S] (f : A → S) (B : Finset A) (X : Finset S) :
    (arcs f B X).card = ∑ s ∈ X, deg f B s :=
  (sum_card_fiberwise_eq_card_filter B X f).symm

theorem total [Fintype S] [DecidableEq S] (f : A → S) (B : Finset A) :
    ∑ s, deg f B s = B.card := by rw [← tally]; simp [arcs]

theorem diff [DecidableEq S] {B F : Finset A} [DecidableEq A] (h : F ⊆ B) (f : A → S) (s : S) :
    deg f (B \ F) s + deg f F s = deg f B s := by
  unfold deg
  have eq : (B \ F).filter (fun e => f e = s) =
      B.filter (fun e => f e = s) \ F.filter (fun e => f e = s) := by
    ext; simp only [mem_filter,mem_sdiff]; tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

theorem one_image [Fintype T] [DecidableEq T] [DecidableEq A] {g : A → T} {f : T → A}
    (h : ∀ t, g (f t) = t) (t : T) : deg g (univ.image f) t = 1 := by
  have he : (univ.image f).filter (fun e => g e = t) = {f t} := by
    ext e
    simp only [mem_filter,mem_image,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨⟨u,rfl⟩,hu⟩
      rw [h] at hu
      rw [hu]
    rintro rfl
    exact ⟨⟨t,rfl⟩,h _⟩
  rw [deg,he,card_singleton]

def inside [Fintype T] [DecidableEq S] [DecidableEq T] (f : A → S) (g : A → T) (B : Finset A) (X : Finset S) :=
  @Finset.filter T (fun t => ∀ e ∈ B, g e = t → f e ∈ X)
    (fun _ => Finset.decidableDforallFinset) univ

@[simp] theorem mem_inside [Fintype T] [DecidableEq S] [DecidableEq T]
    {f : A → S} {g : A → T} {B : Finset A} {X : Finset S} {t : T} :
    t ∈ inside f g B X ↔ ∀ e ∈ B, g e = t → f e ∈ X := by simp [inside]

def Factor [DecidableEq S] [DecidableEq T] (f : A → S) (g : A → T) (B : Finset A)
    (d : S → ℕ) (F : Finset A) : Prop :=
  F ⊆ B ∧ (∀ t, deg g F t = 1) ∧ ∀ s, deg f F s = d s

theorem slot_count [Fintype S] [DecidableEq S] (d : S → ℕ) (X : Finset S) :
    (univ.filter fun u : Σ s, Fin (d s) => u.1 ∈ X).card = ∑ s ∈ X, d s := by
  rw [card_eq_sum_ones]
  rw [sum_filter,Fintype.sum_sigma]
  have h (s : S) : (∑ _ : Fin (d s), if s ∈ X then 1 else 0 : ℕ) =
      if s ∈ X then d s else 0 := by by_cases hs : s ∈ X <;> simp [hs]
  simp_rw [h]
  rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _)]

theorem hall [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (f : A → S) (g : A → T) (B : Finset A) (d : S → ℕ) (hd : ∑ s, d s = Fintype.card T) :
    (∃ F, Factor f g B d F) ↔ ∀ X, (inside f g B X).card ≤ ∑ s ∈ X, d s := by
  classical
  constructor
  · rintro ⟨F,hF,hg,hf⟩ X
    have incl : arcs g F (inside f g B X) ⊆ arcs f F X := by
      intro e he
      obtain ⟨h,h'⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h,mem_inside.mp h' e (hF h) rfl⟩
    have := card_le_card incl
    simpa [tally,hg,hf] using this
  intro h
  let Slot := Σ s, Fin (d s)
  let nb := fun t => univ.filter fun u : Slot => ∃ e ∈ B, g e = t ∧ f e = u.1
  have bound (Y : Finset T) : Y.card ≤ (Y.biUnion nb).card := by
    let X := (arcs g B Y).image f
    have hy : Y ⊆ inside f g B X := by
      intro t ht
      exact mem_inside.mpr fun e he he' =>
        mem_image_of_mem f (mem_filter.mpr ⟨he,he'.symm ▸ ht⟩)
    have inc : (univ.filter fun u : Slot => u.1 ∈ X) ⊆ Y.biUnion nb := by
      intro u hu
      obtain ⟨e,he,hf⟩ := mem_image.mp (mem_filter.mp hu).2
      exact mem_biUnion.mpr ⟨g e,(mem_filter.mp he).2,mem_filter.mpr
        ⟨mem_univ _,e,(mem_filter.mp he).1,rfl,hf⟩⟩
    exact (card_le_card hy).trans ((h X).trans ((slot_count d X).symm.le.trans (card_le_card inc)))
  obtain ⟨pick,inj,hp⟩ := (all_card_le_biUnion_card_iff_existsInjective' nb).mp bound
  have bij : Function.Bijective pick := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [Slot,Fintype.card_sigma,hd]⟩
  choose a ha hg hf using fun t => (mem_filter.mp (hp t)).2
  have ia : Function.Injective a := (show Function.LeftInverse g a from hg).injective
  refine ⟨univ.image a,image_subset_iff.mpr fun t _ => ha t,one_image hg,fun s => ?_⟩
  have eq : (univ.image a).filter (fun e => f e = s) =
      (univ.filter fun t => (pick t).1 = s).image a := by
    ext e
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨t,rfl⟩,he⟩
      exact ⟨t,(hf t).symm.trans he,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,rfl⟩,(hf t).trans ht⟩
  have eq' : (univ.filter fun t => (pick t).1 = s).image pick =
      univ.filter fun u : Slot => u.1 ∈ ({s} : Finset S) := by
    ext u
    obtain ⟨t,rfl⟩ := bij.2 u
    simp [inj.eq_iff]
  rw [deg,eq,card_image_of_injective _ ia,← card_image_of_injective _ inj,eq',slot_count,sum_singleton]

variable [Fintype A] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def graph (f : A → S) (g : A → T) : Net (S ⊕ T) A :=
  ⟨fun e => .inl (f e),fun e => .inr (g e)⟩

def sources (U : Finset (S ⊕ T)) := univ.filter fun s => Sum.inl s ∈ U
def sinks (U : Finset (S ⊕ T)) := univ.filter fun t => Sum.inr t ∈ U

omit [Fintype A] in
theorem selections (U : Finset (S ⊕ T)) :
    (∀ s, s ∈ sources U ↔ Sum.inl s ∈ U) ∧ (∀ t, t ∈ sinks U ↔ Sum.inr t ∈ U) := by
  simp [sources,sinks]

theorem induced {f : A → S} {g : A → T} {U : Finset (S ⊕ T)} (hi : Ideal (graph f g) U) :
    sinks U ⊆ inside f g univ (sources U) := by
  intro t ht
  apply mem_inside.mpr
  rintro e _ rfl
  exact (selections U).1 _ |>.mpr (hi e (((selections U).2 _).mp ht))

theorem cut_count [DecidableEq A] {f : A → S} {g : A → T} {U : Finset (S ⊕ T)}
    (hi : Ideal (graph f g) U) (B : Finset A) :
    (B ∩ outEdges (graph f g) U).card + (∑ t ∈ sinks U, deg g B t) =
      ∑ s ∈ sources U, deg f B s := by
  rw [← tally,← tally]
  have inc : arcs g B (sinks U) ⊆ arcs f B (sources U) := by
    intro e he
    obtain ⟨hb,hm⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hb,((selections U).1 _).mpr (hi e (((selections U).2 _).mp hm))⟩
  have eq : B ∩ outEdges (graph f g) U = arcs f B (sources U) \ arcs g B (sinks U) := by
    ext e
    simp only [mem_inter,mem_out,graph,mem_sdiff,arcs,mem_filter,(selections U).1,(selections U).2]
    tauto
  rw [eq,card_sdiff_add_card_eq_card inc]

theorem extremes {f : A → S} {g : A → T} {U : Finset (S ⊕ T)} (hu : IsDicut (graph f g) U) :
    (sources U).Nonempty ∧ sinks U ≠ univ := by
  obtain ⟨e,he⟩ := hu.2.2
  exact ⟨⟨_,((selections U).1 _).mpr (mem_out.mp he).1⟩,fun heq =>
    (mem_out.mp he).2 (((selections U).2 _).mp (by rw [heq]; exact mem_univ (g e)))⟩

def liftSet (f : A → S) (g : A → T) (X : Finset S) :=
  univ.filter fun v : S ⊕ T => Sum.elim (· ∈ X) (· ∈ inside f g univ X) v

theorem lifted (f : A → S) (g : A → T) (X : Finset S) :
    Ideal (graph f g) (liftSet f g X) ∧ sources (liftSet f g X) = X ∧
      sinks (liftSet f g X) = inside f g univ X := by
  refine ⟨fun e h => ?_,?_,?_⟩
  · have ht : g e ∈ inside f g univ X := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,mem_inside.mp ht e (mem_univ _) rfl⟩
  · ext; simp [sources,liftSet]
  ext; simp [sinks,liftSet]

def Repeats (f : A → S) (g : A → T) (P : Finset S) : Prop :=
  ∀ X, Shore X → (inside f g univ X).card < X.card + (X ∩ P).card

def demand (P : Finset S) (s : S) : ℕ := 1 + if s ∈ P then 1 else 0

omit [Fintype A] [Fintype S] [Fintype T] [DecidableEq T] in
theorem demand_sum (P X : Finset S) :
    ∑ s ∈ X, demand P s = X.card + (X ∩ P).card := by
  simp [demand,sum_add_distrib]

theorem factor_hits [DecidableEq A] {f : A → S} {g : A → T} {P : Finset S} {F : Finset A}
    (hf : Factor f g univ (demand P) F) (hp : Repeats f g P) : Dijoin (graph f g) F := by
  intro U hu
  obtain ⟨hx,hy⟩ := extremes hu
  have eq := cut_count hu.2.1 F
  simp only [hf.2.1,hf.2.2,demand_sum,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  have npos : 0 < (F ∩ outEdges (graph f g) U).card := by
    by_cases full : sources U = univ
    · have all := total f F
      simp only [hf.2.2,demand_sum] at all
      have sink := total g F
      simp only [hf.2.1,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ] at sink
      have lt := card_lt_card (ssubset_univ_iff.mpr hy)
      rw [card_univ] at lt
      rw [full] at eq
      omega
    have le := card_le_card (induced hu.2.1)
    have lt := hp _ ⟨hx,full⟩
    omega
  obtain ⟨e,he⟩ := card_pos.mp npos
  exact ⟨e,mem_inter.mp he⟩

theorem individual [DecidableEq A] (f : A → S) (g : A → T) (P : Finset S)
    (hs : ∀ t, 0 < deg g univ t) (ht : Fintype.card S + P.card = Fintype.card T)
    (hp : Repeats f g P) :
    ∃ F, Factor f g univ (demand P) F ∧ Dijoin (graph f g) F := by
  have hd : ∑ s, demand P s = Fintype.card T := by rw [demand_sum,card_univ,univ_inter]; exact ht
  suffices h : ∃ F, Factor f g univ (demand P) F by
    obtain ⟨F,hF⟩ := h
    exact ⟨F,hF,factor_hits hF hp⟩
  apply (hall f g univ _ hd).mpr
  intro X
  by_cases h : X = univ
  · rw [h,hd]; exact card_le_univ _
  rw [demand_sum]
  rcases X.eq_empty_or_nonempty with rfl|hx
  · have eq : inside f g univ (∅ : Finset S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht'
      obtain ⟨e,he⟩ := card_pos.mp (hs t)
      exact notMem_empty _ (mem_inside.mp ht' e (mem_univ _) (mem_filter.mp he).2)
    simp [eq]
  exact (hp X ⟨hx,h⟩).le

end WoodallQuarter.Incidence
