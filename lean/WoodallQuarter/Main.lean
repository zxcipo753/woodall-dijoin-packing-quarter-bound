module

public import WoodallQuarter.SpecGates
public import WoodallQuarter.MainProofs
public import WoodallQuarter.SpecGate
public import WoodallQuarter.Coincident
public import WoodallQuarter.CompleteBipartite
public import WoodallQuarter.FaceWalks
public import WoodallQuarter.TightContractions
public import WoodallQuarter.Exchange
public import WoodallQuarter.BasePartition
public import WoodallQuarter.FreeStars
public import WoodallQuarter.ErikssonLP

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

open Finset
open scoped Classical

namespace WoodallQuarter

theorem woodall_quarter_bound : SpecGate.woodall_quarter_bound := by
  unfold SpecGate.woodall_quarter_bound
  intro V A vF aF vE aE tail head _ out cut _ t ht hl
  exact quarter (D := ⟨tail,head⟩) ht hl

theorem woodall_tau_ge_9_three_dijoins : SpecGate.woodall_tau_ge_9_three_dijoins := by
  unfold SpecGate.woodall_tau_ge_9_three_dijoins
  intro V A vF aF vE aE tail head _ out cut _ hl
  exact three_colors (D := ⟨tail,head⟩) (le_refl 9) hl

theorem woodall_tau_ge_2_two_dijoins : SpecGate.woodall_tau_ge_2_two_dijoins := by
  unfold SpecGate.woodall_tau_ge_2_two_dijoins
  intro V A vF aF vE aE tail head _ out cut _ hl
  exact two_colors (D := ⟨tail,head⟩) hl

theorem rooted_tree_marginal_and_coloring : SpecGate.rooted_tree_marginal_and_coloring := by
  unfold SpecGate.rooted_tree_marginal_and_coloring
  intro V A vF aF vE aE tail head _ out cut hd t ht hl crosses hc o tree row edges
  let D : Net V A := ⟨tail,head⟩
  have conn : EdgeConn D 3 := hc
  obtain ⟨⟨p,a,h⟩,hcol⟩ := rooted_result (D := D) ht hl hd conn o
  refine ⟨⟨p,a true,a false,h.1,
    fun e => ⟨h.2.1 true e,h.2.1 false e,h.2.2.1 e⟩,?_,?_⟩,hcol⟩
  · intro U hu
    have hh := h.2.2.2 true U hu
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at hh
    exact hh
  · intro U hu
    have hh := h.2.2.2 false U hu
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at hh
    exact hh

theorem edmonds_branching_theorem : SpecGate.edmonds_branching_theorem := by
  unfold SpecGate.edmonds_branching_theorem
  intro V A vF aF vE aE tail head _ o k
  let D : Net V A := ⟨tail,head⟩
  have he (X : Finset V) : (univ.filter fun e => head e ∈ X ∧ tail e ∉ X) =
      univ.filter (Enters D X) := by
    ext e
    simp only [mem_filter,Enters,D]
  simp_rw [he]
  exact edmonds D o k

theorem extremal_five_shores_theorem : SpecGate.extremal_five_shores_theorem := by
  unfold SpecGate.extremal_five_shores_theorem
  intro V A vF aF vE aE tail head _ out cut _ t ht _ hl _ hn
  exact extremal (D := ⟨tail,head⟩) ht hl hn

theorem minimum_separated_five_shores : SpecGate.minimum_separated_five_shores := by
  unfold SpecGate.minimum_separated_five_shores
  intro V A vF aF vE aE tail head _ out cut _ t ht _ hl _ hn
  exact strict_extremal (D := ⟨tail,head⟩) ht hl hn

theorem eight_packing_separated : SpecGate.eight_packing_separated := by
  unfold SpecGate.eight_packing_separated
  intro g hg V A a b c d pair
  refine ⟨(Coexistence.graph g).tail,(Coexistence.graph g).head,?_,?_⟩
  · rintro (⟨k,_ | ⟨i,_ | (_|_)⟩⟩ | ⟨i,_ | (_|_)⟩) <;> rfl
  obtain ⟨hl,hc,hm,hp,hu,hw⟩ := eligible_full_packing g hg
  exact ⟨hl,hc,hm,hp,hu,hw,Coexistence.strict_shores⟩

theorem eight_packing_same_tail : SpecGate.eight_packing_same_tail := by
  unfold SpecGate.eight_packing_same_tail
  intro g hg V A a b c d pair
  refine ⟨(Coincident.graph g).tail,(Coincident.graph g).head,?_,?_⟩
  · rintro (⟨k,_ | ⟨i,_ | (_|_)⟩⟩ | ⟨i,_ | (_|_)⟩) <;> rfl
  exact Coincident.family g hg

theorem fractional_prescribed_root : SpecGate.fractional_prescribed_root := by
  unfold SpecGate.fractional_prescribed_root
  intro α K ha
  obtain ⟨p,hp,h⟩ := fractional_limit α K ha
  exact ⟨p,hp,(Layers.graph p).tail,(Layers.graph p).head,h⟩

theorem fractional_all_roots : SpecGate.fractional_all_roots := by
  unfold SpecGate.fractional_all_roots
  intro τ ht ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((τ : ℝ)/ε)
  have hn' : 0 < n := by
    have h : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast h
  obtain ⟨q,r,hr,hq,eq⟩ : ∃ q r : ℕ, 0 < r ∧ (q = r ∨ q = r+1) ∧ τ = q+r+2 :=
    ⟨(τ-1)/2,(τ-2)/2,by omega,by omega,by omega⟩
  subst τ
  have : NeZero q := ⟨by omega⟩
  have hN : ((q : ℝ)+r+2) < (n : ℝ)*ε := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (div_lt_iff₀ he).mp hn
  let D := RingGraph.graph n q r n
  obtain ⟨hc,hc'⟩ := RingGraph.connected n q r n hr hq
  have hm := RingGraph.minimum n q r n
  obtain ⟨U,hu,hs⟩ := hm.2
  refine ⟨n,q,r,hn',hr,hq,rfl,by omega,D.tail,D.head,?_,⟨RingGraph.level,RingGraph.acyclic⟩,
    hc,fun h => hc' (by omega),hm,RingGraph.full n q r n,
    fun _ hk => (packing_le_cut (D := D) hk U hu).trans_eq hs,
    RingGraph.simultaneous hn' hr hq ε hN⟩
  rintro ((⟨i,(x|j),k⟩|⟨i,u,j⟩)|⟨i,b⟩) <;> rfl

theorem complete_bipartite_limit : SpecGate.complete_bipartite_limit := fun _ _ => Bipartite.integer_limit

theorem complete_bipartite_sharp : SpecGate.complete_bipartite_sharp := by
  unfold SpecGate.complete_bipartite_sharp
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨U,hu,he⟩ := (Bipartite.minimum (d := d)).2
  refine ⟨Bipartite.minimum,⟨Bipartite.matching,Bipartite.hits⟩,
    fun _ hk => (packing_le_cut (D := Bipartite.graph d) hk _ hu).trans_eq he,
    Bipartite.perfect,Bipartite.hits,?_,Bipartite.sharp⟩
  intro o k c h
  have hh := Bipartite.upper (d := d) (o := o) (k := k) (col := c) h
  exact ⟨hh,Bipartite.integer_limit hd hh⟩

theorem plane_duality_three_orders : SpecGate.plane_duality_three_orders := by
  unfold SpecGate.plane_duality_three_orders
  intro V A vF aF vE aE tail head F fF fE left right o r hv hf he hc
  have h : Plane.PlanePair (⟨tail,head⟩ : Net V A) (⟨left,right⟩ : Net F A) := ⟨hv,hf,he,hc⟩
  refine ⟨fun x => ⟨Plane.tension h o r x,?_⟩,Plane.girth h o r,Plane.feedback h o r,Plane.three_orders h o r⟩
  rintro ⟨p,hp⟩
  rw [funext hp]
  exact Plane.telescope h p

theorem planar_map_duality : SpecGate.planar_map_duality := by
  unfold SpecGate.planar_map_duality
  intro V A vF aF vE aE tail head F fF fE left right o r rot v f flip h hv hf ht hl he
  have pair := Plane.from_rotation (D := (⟨tail,head⟩ : Net V A)) (E := (⟨left,right⟩ : Net F A))
    (rot := rot) h hv hf ht hl he
  exact ⟨Plane.minimal_iff pair o r,Plane.three_orders pair o r⟩

theorem height_two_reduction : SpecGate.height_two_reduction := by
  unfold SpecGate.height_two_reduction
  intro V A vF aF vE aE tail head h
  let D : Net V A := ⟨tail,head⟩
  exact ⟨Normalize.height_sinks,Normalize.height_wide (D := D) h,Normalize.height_project (D := D)⟩

theorem source_regularization : SpecGate.source_regularization := by
  unfold SpecGate.source_regularization
  intro S T A sF tF aF sE tE aE f g hs ht t h hw
  obtain ⟨p,hp⟩ := Normalize.cycles f hs
  have hd := Normalize.degrees g p ht
  exact ⟨p,hp,hd.1,hd.2,Normalize.regular_wide (g := g) hp hw,
    Normalize.regular_project (g := g) hp⟩

theorem tight_dicut_gluing : SpecGate.tight_dicut_gluing := by
  unfold SpecGate.tight_dicut_gluing
  intro V A vF aF vE aE tail head hw X hi ht x hx y hy π P connected
  let D : Net V A := ⟨tail,head⟩
  have h : (outEdges D X).card = 3 := ht
  have hd := dicut_of_out (D := D) (U := X) hi (card_pos.mp (by omega))
  have he : (outEdges D.rev Xᶜ).card = 3 := by rw [out_compl]; exact h
  have hr := Normalize.internal_side (Normalize.reversed (D := D) hw) (dicut_rev (D := D.rev) hd) he
  refine ⟨Normalize.internal_side (D := D) hw hd h,?_,fun hn => ?_,fun hn => ?_,
    Normalize.glue (D := D) hw hd h hx hy⟩
  · intro W hn hs
    obtain ⟨e,hh,h₁,h₂⟩ := hr W hn hs
    exact ⟨e,h₁,hh,fun he' => h₂ he'.symm⟩
  · have hπ : π X x = Normalize.collapse X x := funext fun a => by
      simp [π, Normalize.collapse]
    rw [hπ]
    simpa only [Fintype.card_coe] using Normalize.smaller x hn
  · have hπ : π Xᶜ y = Normalize.collapse Xᶜ y := funext fun a => by
      simp [π, Normalize.collapse]
    rw [hπ]
    simpa only [Fintype.card_coe] using Normalize.smaller y hn

theorem abstract_repeat_partition : SpecGate.abstract_repeat_partition := by
  unfold SpecGate.abstract_repeat_partition
  intro S T A sF tF aF sE tE aE f g ds dt d I test out cut hs ht hc hl
  exact Incidence.abstract_partition f g hs ht
    (Incidence.normalized_bound (f := f) (g := g) hs ht hc hl)

theorem one_color_hall : SpecGate.one_color_hall := by
  unfold SpecGate.one_color_hall
  intro S T A sF tF aF sE tE aE f g dt d I test factor out cut
  exact Incidence.individual f g

theorem free_repeat_stars : SpecGate.free_repeat_stars := by
  unfold SpecGate.free_repeat_stars
  intro S T A sF tF aF sE tE aE f g ds dt
  exact Incidence.free_stars f g

theorem simultaneous_multigraph : SpecGate.simultaneous_multigraph := by
  unfold SpecGate.simultaneous_multigraph
  intro S T A sF tF aF sE tE aE f g ds dt d factor I test out cut inner delta P ht hs hp stars
  exact ⟨Incidence.realization_iff f g P ht hs hp,
    fun c hc h => Incidence.realized_packing (f := f) (g := g) (P := P) (c := c) hc h⟩

theorem minimal_normalized_failure : SpecGate.minimal_normalized_failure := by
  unfold SpecGate.minimal_normalized_failure
  intro V A vF aF vE aE tail head hw hs hn hm X hx hi ht
  let D : Net V A := ⟨tail,head⟩
  have h : (outEdges D X).card = 3 := ht
  exact Normalize.smallest (D := D) hw hs hn (fun W _ _ N => hm W N.tail N.head) X
    ⟨hx,hi,card_pos.mp (by omega)⟩ h

theorem repeat_test_equivalence : SpecGate.repeat_test_equivalence := by
  unfold SpecGate.repeat_test_equivalence
  intro S T A sF tF aF sE tE aE f g ds dt d I test factor out cut
  exact Incidence.packing_repeat_iff f g

theorem path_exchange : SpecGate.path_exchange := by
  unfold SpecGate.path_exchange
  intro S T tF tE sE p i j n
  exact Incidence.exchange p i j (n := n)

theorem eriksson_fractional_separator : SpecGate.eriksson_fractional_separator := by
  unfold SpecGate.eriksson_fractional_separator
  intro S T A table f g d fee left right shares
  have hd : d = Eriksson.quota := by
    funext s i
    simp only [d,Eriksson.quota,Incidence.demand,Eriksson.group,mem_filter,mem_univ,true_and,
      Fin.ext_iff,Eriksson.requested]
  have he : shares = Eriksson.Shares := by
    unfold shares
    exact congrArg (fun d' : S → Fin 3 → ℕ => fun x : A → Fin 3 → ℝ =>
      (∀ a i, 0 ≤ x a i) ∧ (∀ a, ∑ i, x a i = 1) ∧
      (∀ s i, ∑ a ∈ univ.filter (fun a => f a = s), x a i = (d' s i : ℝ)) ∧
      ∀ t i, ∑ a ∈ univ.filter (fun a => g a = t), x a i = 1) hd
  rw [he,hd]
  exact ⟨Eriksson.prices,Eriksson.source_total,Eriksson.sink_total,Eriksson.five_arcs,
    Eriksson.six_le_five,Eriksson.no_shares⟩

theorem eriksson_all_source_sets : SpecGate.eriksson_all_source_sets := by
  unfold SpecGate.eriksson_all_source_sets
  intro S T A table f g digits c repeatColor P Q ds dt d factor I test out cut sets
  have eq : P = Eriksson.group Eriksson.requested := by
    funext i
    ext s
    simp [P,Eriksson.group,Eriksson.requested,Fin.ext_iff]
  rw [eq]
  exact ⟨Eriksson.cubic,Eriksson.quartic,Eriksson.number_of_shores,Eriksson.singleton_minimizers,
    Eriksson.tight_count,Eriksson.all_ideals,
    Eriksson.prescribed,Eriksson.alternative,
    Eriksson.all_cuts,Eriksson.coloring,Eriksson.no_prescribed,Eriksson.sees,
    Eriksson.only_stars,Eriksson.exact_three.1,Eriksson.exact_three.2.2⟩

end WoodallQuarter
