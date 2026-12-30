import LorentzMirror.Homogenization.RootedPhysicalFluxNetwork
import LorentzMirror.Homogenization.PhysicalFluxGlobalTaylor

open Filter MeasureTheory Set
open scoped Classical Topology BigOperators unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

private theorem finite_fluxVertex_fibre (v : NamedCurrentVertex d) :
    {a : PhysicalDart d | namedCurrentVertex a = v}.Finite := by
  cases v with
  | inl x =>
    refine (Set.finite_range (fun p : Port d => (Sum.inl (x,p) : PhysicalDart d))).subset ?_
    intro a h
    cases a with
    | inl q =>
      have hx : q.1 = x := Sum.inl.inj h
      exact ⟨q.2,congrArg (fun y => Sum.inl (y,q.2)) hx.symm⟩
    | inr t => exact (Sum.inr_ne_inl h).elim
  | inr t =>
    refine (Set.finite_singleton (Sum.inr t : PhysicalDart d)).subset ?_
    intro a h
    cases a with
    | inl q => exact (Sum.inl_ne_inr h).elim
    | inr q =>
      change Sum.inr q = Sum.inr t at h
      exact Set.mem_singleton_iff.mpr (congrArg Sum.inr (Sum.inr.inj h))

/-- The actual local stars, indexed by the original named directed darts. -/
noncomputable def network :
    LocallyFiniteArrows (NamedCurrentVertex d) (RootedFluxArrow (B := B) L M K h rank z) := by
  let tail (e : RootedFluxArrow (B := B) L M K h rank z) := namedCurrentVertex e.val.val
  let head (e : RootedFluxArrow (B := B) L M K h rank z) := namedCurrentVertex (P.inDart e)
  have hout (v : NamedCurrentVertex d) : {e | tail e = v}.Finite :=
    (finite_fluxVertex_fibre v).preimage
      ((Subtype.val_injective.comp Subtype.val_injective).injOn)
  have hin (v : NamedCurrentVertex d) : {e | head e = v}.Finite :=
    (finite_fluxVertex_fibre v).preimage P.inDart_injective.injOn
  exact ⟨tail,head,fun v => (hout v).toFinset,fun v => (hin v).toFinset,
    fun _ _ => Set.Finite.mem_toFinset _,fun _ _ => Set.Finite.mem_toFinset _⟩

private theorem outPortExists (x : Site d) (e : P.network.outArrows (.inl x)) :
    ∃ p : Port d, e.val.val.val = .inl (x,p) := by
  have he := (P.network.mem_outArrows _ _).mp e.property
  cases h : e.val.val.val with
  | inl a =>
    change namedCurrentVertex (e.val.val.val) = .inl x at he
    rw [h] at he
    have hx : a.1 = x := Sum.inl.inj he
    exact ⟨a.2,congrArg (fun t => Sum.inl (t,a.2)) hx⟩
  | inr t =>
    change namedCurrentVertex (e.val.val.val) = .inl x at he
    rw [h] at he
    exact (Sum.inr_ne_inl he).elim

/-- Outgoing core arrows are the eligible named ports of the rooted
chart. This is an equivalence of labels even for parallel jumps. -/
noncomputable def outPortEquiv (x : Site d) :
    (P.network.outArrows (.inl x) : Type) ≃
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x : Type) := by
  classical
  let portOf (e : P.network.outArrows (.inl x)) := (P.outPortExists x e).choose
  have hportOf (e : P.network.outArrows (.inl x)) : e.val.val.val = .inl (x,portOf e) := (P.outPortExists x e).choose_spec
  let label (e : P.network.outArrows (.inl x)) :
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x : Type) := by
    refine ⟨portOf e,?_⟩
    have he := e.val.property
    rwa [hportOf e] at he
  refine Equiv.ofBijective label ⟨?_,?_⟩
  · intro e f he
    have h : portOf e = portOf f := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rw [hportOf,hportOf,h]
  · intro p
    have hp := (mem_infinitePhysicalOutgoingPorts_iff (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) L M K h z) _ x p.val).mp p.property
    let e : RootedFluxArrow (B := B) L M K h rank z :=
      ⟨⟨.inl (x,p.val),⟨hp.1,hp.2.1⟩⟩,p.property⟩
    let e' : P.network.outArrows (.inl x) := ⟨e,(P.network.mem_outArrows _ _).mpr rfl⟩
    exact ⟨e',Subtype.ext (congrArg Prod.snd (Sum.inl.inj (hportOf e'))).symm⟩


theorem outPortEquiv_name (x : Site d) (e : P.network.outArrows (.inl x)) :
    e.val.val.val = .inl (x,(P.outPortEquiv x e).val) := by
  change e.val.val.val = .inl (x,(P.outPortExists x e).choose)
  exact (P.outPortExists x e).choose_spec

noncomputable def harmonicValue (_pairing : RootedFluxPairing (B := B) L M K h rank z) (f : State d → ℂ) (ref : Port d) :
    NamedCurrentVertex d → ℂ :=
  Sum.elim (fun x => chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) (.inl (x,ref)) f)
    (fun a => if rootedOutgoingCutSource rank a z then chartWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z)
      (rootedInfiniteArrowEnd (B := B) L M K h z (.inr a)) f else f a)

noncomputable def terminalImbalance (φ : NamedCurrentVertex d → ℂ)
    (f : State d → ℂ) (ref : Port d) (a : State d) : ℂ :=
  if sampleCut z.1 (physicalBond a) = true then
    if rootedOutgoingCutSource rank a z then -(φ (.inr a) * P.harmonicValue f ref (.inr a))
    else φ (.inr a) * f a
  else 0

theorem inDart_eq_chartEnd (e : RootedFluxArrow (B := B) L M K h rank z) :
    P.inDart e = rootedInfiniteArrowEnd (B := B) L M K h z e.val.val := by
  unfold rootedInfiniteArrowEnd
  rw [P.ret e.val]
  rfl

theorem harmonicValue_at_head (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    (hcore : ∀ x, (P.network.inArrows (.inl x)).Nonempty →
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    P.harmonicValue f ref (P.network.head e) =
      chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) (P.inDart e) f := by
  change P.harmonicValue f ref (namedCurrentVertex (P.inDart e)) = _
  generalize he : P.inDart e = a
  cases a with
  | inl a =>
    have hm : e ∈ P.network.inArrows (.inl a.1) := by
      apply (P.network.mem_inArrows _ _).mpr
      change namedCurrentVertex (P.inDart e) = _
      rw [he]
      rfl
    exact chartWalkMean_congr_incoming _ a.1 ref a.2 f zero_le_one hf (hcore a.1 ⟨e,hm⟩)
  | inr a =>
    have hnot : ¬ rootedOutgoingCutSource rank a z := by
      intro hs
      have hs' : rootedInfiniteArrowName (B := B) L M K h rank z (P.inDart e) := by
        rw [he]
        exact hs
      exact (P.flip e.val).mp hs' e.property
    simp [namedCurrentVertex,harmonicValue,hnot,chartWalkMean_terminal]

/-- At an actual terminal half the unique labelled incidence determines
its signed mass in the exact weak identity. -/
theorem terminal_degree (a : State d) :
    ((P.network.inArrows (.inr a)).card - ((P.network.outArrows (.inr a)).card : ℂ)) =
      if sampleCut z.1 (physicalBond a) = true then
        if rootedOutgoingCutSource rank a z then -1 else 1
      else 0 := by
  classical
  let G := P.network
  have hout (e : RootedFluxArrow (B := B) L M K h rank z) :
      e ∈ G.outArrows (.inr a) ↔ e.val.val = .inr a := by
    rw [G.mem_outArrows]
    change namedCurrentVertex e.val.val = .inr a ↔ _
    cases he : e.val.val <;> simp [namedCurrentVertex]
  have hin (e : RootedFluxArrow (B := B) L M K h rank z) :
      e ∈ G.inArrows (.inr a) ↔ P.inDart e = .inr a := by
    rw [G.mem_inArrows]
    change namedCurrentVertex (P.inDart e) = .inr a ↔ _
    cases he : P.inDart e <;> simp [namedCurrentVertex]
  by_cases hcut : sampleCut z.1 (physicalBond a) = true
  · rw [if_pos hcut]
    let v : {t : PhysicalDart d // rootedFluxDart (B := B) L M K h z t} := ⟨.inr a,hcut⟩
    by_cases hs : rootedOutgoingCutSource rank a z
    · let e : RootedFluxArrow (B := B) L M K h rank z := ⟨v,hs⟩
      have ho : G.outArrows (.inr a) = {e} := by
        ext t
        rw [hout,Finset.mem_singleton]
        exact ⟨fun ht => Subtype.ext (Subtype.ext ht),fun ht => ht ▸ rfl⟩
      have hi : G.inArrows (.inr a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have he := (hin t).mp ht
        exact (P.flip t.val).mp (show rootedInfiniteArrowName (B := B) L M K h rank z (P.inDart t)
          from he.symm ▸ hs) t.property
      change ((G.inArrows (.inr a)).card - ((G.outArrows (.inr a)).card : ℂ)) = _
      rw [hi,ho]
      simp [hs]
    · let e := P.arrowAtHead v hs
      have hi : G.inArrows (.inr a) = {e} := by
        ext t
        have he : P.inDart e = .inr a := P.inDart_arrowAtHead v hs
        rw [hin,Finset.mem_singleton,← he]
        exact P.inDart_injective.eq_iff
      have ho : G.outArrows (.inr a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hv := t.property
        rw [(hout t).mp ht] at hv
        exact hs hv
      change ((G.inArrows (.inr a)).card - ((G.outArrows (.inr a)).card : ℂ)) = _
      rw [hi,ho]
      simp [hs]
  · rw [if_neg hcut]
    have ho : G.outArrows (.inr a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hv := t.val.property
      rw [(hout t).mp ht] at hv
      exact hcut hv
    have hi : G.inArrows (.inr a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hv := (P.pair t.val).property
      change rootedFluxDart (B := B) L M K h z (P.inDart t) at hv
      rw [(hin t).mp ht] at hv
      exact hcut hv
    change ((G.inArrows (.inr a)).card - ((G.outArrows (.inr a)).card : ℂ)) = _
    simp [hi,ho]

private theorem inPortExists (x : Site d) (e : P.network.inArrows (.inl x)) :
    ∃ p : Port d, P.inDart e.val = .inl (x,p) := by
  have he := (P.network.mem_inArrows _ _).mp e.property
  change namedCurrentVertex (P.inDart e.val) = .inl x at he
  cases h : P.inDart e.val with
  | inl a =>
    rw [h] at he
    have hx : a.1 = x := Sum.inl.inj he
    exact ⟨a.2,congrArg (fun t => Sum.inl (t,a.2)) hx⟩
  | inr t =>
    rw [h] at he
    exact (Sum.inr_ne_inl he).elim

/-- The named inward star is read by exactly the valid ports whose
outgoing gate is false. -/
noncomputable def inPortEquiv (x : Site d) :
    (P.network.inArrows (.inl x) : Type) ≃
      {p : Port d // rootedFluxDart (B := B) L M K h z (.inl (x,p)) ∧
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,p))} := by
  classical
  let portOf (e : P.network.inArrows (.inl x)) := (P.inPortExists x e).choose
  have hportOf e : P.inDart e.val = .inl (x,portOf e) := (P.inPortExists x e).choose_spec
  let label (e : P.network.inArrows (.inl x)) :
      {p : Port d // rootedFluxDart (B := B) L M K h z (.inl (x,p)) ∧
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,p))} := by
    refine ⟨portOf e,?_,?_⟩
    · have hv := (P.pair e.val.val).property
      change rootedFluxDart (B := B) L M K h z (P.inDart e.val) at hv
      rwa [hportOf e] at hv
    · intro he
      apply (P.flip e.val.val).mp _ e.val.property
      change rootedInfiniteArrowName (B := B) L M K h rank z (P.inDart e.val)
      rwa [hportOf e]
  refine Equiv.ofBijective label ⟨?_,?_⟩
  · intro a b hab
    have hc := congrArg Subtype.val hab
    apply Subtype.ext
    apply P.inDart_injective
    change portOf a = portOf b at hc
    rw [hportOf,hportOf,hc]
  · intro p
    let a : {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a} := ⟨.inl (x,p.val),p.property.1⟩
    let e := P.arrowAtHead a p.property.2
    have he : P.inDart e = .inl (x,p.val) := P.inDart_arrowAtHead a p.property.2
    let e' : P.network.inArrows (.inl x) := ⟨e,(P.network.mem_inArrows _ _).mpr
      (congrArg namedCurrentVertex he)⟩
    exact ⟨e',Subtype.ext (congrArg Prod.snd (Sum.inl.inj ((hportOf e').symm.trans he)))⟩


theorem inPortEquiv_name (x : Site d) (e : P.network.inArrows (.inl x)) :
    P.inDart e.val = .inl (x,(P.inPortEquiv x e).val) := by
  change P.inDart e.val = .inl (x,(P.inPortExists x e).choose)
  exact (P.inPortExists x e).choose_spec

theorem outArrow_count_eq_inArrow_count
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (x : Site d) : (P.network.outArrows (.inl x)).card = (P.network.inArrows (.inl x)).card := by
  classical
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let InPorts := {p : Port d // rootedFluxDart (B := B) L M K h z (.inl (x,p)) ∧
    ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl (x,p))}
  let flip (p : Port d) := sampleMatching z.1 x p
  have hv (p : Port d) (hp : p ∈ A.outgoing x) :
      rootedFluxDart (B := B) L M K h z (.inl (x,p)) := by
    have H := (mem_infinitePhysicalOutgoingPorts_iff (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) L M K h z) _ x p).mp hp
    exact ⟨H.1,H.2.1⟩
  let e : (A.outgoing x : Type) ≃ InPorts :=
    { toFun := fun p => ⟨flip p.val,(hpair (x,p.val) (hv _ p.property)).1,
        fun h => (hpair (x,p.val) (hv _ p.property)).2.mp h p.property⟩
      invFun := fun p => ⟨flip p.val,(hpair (x,p.val) p.property.1).2.mpr p.property.2⟩
      left_inv := fun p => Subtype.ext (Matching.apply_apply _ _)
      right_inv := fun p => Subtype.ext (Matching.apply_apply _ _) }
  let E := (P.outPortEquiv x).trans (e.trans (P.inPortEquiv x).symm)
  simpa only [Fintype.card_coe] using Fintype.card_congr E

theorem harmonicValue_star (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    (hcore : ∀ x, (P.network.inArrows (.inl x)).Nonempty →
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty)
    (v : NamedCurrentVertex d) :
    ∑ e ∈ P.network.outArrows v, (P.harmonicValue f ref (P.network.head e) -
      P.harmonicValue f ref v) = 0 := by
  classical
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let G := P.network
  cases v with
  | inl x =>
    let equiv := P.outPortEquiv x
    have hsum :=
      Fintype.sum_equiv equiv
        (fun e => P.harmonicValue f ref (G.head e.val) - P.harmonicValue f ref (.inl x))
        (fun p => chartWalkMean A (A.jumpEnd (x,p.val)) f - chartWalkMean A (.inl (x,ref)) f)
        (by
          intro e
          have he : e.val.val.val = .inl (x,(equiv e).val) := by
            change e.val.val.val = .inl (x,(P.outPortExists x e).choose)
            exact (P.outPortExists x e).choose_spec
          rw [P.harmonicValue_at_head f ref hf hcore e.val,P.inDart_eq_chartEnd]
          change chartWalkMean A (rootedInfiniteArrowEnd (B := B) L M K h z e.val.val.val) f -
            chartWalkMean A (.inl (x,ref)) f = _
          rw [he] <;> rfl)
    change ∑ e ∈ G.outArrows (.inl x), (P.harmonicValue f ref (G.head e) -
      P.harmonicValue f ref (.inl x)) = 0
    have hsum' : (∑ e ∈ G.outArrows (.inl x), (P.harmonicValue f ref (G.head e) -
        P.harmonicValue f ref (.inl x))) =
      ∑ p ∈ A.outgoing x, (chartWalkMean A (A.jumpEnd (x,p)) f -
        chartWalkMean A (.inl (x,ref)) f) := by
      rw [← Finset.sum_coe_sort (G.outArrows (.inl x)),← Finset.sum_coe_sort (A.outgoing x)]
      exact hsum
    rw [hsum']
    by_cases hne : (A.outgoing x).Nonempty
    · have hcard : ((A.outgoing x).card : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hne).ne'
      have hu := (eq_div_iff hcard).mp (chartWalkMean_uniform_ports A x ref f zero_le_one hf hne)
      simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      linear_combination -hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
  | inr a =>
    apply Finset.sum_eq_zero
    intro e he
    have htail := (G.mem_outArrows _ _).mp he
    change namedCurrentVertex e.val.val = .inr a at htail
    have hn : e.val.val = .inr a := by cases hp : e.val.val <;> simp_all [namedCurrentVertex]
    have hsrc : rootedOutgoingCutSource rank a z := by
      have hs := e.property
      rwa [hn] at hs
    rw [P.harmonicValue_at_head f ref hf hcore e,P.inDart_eq_chartEnd,hn]
    simp [harmonicValue,hsrc]

/-- The original tested terminal mass is exactly the weak head flux
over the finite union of the incoming and outgoing stars of the test. -/
theorem tested_terminalMass_eq_headFlux (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1) (S : Finset (NamedCurrentVertex d)) (φ : NamedCurrentVertex d → ℂ)
    (hφ : ∀ v, v ∉ S → φ v = 0)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a))) :
    (∑ e ∈ P.network.testedArrows S, (φ (P.network.head e) - φ (P.network.tail e)) *
        P.harmonicValue f ref (P.network.head e)) =
      ∑ v ∈ S, v.elim (fun _ => 0) (P.terminalImbalance φ f ref) := by
  have hcore x (hx : (P.network.inArrows (.inl x)).Nonempty) :
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty := by
    obtain ⟨e,he⟩ := hx
    have hc := P.outArrow_count_eq_inArrow_count hpair x
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (hc.symm ▸ Finset.card_pos.mpr ⟨e,he⟩)
    exact ⟨(P.outPortEquiv x ⟨g,hg⟩).val,(P.outPortEquiv x ⟨g,hg⟩).property⟩
  rw [P.network.testedArrows_harmonic_headFlux S (P.harmonicValue f ref) φ hφ
    (P.harmonicValue_star f ref hf hcore)]
  apply Finset.sum_congr rfl
  intro v _
  cases v with
  | inl x => simp [P.outArrow_count_eq_inArrow_count hpair x]
  | inr a =>
    rw [P.terminal_degree]
    by_cases hcut : sampleCut z.1 (physicalBond a) = true <;>
      by_cases hs : rootedOutgoingCutSource rank a z <;> simp [terminalImbalance,hcut,hs,harmonicValue]


/-- The real position used by the original coordinate forcing.
A terminal is evaluated at its bond midpoint. -/
noncomputable def vertexPosition : NamedCurrentVertex d → Space d
  | .inl x => realSite x
  | .inr a => bondMidpoint a

theorem vertexPosition_namedCurrentVertex (a : PhysicalDart d) :
    vertexPosition (namedCurrentVertex a) = rootedDartPosition a := by
  cases a <;> rfl

/-- Actual signed coordinate displacement of an oriented physical jump. -/
noncomputable def displacement (i : Fin d) (e : RootedFluxArrow (B := B) L M K h rank z) : ℝ :=
  vertexPosition (P.network.head e) i - vertexPosition (P.network.tail e) i

/-- The field used by the physical energy, with both terminal halves grounded. -/
noncomputable def groundedValue (f : State d → ℂ) (ref : Port d) : NamedCurrentVertex d → ℂ
  | .inl x => P.harmonicValue f ref (.inl x)
  | .inr _ => 0

theorem norm_harmonicValue_le (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (v : NamedCurrentVertex d) : ‖P.harmonicValue f ref v‖ ≤ 1 := by
  cases v with
  | inl x => exact norm_chartWalkMean_le _ _ f zero_le_one hf
  | inr a =>
    unfold harmonicValue
    dsimp only [Sum.elim_inr]
    split
    · exact norm_chartWalkMean_le _ _ f zero_le_one hf
    · exact hf a

/-- The grounding defect at an actual head is identically zero on
core heads and at most one on genuine cut endpoints. -/
theorem head_grounding_le (f : State d → ℂ) (ref : Port d) (hf : ∀ a, ‖f a‖ ≤ 1)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    ‖P.harmonicValue f ref (P.network.head e) - P.groundedValue f ref (P.network.head e)‖ ≤
      (P.network.head e).elim (fun _ => 0)
        (fun a => if sampleCut z.1 (physicalBond a) = true then 1 else 0) := by
  change ‖P.harmonicValue f ref (namedCurrentVertex (P.inDart e)) -
    P.groundedValue f ref (namedCurrentVertex (P.inDart e))‖ ≤
    (namedCurrentVertex (P.inDart e)).elim (fun _ => 0)
      (fun a => if sampleCut z.1 (physicalBond a) = true then 1 else 0)
  cases he : P.inDart e with
  | inl a => simp [namedCurrentVertex,groundedValue,he]
  | inr a =>
    have hcut := (P.pair e.val).property
    change rootedFluxDart (B := B) L M K h z (P.inDart e) at hcut
    rw [he] at hcut
    change sampleCut z.1 (physicalBond a) = true at hcut
    simpa only [namedCurrentVertex,groundedValue,sub_zero,Sum.elim_inr,if_pos hcut] using
      P.norm_harmonicValue_le f ref hf (.inr a)

/-- Exact equation (32) expansion before estimating its two
remainders. The displacement and terminal terms use the same named
infinite graph. Only the coordinate-current divergence is needed at
the tested core vertices. -/
theorem tested_terminalMass_current_expansion (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1) (S : Finset (NamedCurrentVertex d)) (φ : NamedCurrentVertex d → ℂ)
    (ψ : Fin d → NamedCurrentVertex d → ℂ) (ε : ℝ)
    (J : Fin d → RootedFluxArrow (B := B) L M K h rank z → ℝ)
    (hφ : ∀ v, v ∉ S → φ v = 0) (hψ : ∀ i v, v ∉ S → ψ i v = 0)
    (hpair : ∀ a : State d, let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
        (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))
    (hdiv : ∀ i x, P.network.currentDivergence (J i) (.inl x) =
      P.network.displacementIncidence (P.displacement i) (.inl x)) :
    let G := P.network
    let u := P.harmonicValue f ref
    let u₀ := P.groundedValue f ref
    let A := G.testedArrows S
    let R e := 2 * (φ (G.head e) - φ (G.tail e)) * u (G.head e) -
      ∑ i, (P.displacement i e : ℂ) *
        ((ε : ℂ) * ψ i (G.tail e) + (ε : ℂ) * ψ i (G.head e)) * u₀ (G.head e)
    2 * (∑ v ∈ S, v.elim (fun _ => 0) (P.terminalImbalance φ f ref)) =
      (∑ e ∈ A, ∑ i, ((P.displacement i e : ℂ) + (J i e : ℂ)) * ((ε : ℂ) * ψ i (G.tail e)) *
        (u₀ (G.head e) - u₀ (G.tail e))) +
      (∑ e ∈ A, ∑ i, (J i e : ℂ) * u₀ (G.head e) *
        ((ε : ℂ) * ψ i (G.head e) - (ε : ℂ) * ψ i (G.tail e))) +
      ∑ e ∈ A, R e := by
  intro G u u₀ A R
  rw [← P.tested_terminalMass_eq_headFlux f ref hf S φ hφ hpair]
  apply G.testedPhysicalFlux_current_expansion S u u₀ φ (fun i v => (ε : ℂ) * ψ i v)
    P.displacement J (fun i v hv => by simp [hψ i v hv])
  intro i v hv
  cases v with
  | inl x => exact hdiv i x
  | inr a => exact (hv (by simp [u₀,groundedValue])).elim

end RootedFluxPairing

/-- On the original signed law the tested terminal identity holds
simultaneously for every compactly supported test and bounded payoff. -/
theorem ae_rootedFlux_testedTerminalIdentity (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∃ P : RootedFluxPairing (B := B) L M K h rank z,
        ∀ (f : State d → ℂ) (ref : Port d), (∀ a, ‖f a‖ ≤ 1) →
        ∀ (S : Finset (NamedCurrentVertex d)) (φ : NamedCurrentVertex d → ℂ),
        (∀ v, v ∉ S → φ v = 0) →
        (∑ e ∈ P.network.testedArrows S,
          (φ (P.network.head e) - φ (P.network.tail e)) * P.harmonicValue f ref (P.network.head e)) =
        ∑ v ∈ S, v.elim (fun _ => 0) (P.terminalImbalance φ f ref) := by
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedFlux_corePartner (B := B) L M K h rank hr hb p rate hpos] with z ⟨P⟩ hpair
  exact ⟨P,fun f ref hf S φ hφ => P.tested_terminalMass_eq_headFlux f ref hf S φ hφ hpair⟩

end LorentzMirror.Homogenization
