import LorentzMirror.Homogenization.NamedWeakCurrent
import LorentzMirror.Homogenization.RareRoot.InfiniteGroundedCharge

open Filter MeasureTheory Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The physical named darts at a positive cut rate. Cut halves remain
distinct from retained site ports, including at the same lattice site. -/
def rootedFluxDart (L M K h : ℝ) (z : RootedSignedSample b d) : PhysicalDart d → Prop
  | .inl a => a.1 ∈ rootedInfiniteCore (B := B) L M K h z ∧
      Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a
  | .inr a => sampleCut z.1 (physicalBond a) = true

/-- The actual named return and its two opposite orientations under one
original signed sample. The return length is kept for moment transfer. -/
structure RootedFluxPairing (L M K h : ℝ) (rank : State d → ℕ) (z : RootedSignedSample b d) where
  pair : {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a} →
    {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a}
  length : {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a} → ℕ
  ret : ∀ a, rootedInfiniteNamedReturn (B := B) L M K h a.val z.1 = some (length a,(pair a).val)
  inv : Function.Involutive pair
  flip : ∀ a, rootedInfiniteArrowName (B := B) L M K h rank z (pair a).val ↔
    ¬ rootedInfiniteArrowName (B := B) L M K h rank z a.val

private theorem fullWitness_eventually_terminal_sign
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (core : ℕ → Finset (Site d)) :
    ∀ᶠ n in atTop,
      let V : CutVolume d := ⟨boxes n,cut⟩
      let O := V.orientationFromSigns ω (core n) (sharedPhysicalPathSigns V ω rank hr bits)
      ∃ e : V.Jump ω (core n), finiteDartName V e.val.val = .inr w.first ∧
        O.forward e = sharedPathForward rank bits w.first w.last := by
  have hnear (j : Fin w.length) :
      ∀ᶠ n in atTop, ∀ v, (namedStep ω cut ∅)^[j.val] (.inr w.first) = .inl v →
        (reverseState v).1 ∈ boxes n := by
    cases he : (namedStep ω cut ∅)^[j.val] (.inr w.first) with
    | inr t => exact Eventually.of_forall fun _ _ hc => by contradiction
    | inl v =>
      filter_upwards [hex (reverseState v).1] with n hn u hu
      exact (Sum.inl.inj hu) ▸ hn
  filter_upwards [hex w.first.1,eventually_all.mpr hnear] with n hn hs
  let V : CutVolume d := ⟨boxes n,cut⟩
  let t : V.Terminal := ⟨(⟨w.first.1,hn⟩,w.first.2),Or.inr w.firstCut⟩
  let e := V.terminalJump ω (core n) t
  let j := V.terminalJump ω ∅ t
  have hj : finiteDartName V j.val.val = .inr w.first := rfl
  exact ⟨e,rfl,forward_eq_sharedPathForward_of_witness V ω (core n) rank hr bits e j
    w.first w.last 0 w.length w.positive w.positive hj rfl w.finish
    (fun k hk => hs ⟨k,hk⟩) w.noEarlier⟩

private theorem rootedFlux_outgoingWitness_iff_fixed
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (z : RootedSignedSample b d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) (a : State d)
    (ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a)
    (w : FullNamedPathWitness (sampleMatching z.1) (sampleCut z.1) a) :
    hasOutgoingPathWitness rank a z ↔ sharedPathForward rank z.2 w.first w.last = true := by
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  constructor
  · rintro ⟨v,hv⟩
    have hw := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a w
    have hv' := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a v
    have he : ∀ᶠ n : ℕ in atTop, sharedPathForward rank z.2 w.first w.last = true := by
      filter_upwards [hw,hv',hex a.1] with n hw hv' hn
      let V := CutVolume.mk (boxes n) cut
      obtain ⟨e,he⟩ := active_siteJump_name V ω {a.1} a hn (Finset.mem_singleton_self _)
        (active_of_fewer_kept (boxKept_subset_infinite cut (boxes n)) ha)
      exact ((hw {a.1} e he).symm.trans (hv' {a.1} e he)).trans hv
    exact he.exists.choose_spec
  · exact fun H => ⟨w,H⟩

/-- Both orientations of each physical named dart stabilize on the true
finite core. This also identifies terminating halves with either sign,
rather than restricting the coupling to the sources. -/
theorem ae_rootedFluxDart_finite_iff (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ a : PhysicalDart d, ∀ᶠ n in atTop,
        let V := rootedCurrentVolume (B := B) n z
        let ω := sampleMatching z.1
        let C := rootedCurrentCore (B := B) L M K h n z
        let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
        ((∃ e : V.Jump ω C, finiteDartName V e.val.val = a) ↔
          rootedFluxDart (B := B) L M K h z a) ∧
        ∀ e : V.Jump ω C, finiteDartName V e.val.val = a →
          (O.forward e = true ↔ rootedInfiniteArrowName (B := B) L M K h rank z a) := by
  let γ := gridDigitLaw b d
  let ξ := markedCutSampleLaw d p rate
  haveI : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  haveI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hprod : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod ξ) := measurePreserving_fst
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) (rootedSignedLaw b d p rate) γ :=
    measurePreserving_fst.comp hprod
  have hξ : MeasurePreserving (fun z : RootedSignedSample b d => z.1.2) (rootedSignedLaw b d p rate) ξ :=
    measurePreserving_snd.comp hprod
  filter_upwards [hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    hprod.quasiMeasurePreserving.ae (markedGridCore_eventually_joint_ae (B := B) L M K h hb p rate hpos),
    hξ.quasiMeasurePreserving.ae (markedActivity_universal_stabilization_ae p rate hpos),
    ae_rootedSigned_fullNamedWitness (b := b) (d := d) p rate hpos,
    ae_rootedGroundedFiniteChart_stabilizes (B := B) L M K h rank hr hb p rate hpos] with z hex hcore hact hw hs
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let boxes := digitRootBox B (sampleDigits z.1)
  let C n := rootedCurrentCore (B := B) L M K h n z
  let V n := rootedCurrentVolume (B := B) n z
  let O n := (V n).orientationFromSigns ω (C n) (rootedCurrentSigns (B := B) rank hr n z)
  intro a
  cases a with
  | inl a =>
    filter_upwards [hex a.1,hcore a.1,hact a boxes hex,hs.1 a.1] with n he hc ha hstar
    have hv : (∃ e : (V n).Jump ω (C n), finiteDartName (V n) e.val.val = .inl a) ↔
        rootedFluxDart (B := B) L M K h z (.inl a) := by
      constructor
      · rintro ⟨e,he⟩
        have hgate := jump_name_site_facts (V n) ω (C n) e a he
        exact ⟨hc.mp hgate.1,ha.mp hgate.2⟩
      · rintro ⟨h₁,h₂⟩
        exact active_siteJump_name (V n) ω (C n) a he (hc.mpr h₁) (ha.mpr h₂)
    refine ⟨hv,fun e hn => ?_⟩
    change (O n).forward e = true ↔ a.2 ∈ (rootedInfiniteChart (B := B) L M K h rank z).outgoing a.1
    rw [← hstar,show (rootedGroundedFiniteChart (B := B) L M K h rank hr n z).outgoing a.1 =
      physicalOutgoingPorts (V n) ω (C n) (O n) a.1 from rfl,mem_physicalOutgoingPorts_iff]
    constructor
    · exact fun H => ⟨⟨e,H⟩,hn⟩
    · rintro ⟨u,hu⟩
      have heq : u.val = e := Subtype.ext (Subtype.ext (finiteDartName_injective _ (hu.trans hn.symm)))
      exact heq ▸ u.property
  | inr a =>
    by_cases hc : cut (physicalBond a) = true
    · have ha : Active ω (infiniteKept cut) a := Or.inl ⟨0,by
        rw [stateAt_zero,physicalBond_mem_infiniteKept,hc]
        decide⟩
      obtain ⟨w⟩ := hw a ha
      have hlast : w.last = a := w.last_eq_of_cut hc
      let v := w.reverseWitness
      have hv₀ : v.first = a := hlast
      have hsign : sharedPathForward rank z.2 v.first v.last = true ↔
          rootedOutgoingCutSource rank a z := by
        rw [show sharedPathForward rank z.2 v.first v.last =
          sharedPathForward rank z.2 w.last w.first from rfl,
          sharedPathForward_reverse rank z.2 hr (w.terminals_ne_of_exhaustion boxes hex)]
        have hwo := rootedFlux_outgoingWitness_iff_fixed rank hr z boxes hex a ha w
        change (!sharedPathForward rank z.2 w.first w.last) = true ↔
          sampleCut z.1 (physicalBond a) = true ∧ ¬ hasOutgoingPathWitness rank a z
        rw [hwo]
        cases sharedPathForward rank z.2 w.first w.last <;> simp [cut] at hc ⊢ <;> assumption
      filter_upwards [fullWitness_eventually_terminal_sign v rank hr z.2 boxes hex C] with n hn
      change ∃ e : (V n).Jump ω (C n), finiteDartName (V n) e.val.val = .inr v.first ∧
        (O n).forward e = sharedPathForward rank z.2 v.first v.last at hn
      obtain ⟨e,he,hse⟩ := hn
      rw [hv₀] at he
      refine ⟨iff_of_true ⟨e,he⟩ hc,fun t ht => ?_⟩
      have heq : t = e := Subtype.ext (Subtype.ext (finiteDartName_injective _ (ht.trans he.symm)))
      change (O n).forward t = true ↔ rootedOutgoingCutSource rank a z
      rw [heq,hse,hsign]
    · filter_upwards [hex (reverseState a).1] with n hn
      have hnone : ¬ ∃ e : (V n).Jump ω (C n), finiteDartName (V n) e.val.val = .inr a := by
        rintro ⟨e,he⟩
        cases h : e.val.val with
        | inl u => simp [finiteDartName,h] at he
        | inr t =>
          have ht : t.val.state = a := Sum.inr.inj (α := State d) (by simpa [finiteDartName,h] using he)
          have hcut := t.property
          have hnear : t.val.neighbor ∈ (V n).sites := by
            change (reverseState t.val.state).1 ∈ boxes n
            rwa [ht]
          exact hc (ht ▸ hcut.resolve_left (fun h => h hnear))
      refine ⟨iff_of_false hnone hc,fun e he => (hnone ⟨e,he⟩).elim⟩

private theorem finiteFlux_corePartner_name_sign (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (s : V.PathSigns ω) (e : V.Jump ω K) (a : State d)
    (ha : finiteDartName V e.val.val = .inl a) :
    finiteDartName V (V.corePartner ω K e).val.val = .inl (a.1,ω a.1 a.2) ∧
    (V.orientationFromSigns ω K s).forward (V.corePartner ω K e) =
      !(V.orientationFromSigns ω K s).forward e := by
  cases he : e.val.val with
  | inr t => simp [finiteDartName,he] at ha
  | inl q =>
    have hq : q.state = a := Sum.inl.inj (β := State d) (by simpa [finiteDartName,he] using ha)
    constructor
    · rw [← hq]
      change finiteDartName V (V.exposedTurn ω ∅ e.val.val) = _
      rw [he]
      simp [CutVolume.exposedTurn,CutVolume.scatter,finiteDartName,CutVolume.PortAt.state]
    · have he' : e.val = (⟨.inl q, he ▸ e.val.property⟩ : V.ActiveDart ω) := Subtype.ext he
      change s.forward (V.pathEntry ω ((V.alternating ω ∅).turn e.val)) =
        !s.forward (V.pathEntry ω e.val)
      rw [he',V.pathEntry_scatter_site,s.opposite_forward]

/-- On each actual retained star the original hidden pairing flips
the directed gate and preserves active physical port membership. -/
theorem ae_rootedFlux_corePartner (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ a : State d,
      let b := (a.1,sampleMatching z.1 a.1 a.2)
      rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedFluxDart (B := B) L M K h z (.inl b) ∧
      (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)) := by
  filter_upwards [ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos] with z hz
  intro a b ha
  have he : ∀ᶠ j : ℕ in atTop, rootedFluxDart (B := B) L M K h z (.inl b) ∧
      (rootedInfiniteArrowName (B := B) L M K h rank z (.inl b) ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)) := by
    filter_upwards [hz (.inl a),hz (.inl b)] with j hA hB
    obtain ⟨e,he⟩ := hA.1.mpr ha
    let V := rootedCurrentVolume (B := B) j z
    let ω := sampleMatching z.1
    let C := rootedCurrentCore (B := B) L M K h j z
    let s := rootedCurrentSigns (B := B) rank hr j z
    let e' := V.corePartner ω C e
    obtain ⟨hb,hs⟩ := finiteFlux_corePartner_name_sign V ω C s e a he
    refine ⟨hB.1.mp ⟨e',hb⟩,?_⟩
    rw [← hB.2 e' hb,← hA.2 e he]
    change (V.orientationFromSigns ω C s).forward (V.corePartner ω C e) = true ↔
      ¬ (V.orientationFromSigns ω C s).forward e = true
    rw [hs]
    cases (V.orientationFromSigns ω C s).forward e <;> decide
  exact he.exists.choose_spec

/-- The unsigned pairing, its exact lengths, and the orientation
reversal on the original infinite positive-rate graph. -/
theorem ae_rootedFluxPairing (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, Nonempty (RootedFluxPairing (B := B) L M K h rank z) := by
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hproj : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) :=
    measurePreserving_fst
  filter_upwards [ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos,
    hproj.quasiMeasurePreserving.ae (rootedNamedReturn_eventually_joint_ae (B := B) L M K h hb p rate hpos)]
    with z hfin hret
  let ω := sampleMatching z.1
  let V n := rootedCurrentVolume (B := B) n z
  let C n := rootedCurrentCore (B := B) L M K h n z
  let O n := (V n).orientationFromSigns ω (C n) (rootedCurrentSigns (B := B) rank hr n z)
  let D := {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a}
  let F a := rootedInfiniteArrowName (B := B) L M K h rank z a
  let R a := rootedInfiniteNamedReturn (B := B) L M K h a z.1
  have hactive (a : D) : NamedPathActive ω (sampleCut z.1) a.val := by
    rcases a with ⟨a,ha⟩
    cases a with
    | inl a => exact ha.2
    | inr a => exact ha
  have hstop (a : D) : namedTurn ω (rootedInfiniteCore (B := B) L M K h z) a.val = a.val := by
    rcases a with ⟨a,ha⟩
    cases a with
    | inl a =>
      have hc : a.1 ∈ rootedInfiniteCore (B := B) L M K h z := ha.1
      simp [namedTurn,hc]
    | inr a => rfl
  have hR (a : D) : ∃ m t, R a.val = some (m,t) := by
    have he : ∀ᶠ n : ℕ in atTop, ∃ m t, R a.val = some (m,t) := by
      filter_upwards [hfin a.val,hret a.val (hactive a) (hstop a)] with n hn hr
      obtain ⟨e,he⟩ := hn.1.mpr a.property
      have hm := namedReturn_finiteBoxCut (V n) ω (C n) e
      change namedReturn ω (finiteBoxCut (V n)) (C n : Set (Site d)) (finiteDartName (V n) e.val.val) =
        some (_,_) at hm
      rw [he] at hm
      exact ⟨_,_,hr.symm.trans hm⟩
    exact he.exists.choose_spec
  have hmatch (a : D) (m : ℕ) (t : PhysicalDart d) (ht : R a.val = some (m,t)) :
      rootedFluxDart (B := B) L M K h z t ∧ (F t ↔ ¬ F a.val) := by
    have he : ∀ᶠ n : ℕ in atTop, rootedFluxDart (B := B) L M K h z t ∧ (F t ↔ ¬ F a.val) := by
      filter_upwards [hfin a.val,hfin t,hret a.val (hactive a) (hstop a)] with n ha hb hc
      obtain ⟨e,he⟩ := ha.1.mpr a.property
      let e' := (V n).reverseJump ω (C n) e
      have hm := namedReturn_finiteBoxCut (V n) ω (C n) e
      change namedReturn ω (finiteBoxCut (V n)) (C n : Set (Site d)) (finiteDartName (V n) e.val.val) =
        some (_,finiteDartName (V n) e'.val.val) at hm
      rw [he] at hm
      have he' := congrArg Prod.snd (Option.some.inj (hm.symm.trans (hc.trans ht)))
      refine ⟨hb.1.mp ⟨e',he'⟩,?_⟩
      change rootedInfiniteArrowName (B := B) L M K h rank z t ↔
        ¬ rootedInfiniteArrowName (B := B) L M K h rank z a.val
      rw [← hb.2 e' he',← ha.2 e he]
      change (O n).forward ((V n).reverseJump ω (C n) e) = true ↔ ¬ (O n).forward e = true
      rw [(O n).reverse_forward e]
      cases (O n).forward e <;> decide
    exact he.exists.choose_spec
  let len (a : D) := (hR a).choose
  let head (a : D) := (hR a).choose_spec.choose
  have hread (a : D) : R a.val = some (len a,head a) := (hR a).choose_spec.choose_spec
  let mate (a : D) : D := ⟨head a,(hmatch a (len a) (head a) (hread a)).1⟩
  refine ⟨⟨mate,len,hread,?_,fun a => (hmatch a (len a) (head a) (hread a)).2⟩⟩
  intro a
  apply Subtype.ext
  have hv : ∀ t, a.val = .inr t → sampleCut z.1 (physicalBond t) = true := by
    intro t ht
    have ha := a.property
    rw [ht] at ha
    exact ha
  have he := namedReturn_reverse ω (sampleCut z.1) (rootedInfiniteCore (B := B) L M K h z)
    a.val (head a) (len a) hv (hstop a) (hread a)
  exact congrArg Prod.snd (Option.some.inj ((hread (mate a)).symm.trans he))

/-- The pairing determines the locally finite directed graph whose
arrows are the actual original outward dart labels. -/
abbrev RootedFluxArrow (L M K h : ℝ) (rank : State d → ℕ) (z : RootedSignedSample b d) :=
  {a : {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a} //
    rootedInfiniteArrowName (B := B) L M K h rank z a.val}

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

noncomputable def namedArrow (a : RootedFluxArrow (B := B) L M K h rank z) :
    NamedCurrentArrow (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) L M K h z) (rootedInfiniteArrowName (B := B) L M K h rank z) := by
  refine ⟨a.val.val,a.property,?_,?_,P.length a.val,(P.pair a.val).val,P.ret a.val⟩
  · intro t ht
    have ha := a.val.property
    rw [ht] at ha
    exact ha
  · have hv := a.val.property
    cases ha : a.val.val with
    | inl t =>
      rw [ha] at hv
      have hc : t.1 ∈ rootedInfiniteCore (B := B) L M K h z := hv.1
      simp [namedTurn,hc]
    | inr t => rfl

theorem namedArrow_head (a : RootedFluxArrow (B := B) L M K h rank z) :
    namedCurrentHead _ _ _ _ (P.namedArrow a) = (P.pair a.val).val := by
  have h₁ := (P.namedArrow a).property.2.2.2.choose_spec.choose_spec
  exact congrArg Prod.snd (Option.some.inj (h₁.symm.trans (P.ret a.val)))

noncomputable def outDart (a : RootedFluxArrow (B := B) L M K h rank z) : PhysicalDart d :=
  a.val.val

noncomputable def inDart (a : RootedFluxArrow (B := B) L M K h rank z) : PhysicalDart d :=
  (P.pair a.val).val

theorem inDart_injective : Function.Injective P.inDart := by
  intro a b h
  exact Subtype.ext (P.inv.injective (Subtype.ext h))

/-- Every inward physical dart is covered by exactly one original arrow. -/
noncomputable def arrowAtHead
    (a : {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a})
    (hs : ¬ rootedInfiniteArrowName (B := B) L M K h rank z a.val) :
    RootedFluxArrow (B := B) L M K h rank z :=
  ⟨P.pair a,(P.flip a).mpr hs⟩

theorem inDart_arrowAtHead (a : {a : PhysicalDart d // rootedFluxDart (B := B) L M K h z a})
    (ha : ¬ rootedInfiniteArrowName (B := B) L M K h rank z a.val) :
    P.inDart (P.arrowAtHead a ha) = a.val :=
  congrArg Subtype.val (P.inv a)

end RootedFluxPairing

end LorentzMirror.Homogenization
