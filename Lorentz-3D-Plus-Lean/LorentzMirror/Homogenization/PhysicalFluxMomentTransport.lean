import LorentzMirror.Homogenization.PhysicalFluxDisplacementTransfer
import LorentzMirror.Homogenization.RootedHeatShift
import LorentzMirror.Homogenization.UniformCellAverage
import LorentzMirror.Homogenization.SpatialFiniteSlotMeasurable

open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators ENNReal unitInterval Topology
namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- The exact finite slot moment is invariant under recentering, with
the orientation transported through the same physical route. -/
theorem rebaseFiniteFluxSlotMoment (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    let U := rebaseVolume V x
    let t := pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) s
    finiteFluxSlotMoment U (translate x ω) (rebaseBox K x)
      (U.orientationFromSigns (translate x ω) (rebaseBox K x) s) a i r =
      finiteFluxSlotMoment V ω K (V.orientationFromSigns ω K t) (shiftPhysicalDart x a) i r := by
  intro U t
  let A := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
  let D := V.orientationFromSigns ω K t
  let J := rebaseArrowEquiv V x ω K s
  have hi : Function.Injective (shiftPhysicalDart x) :=
    Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩
  change finiteFluxSlotMoment U (translate x ω) (rebaseBox K x) A a i r =
    finiteFluxSlotMoment V ω K D (shiftPhysicalDart x a) i r
  unfold finiteFluxSlotMoment
  apply Fintype.sum_equiv J
  intro e
  have hname : finiteDartName V (J e).val.val.val =
      shiftPhysicalDart x (finiteDartName U e.val.val.val) :=
    rebaseArrowEquiv_name V x ω K s e
  have hd : V.displacement ω K D i (J e) =
      U.displacement (translate x ω) (rebaseBox K x) A i e := rebaseDisplacement V x ω K s i e
  simp only [hname,hi.eq_iff,hd]


/-- Conditional over the independent physical signs, the recentered
slot and its ambient named slot have the same displacement moment. -/
theorem rebaseFluxSlotMoment_integral_signs (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    let U := rebaseVolume V x
    let η := translate x ω
    (∫ bits, finiteFluxSlotMoment U η (rebaseBox K x)
      (U.orientationFromSigns η (rebaseBox K x) (sharedPhysicalPathSigns U η rank hr bits)) a i r
      ∂commonSignLaw d) =
    ∫ bits, finiteFluxSlotMoment V ω K
      (V.orientationFromSigns ω K (sharedPhysicalPathSigns V ω rank hr bits))
      (shiftPhysicalDart x a) i r ∂commonSignLaw d := by
  intro U η
  let E := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω)
  let g (s : V.PathSigns ω) := finiteFluxSlotMoment V ω K (V.orientationFromSigns ω K s)
    (shiftPhysicalDart x a) i r
  let f₁ := E ∘ sharedPhysicalPathSigns U η rank hr
  let f₂ := sharedPhysicalPathSigns V ω rank hr
  have hm (W : CutVolume d) (ζ : Environment d) : Measurable (sharedPhysicalPathSigns W ζ rank hr) :=
    measurable_to_countable' (measurableSet_sharedPhysicalPathSigns W ζ rank hr)
  have hf₁ : Measurable f₁ := (measurable_of_countable E).comp (hm U η)
  have hf₂ : Measurable f₂ := hm V ω
  have hg : Measurable g := measurable_of_countable _
  have hmap : (commonSignLaw d).map f₁ = (commonSignLaw d).map f₂ :=
    commonSignLaw_pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) rank rank hr hr
  calc
    _ = ∫ bits, g (f₁ bits) ∂commonSignLaw d :=
      integral_congr_ae (Filter.Eventually.of_forall fun bits =>
        rebaseFiniteFluxSlotMoment V x ω K _ a i r)
    _ = ∫ t, g t ∂(commonSignLaw d).map f₁ :=
      (integral_map hf₁.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ t, g t ∂(commonSignLaw d).map f₂ := by rw [hmap]
    _ = _ := integral_map hf₂.aemeasurable hg.aestronglyMeasurable


theorem finiteFluxSlotMoment_integrable_signs (V : CutVolume d)
    (ω : Environment d) (K : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    Integrable (fun bits => finiteFluxSlotMoment V ω K
      (V.orientationFromSigns ω K (sharedPhysicalPathSigns V ω rank hr bits)) a i r)
      (commonSignLaw d) := by
  let S := sharedPhysicalPathSigns V ω rank hr
  let F (s : V.PathSigns ω) := finiteFluxSlotMoment V ω K (V.orientationFromSigns ω K s) a i r
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  letI : IsFiniteMeasure ((commonSignLaw d).map S) := (commonSignLaw d).isFiniteMeasure_map S
  have hf : Integrable F ((commonSignLaw d).map S) :=
    (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  exact (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable hs.aemeasurable).mp hf

/-- The finite named slot after translating the chosen ambient cell
to the origin, using the physical sign tape in that frame. -/
noncomputable def ambientRecenteredFluxSlotMoment {B m : ℕ}
    (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) (c : AmbientCell d m) (bits : State d → Bool) : ℝ :=
  let x := ambientCellCorner B c
  let U := rebaseVolume V x
  let η := translate x ω
  finiteFluxSlotMoment U η (rebaseBox K x)
    (U.orientationFromSigns η (rebaseBox K x) (sharedPhysicalPathSigns U η rank hr bits)) a i r

/-- Sign-averaged population moment per lattice site in a finite volume. -/
noncomputable def finiteFluxPopulationMoment
    (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank) (r : ℕ) : ℝ :=
  (∫ bits, ∑ e : V.Arrow ω K (V.orientationFromSigns ω K (sharedPhysicalPathSigns V ω rank hr bits)),
    ((V.jumpSiteDiameter ω K e.val + 1 : ℕ) : ℝ)^r ∂commonSignLaw d) / V.sites.card

/-- Exact finite ambient-cell and independent-sign bound. The
orientation stays inside the sign integral on the original graph. -/
theorem ambientFluxSlotMoment_integral_signs_le {B m : ℕ} [NeZero B]
    (hB : 0 < B) (hm : 0 < m) (V : CutVolume d) (hV : V.sites = cube d (B*m))
    (ω : Environment d) (K : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    ((∑ c : AmbientCell d m, ∫ bits, ambientRecenteredFluxSlotMoment (B := B)
       V ω K rank hr a i r c bits ∂commonSignLaw d) / Fintype.card (AmbientCell d m)) ≤
      ((B : ℝ)^d * 2^r) * finiteFluxPopulationMoment V ω K rank hr r := by
  unfold ambientRecenteredFluxSlotMoment finiteFluxPopulationMoment
  let μ := commonSignLaw d
  let S := sharedPhysicalPathSigns V ω rank hr
  let F (c : AmbientCell d m) (bits : State d → Bool) :=
    finiteFluxSlotMoment V ω K (V.orientationFromSigns ω K (S bits))
      (shiftPhysicalDart (ambientCellCorner B c) a) i r
  let G (s : V.PathSigns ω) := ∑ e : V.Arrow ω K (V.orientationFromSigns ω K s),
    ((V.jumpSiteDiameter ω K e.val + 1 : ℕ) : ℝ)^r
  have hF (c : AmbientCell d m) : Integrable (F c) μ := finiteFluxSlotMoment_integrable_signs V ω K rank hr _ i r
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  letI : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  letI : IsFiniteMeasure (μ.map S) := μ.isFiniteMeasure_map S
  have hG : Integrable (fun bits => G (S bits)) μ := by
    apply (integrable_map_measure (measurable_of_countable G).aestronglyMeasurable hs.aemeasurable).mp
    exact (SimpleFunc.ofFinite G).integrable_of_isFiniteMeasure
  simp_rw [rebaseFluxSlotMoment_integral_signs]
  change ((∑ c, ∫ bits, F c bits ∂μ) / _) ≤ ((B : ℝ)^d * 2^r) * ((∫ bits, G (S bits) ∂μ) / _)
  rw [← integral_finset_sum _ fun c _ => hF c, ← integral_div, ← integral_div, ← integral_const_mul]
  exact integral_mono ((integrable_finset_sum _ fun c _ => hF c).div_const _)
    ((hG.div_const _).const_mul _) fun bits =>
      finiteFluxSlotMoment_ambient_average_le hB hm V hV ω K (V.orientationFromSigns ω K (S bits)) a i r


variable {b B : ℕ} [NeZero b] [NeZero B]

/-- Exact finite displacement moment at the hierarchy root. -/
noncomputable def rootedFiniteFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ)
    (z : RootedSignedSample b d) : ℝ :=
  let V := rootedCurrentVolume (B := B) n z
  let C := rootedCurrentCore (B := B) L M K h n z
  let ω := sampleMatching z.1
  finiteFluxSlotMoment V ω C (V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)) a i r

/-- The same moment read after choosing an ambient cell of the
original hierarchy. The common signs are interpreted in that cell's
recentered physical frame. -/
noncomputable def centeredFiniteFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ)
    (c : AmbientCell d (b^n)) (z : MarkedCutSample d × (State d → Bool)) : ℝ :=
  let V := CutVolume.mk (cube d (B*b^n)) z.1.2
  let ω := fun y => (z.1.1 y).2
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1.1 y).1) ω z.1.2 n
  ambientRecenteredFluxSlotMoment (B := B) V ω core rank hr a i r c z.2


theorem centeredFiniteFluxSlotMoment_eq_rooted (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ)
    (digits : Fin d × ℕ → Fin b) (z : MarkedCutSample d × (State d → Bool)) :
    let c := digitAmbientRoot (fun j j' => digits (j,j')) n
    centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r c z =
      rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r
        ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2) := by
  intro c
  let x := ambientCellCorner B c
  let U := rebaseVolume (CutVolume.mk (cube d (B*b^n)) z.1.2) x
  let ω := fun y => (z.1.1 y).2
  let mark := fun y => (z.1.1 y).1
  let core := uncenteredMarkedGridCore (B := B) (b := b) L M K h mark ω z.1.2 n
  let C := finiteMarkedGridCore (B := B) L M K h (fun y => mark (x+y))
    (translate x ω) (fun j j' => digits (j,j')) (z.1.2 ∘ shiftBond x) n
  have hC : C = rebaseBox core x :=
    finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K h mark ω z.1.2 (fun j j' => digits (j,j')) n
  let s := sharedPhysicalPathSigns U (translate x ω) rank hr z.2
  change finiteFluxSlotMoment U (translate x ω) (rebaseBox core x)
    (U.orientationFromSigns (translate x ω) (rebaseBox core x) s) a i r =
    finiteFluxSlotMoment U (translate x ω) C (U.orientationFromSigns (translate x ω) C s) a i r
  rw [hC]


local instance fluxMomentDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance fluxMomentDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance fluxMomentOptionSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤

/-- The exact core departure-slot moment is measurable by its
original outgoing gate and named first-return endpoint. -/
theorem measurable_rootedFiniteFluxSlotMoment_core (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) :
    Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n (.inl a) i r) := by
  let A := rootedSpatialFiniteChart (B := B) (b := b) L M K h rank hr n
  let S := {z : RootedSignedSample b d | a.2 ∈ (A z).outgoing a.1}
  let F (z : RootedSignedSample b d) :=
    finiteCurrentEndpoint (rootedCurrentVolume (B := B) n z) (sampleMatching z.1)
      (rootedCurrentCore (B := B) L M K h n z) (.inl a)
  let g (e : Option (PhysicalDart d)) :=
    (e.map (fun t => |rootedDartPosition t i - rootedDartPosition (.inl a) i|^r)).getD 0
  have hF : Measurable F := measurable_rootedFiniteEndpoint L M K h n (.inl a)
  have hS : MeasurableSet S := measurableSet_rootedSpatialFiniteChart_outgoing L M K h rank hr n a
  have hm : Measurable (fun z => if z ∈ S then g (F z) else 0) :=
    ((measurable_of_countable g).comp hF).ite hS measurable_const
  convert hm using 1
  funext z
  let V := rootedCurrentVolume (B := B) n z
  let C := rootedCurrentCore (B := B) L M K h n z
  let ω := sampleMatching z.1
  let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
  change finiteFluxSlotMoment V ω C O (.inl a) i r = if z ∈ S then g (F z) else 0
  have hg : z ∈ S ↔ ∃ e : V.Arrow ω C O, finiteDartName V e.val.val.val = .inl a :=
    mem_physicalOutgoingPorts_iff V ω C O a.1 a.2
  by_cases hz : z ∈ S
  · obtain ⟨e,he⟩ := hg.mp hz
    rw [if_pos hz,← he,finiteFluxSlotMoment_at_arrow,finiteDisplacement_eq_named]
    have hh : F z = some (finiteDartName V (V.reverseJump ω C e.val).val.val) := by
      change finiteCurrentEndpoint V ω C (.inl a) = _
      rw [← he]
      exact namedCurrentEndpoint_of_jump V ω C e.val
    simp only [hh,g,Option.map_some,Option.getD_some,he]
  · rw [if_neg hz]
    unfold finiteFluxSlotMoment
    exact Finset.sum_eq_zero fun e _ => if_neg fun he => hz (hg.mpr ⟨e,he⟩)


theorem measurable_centeredFiniteFluxSlotMoment_of_measurable
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ) (c : AmbientCell d (b^n))
    (hroot : Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r)) :
    Measurable (centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r c) := by
  let F := centeredFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r
  obtain ⟨digits,hd⟩ := digitAmbientRoot_surjective n c
  have ht := (translateMarkedCutSample_preserves 0 0 (ambientCellCorner B c)).measurable
  have hs : Measurable (fun z : MarkedCutSample d × (State d → Bool) =>
      ((digits,translateMarkedCutSample (ambientCellCorner B c) z.1),z.2)) :=
    (measurable_const.prodMk (ht.comp measurable_fst)).prodMk measurable_snd
  have Hm := hroot.comp hs
  change Measurable (F c)
  convert Hm using 1
  funext z
  have he := centeredFiniteFluxSlotMoment_eq_rooted (B := B) L M K h rank hr n a i r digits z
  dsimp only at he
  change digitAmbientRoot (fun j j' => digits (j,j')) n = c at hd
  rw [hd] at he
  exact he

theorem measurable_centeredFiniteFluxSlotMoment_core
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) (c : AmbientCell d (b^n)) :
    Measurable (centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n (.inl a) i r c) :=
  measurable_centeredFiniteFluxSlotMoment_of_measurable (B := B) (b := b) L M K h rank hr n (.inl a) i r c
    (measurable_rootedFiniteFluxSlotMoment_core (B := B) (b := b) L M K h rank hr n a i r)


/-- Recenter the actual core departure observable under the original
marked, cut and sign law. No orientation is averaged in this equality. -/
theorem rootedFluxSlotMoment_lintegral_uncenter_of_measurable
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I)
    (hroot : Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r)) :
    let μ := rootedSignedLaw b d p rate
    let ν := (uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
      ((markedCutSampleLaw d p rate).prod (commonSignLaw d))
    (∫⁻ z, ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r z) ∂μ) =
      ∫⁻ v, ENNReal.ofReal (centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r v.1 v.2) ∂ν := by
  intro μ ν
  let F := centeredFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r
  have hFc c := measurable_centeredFiniteFluxSlotMoment_of_measurable (B := B) (b := b) L M K h rank hr n a i r c hroot
  let J (v : AmbientCell d (b^n) × MarkedCutSample d × (State d → Bool)) := ENNReal.ofReal (F v.1 v.2)
  have hJ : Measurable J := (measurable_from_prod_countable_right hFc).ennreal_ofReal
  let R (z : RootedSignedSample b d) :=
    let c := digitAmbientRoot (sampleDigits z.1) n
    (c,translateMarkedCutSample (-ambientCellCorner B c) z.1.2,z.2)
  have hR : MeasurePreserving R μ ν := uncenterSignedSample_preserves n p rate
  change _ = ∫⁻ v, J v ∂ν
  rw [← hR.lintegral_comp hJ]
  apply lintegral_congr
  rintro ⟨⟨digits,field⟩,bits⟩
  let c := digitAmbientRoot (fun j j' => digits (j,j')) n
  let x := ambientCellCorner B c
  change ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r
    ((digits,field),bits)) = ENNReal.ofReal (F c (translateMarkedCutSample (-x) field,bits))
  apply congrArg ENNReal.ofReal
  have he := centeredFiniteFluxSlotMoment_eq_rooted (B := B) L M K h rank hr n a i r digits
    (translateMarkedCutSample (-x) field,bits)
  change F c (translateMarkedCutSample (-x) field,bits) =
    rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r
      ((digits,translateMarkedCutSample x (translateMarkedCutSample (-x) field)),bits) at he
  rw [translateMarkedCutSample_cancel] at he
  exact he.symm

theorem rootedCoreFluxSlotMoment_lintegral_uncenter
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) :
    let μ := rootedSignedLaw b d p rate
    let ν := (uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
      ((markedCutSampleLaw d p rate).prod (commonSignLaw d))
    (∫⁻ z, ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n (.inl a) i r z) ∂μ) =
      ∫⁻ v, ENNReal.ofReal (centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n (.inl a) i r v.1 v.2) ∂ν :=
  rootedFluxSlotMoment_lintegral_uncenter_of_measurable (B := B) (b := b) L M K h rank hr n (.inl a) i r p rate
    (measurable_rootedFiniteFluxSlotMoment_core (B := B) (b := b) L M K h rank hr n a i r)


/-- The actual infinite moment observable, set to zero on vacant or
inward slots. The finite moment has exactly this eventual value. -/
noncomputable def rootedInfiniteFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) (z : RootedSignedSample b d) : ℝ :=
  if rootedInfiniteArrowName (B := B) L M K h rank z a then
    |rootedDartPosition (rootedInfiniteArrowEnd (B := B) L M K h z a) i - rootedDartPosition a i|^r
  else 0

theorem ae_rootedFluxSlotMoment_eventually
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ᶠ n in atTop,
      rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r z =
        rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z := by
  filter_upwards [ae_rootedFluxPairing (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedFluxDart_finite_iff (B := B) L M K h rank hr hb p rate hpos,
    ae_rootedFlux_slotMoment_eventually (B := B) L M K h rank hr hb p rate hpos]
    with z ⟨P⟩ hfin hslot
  by_cases ha : rootedInfiniteArrowName (B := B) L M K h rank z a
  · have hvalid : rootedFluxDart (B := B) L M K h z a := by
      cases a with
      | inl q =>
        have hh := (mem_infinitePhysicalOutgoingPorts_iff (sampleMatching z.1) (sampleCut z.1)
          (rootedInfiniteCore (B := B) L M K h z) _ q.1 q.2).mp ha
        exact ⟨hh.1,hh.2.1⟩
      | inr q => exact ha.1
    let e : RootedFluxArrow (B := B) L M K h rank z := ⟨⟨a,hvalid⟩,ha⟩
    filter_upwards [hslot P e] with n hn
    have he := hn i r
    change rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r z =
      |P.displacement i e|^r at he
    rw [he,rootedInfiniteFluxSlotMoment,if_pos ha]
    unfold RootedFluxPairing.displacement
    change |RootedFluxPairing.vertexPosition (namedCurrentVertex (P.inDart e)) i -
      RootedFluxPairing.vertexPosition (namedCurrentVertex a) i|^r = _
    rw [RootedFluxPairing.vertexPosition_namedCurrentVertex,RootedFluxPairing.vertexPosition_namedCurrentVertex,
      P.inDart_eq_chartEnd]
  · filter_upwards [hfin a] with n hn
    rw [rootedInfiniteFluxSlotMoment,if_neg ha]
    unfold rootedFiniteFluxSlotMoment finiteFluxSlotMoment
    exact Finset.sum_eq_zero fun e _ => if_neg fun he => ha ((hn.2 e.val he).mp e.property)


/-- Fatou closure of the original-law core departure moment estimate.
Vacant and inward slots have zero cost in both charts. -/
theorem rootedFluxSlotMoment_lintegral_le_liminf_of_measurable
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hroot : ∀ n, Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r)) :
    let μ := rootedSignedLaw b d p rate
    (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z) ∂μ) ≤
      liminf (fun n => ∫⁻ z, ENNReal.ofReal
        (rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r z) ∂μ) atTop := by
  intro μ
  let F n := fun z : RootedSignedSample b d =>
    ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r z)
  let G := fun z : RootedSignedSample b d =>
    ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z)
  have hG : (∫⁻ z, G z ∂μ) = ∫⁻ z, liminf (fun n => F n z) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_rootedFluxSlotMoment_eventually (B := B) L M K h rank hr hb a i r p rate hpos]
      with z hz
    have he : ∀ᶠ n in atTop, G z = F n z := hz.mono fun _ hn => congrArg ENNReal.ofReal hn.symm
    exact ((tendsto_const_nhds (x := G z)).congr' he).liminf_eq.symm
  change (∫⁻ z, G z ∂μ) ≤ _
  rw [hG]
  exact lintegral_liminf_le fun n =>
    (hroot n).ennreal_ofReal

theorem rootedCoreFluxSlotMoment_lintegral_le_liminf
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (a : State d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let μ := rootedSignedLaw b d p rate
    (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i r z) ∂μ) ≤
      liminf (fun n => ∫⁻ z, ENNReal.ofReal
        (rootedFiniteFluxSlotMoment (B := B) L M K h rank hr n (.inl a) i r z) ∂μ) atTop :=
  rootedFluxSlotMoment_lintegral_le_liminf_of_measurable (B := B) (b := b) L M K h rank hr hb (.inl a) i r p rate hpos
    (fun n => measurable_rootedFiniteFluxSlotMoment_core (B := B) (b := b) L M K h rank hr n a i r)


set_option maxHeartbeats 400000 in
theorem lintegral_centeredFluxSlotMoment_eq_cellAverage_of_measurable
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I)
    (hroot : Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r)) :
    let F := centeredFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r
    let ν := (uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
      ((markedCutSampleLaw d p rate).prod (commonSignLaw d))
    (∫⁻ v, ENNReal.ofReal (F v.1 v.2) ∂ν) =
      ∫⁻ z : MarkedCutSample d, ENNReal.ofReal
        ((∑ c : AmbientCell d (b^n), ∫ bits, F c (z,bits) ∂commonSignLaw d) /
          Fintype.card (AmbientCell d (b^n))) ∂markedCutSampleLaw d p rate := by
  intro F ν
  letI : Nonempty (AmbientCell d (b^n)) := ⟨fun _ => ⟨0,pow_pos (NeZero.pos b) n⟩⟩
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hm : Measurable (Function.uncurry F) := measurable_from_prod_countable_right
    (fun c => measurable_centeredFiniteFluxSlotMoment_of_measurable (B := B) (b := b)
      L M K h rank hr n a i r c hroot)
  have hi (c : AmbientCell d (b^n)) (z : MarkedCutSample d) :
      Integrable (fun bits => F c (z,bits)) (commonSignLaw d) := by
    let x := ambientCellCorner B c
    let U := rebaseVolume (CutVolume.mk (cube d (B*b^n)) z.2) x
    let ω := fun y => (z.1 y).2
    let core := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1 y).1) ω z.2 n
    exact finiteFluxSlotMoment_integrable_signs U (translate x ω) (rebaseBox core x) rank hr a i r
  have hn (c : AmbientCell d (b^n)) (z : MarkedCutSample d × (State d → Bool)) : 0 ≤ F c z := by
    unfold F centeredFiniteFluxSlotMoment ambientRecenteredFluxSlotMoment finiteFluxSlotMoment
    exact Finset.sum_nonneg fun _ _ => by
      split
      · apply pow_nonneg (abs_nonneg _)
      · exact le_rfl
  apply lintegral_uniformCell_signAverage (markedCutSampleLaw d p rate) (commonSignLaw d) F
  · exact hm
  · exact hi
  · exact hn

theorem lintegral_centeredCoreFluxSlotMoment_eq_cellAverage
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) :
    let F := centeredFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n (.inl a) i r
    let ν := (uniformOn (Set.univ : Set (AmbientCell d (b^n)))).prod
      ((markedCutSampleLaw d p rate).prod (commonSignLaw d))
    (∫⁻ v, ENNReal.ofReal (F v.1 v.2) ∂ν) =
      ∫⁻ z : MarkedCutSample d, ENNReal.ofReal
        ((∑ c : AmbientCell d (b^n), ∫ bits, F c (z,bits) ∂commonSignLaw d) /
          Fintype.card (AmbientCell d (b^n))) ∂markedCutSampleLaw d p rate :=
  lintegral_centeredFluxSlotMoment_eq_cellAverage_of_measurable (B := B) (b := b) L M K h rank hr n (.inl a) i r p rate
    (measurable_rootedFiniteFluxSlotMoment_core (B := B) (b := b) L M K h rank hr n a i r)


/-- The original full-box population moment per lattice site. -/
noncomputable def ambientFluxPopulationMoment
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n r : ℕ) (z : MarkedCutSample d) : ℝ :=
  let V := CutVolume.mk (cube d (B*b^n)) z.2
  let ω := fun y => (z.1 y).2
  let C := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1 y).1) ω z.2 n
  finiteFluxPopulationMoment V ω C rank hr r

/-- Pointwise estimate of the sign-averaged core slot in the
uncentered marked-and-cut field. -/
theorem centeredFluxSlotMoment_cellAverage_le
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ) (z : MarkedCutSample d) :
    ((∑ c : AmbientCell d (b^n), ∫ bits,
      centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n a i r c (z,bits) ∂commonSignLaw d) /
      Fintype.card (AmbientCell d (b^n))) ≤
      ((B : ℝ)^d * 2^r) * ambientFluxPopulationMoment (B := B) (b := b) L M K h rank hr n r z := by
  let V := CutVolume.mk (cube d (B*b^n)) z.2
  let ω := fun y => (z.1 y).2
  let C := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1 y).1) ω z.2 n
  exact ambientFluxSlotMoment_integral_signs_le (B := B) (m := b^n)
    (NeZero.pos B) (pow_pos (NeZero.pos b) n) V rfl ω C rank hr a i r

theorem centeredCoreFluxSlotMoment_cellAverage_le
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) (z : MarkedCutSample d) :
    ((∑ c : AmbientCell d (b^n), ∫ bits,
      centeredFiniteFluxSlotMoment (B := B) L M K h rank hr n (.inl a) i r c (z,bits) ∂commonSignLaw d) /
      Fintype.card (AmbientCell d (b^n))) ≤
      ((B : ℝ)^d * 2^r) * ambientFluxPopulationMoment (B := B) (b := b) L M K h rank hr n r z :=
  centeredFluxSlotMoment_cellAverage_le (B := B) (b := b) L M K h rank hr n (.inl a) i r z


/-- The finite original-law core moment is bounded by the integral
of the uncentered population moment times the base-cell factor. -/
theorem rootedFluxSlotMoment_lintegral_le_population_of_measurable
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I)
    (hroot : Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r)) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) (b := b)
      L M K h rank hr n a i r z) ∂rootedSignedLaw b d p rate) ≤
      ∫⁻ z, ENNReal.ofReal (((B : ℝ)^d * 2^r) *
        ambientFluxPopulationMoment (B := B) (b := b) L M K h rank hr n r z)
        ∂markedCutSampleLaw d p rate := by
  have hu := rootedFluxSlotMoment_lintegral_uncenter_of_measurable (B := B) (b := b)
    L M K h rank hr n a i r p rate hroot
  have hc := lintegral_centeredFluxSlotMoment_eq_cellAverage_of_measurable (B := B) (b := b)
    L M K h rank hr n a i r p rate hroot
  refine hu.le.trans (hc.le.trans (lintegral_mono ?_))
  intro z
  exact ENNReal.ofReal_le_ofReal
    (centeredFluxSlotMoment_cellAverage_le (B := B) (b := b) L M K h rank hr n a i r z)

theorem rootedCoreFluxSlotMoment_lintegral_le_population
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) (b := b)
      L M K h rank hr n (.inl a) i r z) ∂rootedSignedLaw b d p rate) ≤
      ∫⁻ z, ENNReal.ofReal (((B : ℝ)^d * 2^r) *
        ambientFluxPopulationMoment (B := B) (b := b) L M K h rank hr n r z)
        ∂markedCutSampleLaw d p rate :=
  rootedFluxSlotMoment_lintegral_le_population_of_measurable (B := B) (b := b) L M K h rank hr n (.inl a) i r p rate
    (measurable_rootedFiniteFluxSlotMoment_core (B := B) (b := b) L M K h rank hr n a i r)


end LorentzMirror.Homogenization
