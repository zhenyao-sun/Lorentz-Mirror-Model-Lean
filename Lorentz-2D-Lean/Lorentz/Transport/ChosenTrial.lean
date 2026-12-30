module

public import Lorentz.Transport.ChosenMarkTail
public import Lorentz.ExposureMeasuredStep

@[expose] public section

namespace Lorentz.Transport

open Network Exposure Geometry ArmCollisionSums ScaleParameterBudget Network.ExposedWire Network.PhysicalEnergy
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

/-- The support of the actual finite record includes clock nonnegativity
and the sampled nomination's location in its own tile. -/
theorem finiteExposureLaw_support {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ v ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) v) ≤ 1) :
    ∀ᵐ o ∂finiteExposureLaw sites exterior tile q hq mass hcap,
      (∀ k, 0 ≤ o.2.2 k) ∧ ∀ i v, o.2.1 i = some v → v ∈ (tile i).sites := by
  let law := finiteExposureLaw sites exterior tile q hq mass hcap
  have hclock : MeasurePreserving (fun o : ExposureOutcome ι sites ↦ o.2.2) law (clockLaw ι) :=
    ⟨measurable_snd.comp measurable_snd, finiteExposureLaw_clock_marginal sites exterior tile q hq mass hcap⟩
  exact (hclock.quasiMeasurePreserving.ae clockLaw_ae_nonnegative).and
    (finiteExposureLaw_ae_mem_tile sites exterior tile q hq mass hcap)

/-- Independent physical, clock and nomination seeds are put in the
original block by their actual physical positions. -/
def chosenTrialSeed {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (center : Vertex) (radius : ℝ)
    (k : ResamplingCoordinate (Center q hq n j) input.sites) : Prop :=
  dist center.toPoint (resamplingSeedLocation
    (fun i : Center q hq n j ↦ tileCenter input.anchor (selectedMeshIndex q hq n j) i.val) k).toPoint ≤ radius

noncomputable def chosenTrialRegion {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (center : Vertex) (radius : ℝ) : Finset Vertex :=
  (square input.anchor (energyRadius n j)).filter fun x ↦ dist center.toPoint x.toPoint ≤ radius

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Estimate the indicators of actual local seed tests in one box. The
wire and count exceptions use the two real sampled graphs, and replacing
the local seeds changes activity only in the one-block halo. -/
theorem chosenTrial_local_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (center : Vertex) {W s : ℝ} (m : ℕ)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hstart : startTime q hq n j ≤ s)
    (hM : 2 ≤ moderate q hq n j)
    (hbudget : 4 * (2 * (W + 2) + 5)^2 ≤ (moderate q hq n j)^2)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1)
    (hmesh : (energyGeometry q hq n input.anchor j).mesh ≤ (energyGeometry q hq n input.anchor j).side)
    (hreach : (W + 1) * blockSide q hq n j s + blockSide q hq n j s / moderate q hq n j ≤
      mesh q hq n j * (m : ℝ))
    (η : ℝ≥0∞)
    (hwire : input.law s (chosenWireFailure input.exterior (blockSide q hq n j s / moderate q hq n j)) ≤ η) :
    let M := moderate q hq n j
    let L := blockSide q hq n j s
    let span := L / M
    let radius := (W + 1) * L
    let localSeed := chosenTrialSeed input center (W * L)
    let LSeeds := (k : {k // localSeed k}) → ResamplingCoordinate.value input.tile k.val
    let μ := resamplingCoordinateLaw input.tile q hq input.mass input.exterior hcap
    let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value input.tile) localSeed
    let decode := readResamplingSample input.exterior ∘ resamplingSampleEquiv input.tile ∘ split.symm
    let inside := square input.anchor (energyRadius n j)
    let region := chosenTrialRegion input center (radius + span)
    let score := chosenTrialRegion input center (L : ℝ)
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
    let law := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass
      (fun x ↦ hcap (fill input.sites input.exterior x))
    let geo := energyGeometry q hq n input.anchor j
    let coarse := PhysicalGrid.cellOf geo.origin geo.mesh center
    let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
    let K := max 1 (12 * (⌈M^14⌉₊ : ℝ) * T)
    ∀ (bad : Set LSeeds) (_hbad : MeasurableSet bad) (ξ : ℝ≥0∞)
      (_hξ : (Measure.pi fun k : {k // localSeed k} ↦ μ k.val) bad ≤ ξ)
      (event : Set (ExposureOutcome (Center q hq n j) input.sites)) (_hevent : MeasurableSet event)
      (_hlocal : ∀ p, decode p ∈ event ↔ p.1 ∈ bad),
    (∫⁻ o, event.indicator (fun p ↦ ENNReal.ofReal (physicalRegionalStar geo input.exterior score (sample p))) o ∂law)
      ≤ (ENNReal.ofReal (4 + 20 * K) * ξ) *
          (∫⁻ o, ENNReal.ofReal (physicalRegionalTrialBudget geo input.exterior region coarse (m + 2) (sample o)) ∂law)
        + ENNReal.ofReal (128 * (Fintype.card (Center q hq n j) : ℝ)) *
          (2 * (ENNReal.ofReal (Real.exp (-(M^2))) + η)) := by
  classical
  intro M L span radius localSeed LSeeds μ split decode inside region score sample law geo coarse T K
    bad hbad ξ hξ event hevent hlocal
  let countBad : Set (SquareSample inside) := {a | ⌈M ^ 14⌉₊ ≤ (a.active ∩ region).card}
  let dataBad : Set (ExposureOutcome (Center q hq n j) input.sites) :=
    {o | ¬ ((∀ k, 0 ≤ o.2.2 k) ∧ ∀ i x, o.2.1 i = some x → x ∈ (input.tile i).sites)}
  let sampleBad := countBad ∪ chosenWireFailure input.exterior span
  let failure := (sample ⁻¹' sampleBad) ∪ dataBad
  let Lseeds := (k : {k // localSeed k}) → ResamplingCoordinate.value input.tile k.val
  let Rseeds := (k : {k // ¬localSeed k}) → ResamplingCoordinate.value input.tile k.val
  let B : Set (Lseeds × (Lseeds × Rseeds)) := {p |
    decode (p.1, p.2.2) ∈ failure ∨ decode p.2 ∈ failure}
  have hm : 1 ≤ M := by linarith only [hM]
  have hm₀ : 0 < M := zero_lt_one.trans_le hm
  have hL : 0 ≤ L := by unfold L blockSide lambda scale mesh; positivity
  have hspan : span ≤ L := div_le_self hL hm
  have hscore (x : Vertex) (hx : x ∈ score) : x ∈ inside ∧ dist center.toPoint x.toPoint ≤ radius + span := by
    refine ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans ?_⟩
    have : 0 ≤ span := div_nonneg hL hm₀.le
    dsimp [radius]
    nlinarith only [mul_nonneg hW hL, this]
  have hregion (x : Vertex) (hx : x ∈ region) : dist center.toPoint x.toPoint ≤ (W + 2) * L := by
    refine ((Finset.mem_filter.mp hx).2).trans ?_
    dsimp [radius]
    linarith only [hspan]
  have hdataBad : MeasurableSet dataBad := by
    classical
    let goodClock : Set (Center q hq n j ⊕ Center q hq n j → ℝ) := {v | ∀ k, 0 ≤ v k}
    let goodNom : Set (Center q hq n j → Option Vertex) :=
      {a | ∀ i x, a i = some x → x ∈ (input.tile i).sites}
    have hC : MeasurableSet goodClock := by
      have hEq : goodClock = ⋂ k, Function.eval k ⁻¹' Set.Ici (0 : ℝ) := by
        ext v
        simp [goodClock]
      rw [hEq]
      exact MeasurableSet.iInter fun k ↦ measurableSet_Ici.preimage (measurable_pi_apply k)
    have hN : MeasurableSet goodNom := (Set.to_countable _).measurableSet
    exact ((hC.preimage (measurable_snd.comp measurable_snd)).inter
      (hN.preimage (measurable_fst.comp measurable_snd))).compl
  have hsamp : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hstart (proximity_mono q hq n hm₀) (proximity_nonneg q hq n hm₀ s) (alpha_nonneg q hq n j)
  have hSB : MeasurableSet sampleBad := (Set.to_countable _).measurableSet
  have hfailure : MeasurableSet failure := (hsamp hSB).union hdataBad
  have hdecode : Measurable decode := (measurable_readResamplingSample input.exterior).comp
    ((resamplingSampleEquiv input.tile).measurable.comp split.symm.measurable)
  have hB : MeasurableSet B := ((hdecode.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hfailure).union
      ((hdecode.comp measurable_snd) hfailure)
  have hsupport := finiteExposureLaw_support input.sites input.exterior input.tile q hq input.mass
    (fun a ↦ hcap (fill input.sites input.exterior a))
  have hnull : law dataBad = 0 := ae_iff.mp hsupport
  have hcount := chosenEnergy_regionalActiveCount_tail input center region
    (show 0 ≤ W + 2 by positivity) hs hstart hM hbudget hregion htile
  have hbadLaw : law failure ≤ ENNReal.ofReal (Real.exp (-(M^2))) + η := by
    refine (measure_union_le _ _).trans ?_
    rw [hnull,add_zero,← Measure.map_apply hsamp hSB]
    exact (measure_union_le _ _).trans (add_le_add hcount hwire)
  have hp := finiteExposureResampling_two_sample_failure_le input.sites input.tile q hq input.mass
    input.exterior hcap localSeed failure hfailure
  have hweak : 0 < geo.weak := by
    change 0 < (M^2)⁻¹
    positivity
  have hd : (geo.mesh : ℝ) = mesh q hq n j := by simp [geo,energyGeometry,mesh]
  have hreach' : radius + span ≤ (geo.mesh : ℝ) * (m : ℝ) := by rw [hd]; exact hreach
  have hc := finiteExposureResampling_physicalRegion_le input.sites input.tile q hq input.mass
    input.exterior hcap localSeed bad hbad ξ hξ event hevent B hB input.anchor center
    (energyRadius n j) m geo radius span score ⌈M^14⌉₊ hweak rfl
    hmesh hreach' hscore Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s
    (alpha q hq n j) hstart (proximity_mono q hq n hm₀) (proximity_nonneg q hq n hm₀ s)
    (alpha_nonneg q hq n j) hlocal ?_
  · dsimp only at hc hp
    simpa only [Finset.card_univ,region,chosenTrialRegion,sample,law,coarse,K,T] using hc.trans
      (add_le_add le_rfl (mul_le_mul' le_rfl (hp.trans (mul_le_mul' le_rfl hbadLaw))))
  · dsimp only
    intro p hp
    let old := decode (p.1, p.2.2)
    let new := decode p.2
    have hold : old ∉ failure := fun h ↦ hp (Or.inl h)
    have hnew : new ∉ failure := fun h ↦ hp (Or.inr h)
    have holdSB : sample old ∉ sampleBad := fun h ↦ hold (Or.inl h)
    have hnewSB : sample new ∉ sampleBad := fun h ↦ hnew (Or.inl h)
    have holdData : (∀ k, 0 ≤ old.2.2 k) ∧
        ∀ i x, old.2.1 i = some x → x ∈ (input.tile i).sites :=
      not_not.mp (fun h ↦ hold (Or.inr h))
    have hnewData : (∀ k, 0 ≤ new.2.2 k) ∧
        ∀ i x, new.2.1 i = some x → x ∈ (input.tile i).sites :=
      not_not.mp (fun h ↦ hnew (Or.inr h))
    have hcountOld : ((sample old).active ∩ region).card ≤ ⌈M^14⌉₊ :=
      (lt_of_not_ge (fun h ↦ holdSB (Or.inl h))).le
    have hcountNew : ((sample new).active ∩ region).card ≤ ⌈M^14⌉₊ :=
      (lt_of_not_ge (fun h ↦ hnewSB (Or.inl h))).le
    have hwireOld (w : WireEnd inside (sample old).active) :
        ¬w.hasSpan ((sample old).field input.exterior) 0 1 span :=
      fun h ↦ holdSB (Or.inr ⟨w,h⟩)
    have hwireNew (w : WireEnd inside (sample new).active) :
        ¬w.hasSpan ((sample new).field input.exterior) 0 1 span :=
      fun h ↦ hnewSB (Or.inr ⟨w,h⟩)
    let whereAt (i : Center q hq n j) := tileCenter input.anchor (selectedMeshIndex q hq n j) i.val
    let seed := split.symm p.2
    let seed' := split.symm (p.1,p.2.2)
    have hagree (k : ResamplingCoordinate (Center q hq n j) input.sites)
        (hk : W * L < dist center.toPoint (resamplingSeedLocation whereAt k).toPoint) :
        seed k = seed' k :=
      resamplingBlocks_agree_outside input.tile localSeed p.2.1 p.1 p.2.2 k (not_le.mpr hk)
    have hchange := physicalResampling_changedSites_local (inside := inside) input.tile input.exterior
      whereAt center.toPoint (W*L) (mesh q hq n j) (by unfold mesh; positivity) htile
      seed seed' hagree Finset.univ (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
      (proximity_mono q hq n hm₀) (proximity_nonneg q hq n hm₀ s) (alpha_nonneg q hq n j)
      ⟨fun i ↦ ⟨hnewData.1 (.inr i),holdData.1 (.inr i)⟩,
        fun i x h ↦ h.elim (hnewData.2 i x) (holdData.2 i x)⟩
    have hdist : (fun i k ↦ dist (whereAt i).toPoint (whereAt k).toPoint) =
        centerDistance q hq n input.anchor j := by
      funext i k
      change dist (whereAt i).toPoint (whereAt k).toPoint = ((latticeSeparation (whereAt i) (whereAt k) : ℕ) : ℝ)
      simp only [whereAt,tileCenter_dist_eq,tileSeparation_eq]
    dsimp only at hchange
    rw [hdist] at hchange
    let changed := inside.filter fun x ↦ dist center.toPoint x.toPoint ≤
      W*L + proximity q hq n j s + 2 * mesh q hq n j +
        alpha q hq n j * proximity q hq n j s
    have hout (x : Vertex) (hx : x ∉ changed) :
        (sample new).field input.exterior x = (sample old).field input.exterior x :=
      hchange.1 x hx
    have hact (x : Vertex) (hx : x ∉ changed) :
        x ∈ (sample new).active ↔ x ∈ (sample old).active :=
      hchange.2 x hx
    refine ⟨⟨hcountNew,hcountOld⟩,hwireNew,hwireOld,changed,?_,hout,hact⟩
    intro x hx
    refine ((Finset.mem_filter.mp hx).2).trans ?_
    have hh := chosenResampling_activity_halo_le hstart hs hM
    dsimp [radius]
    linarith only [hh]

/-- A large mark of a potential center is a test of its two actual local
seed coordinates. Its block probability is the finite-exposure bound,
with no nomination or physical configuration conditioned on the event. -/
theorem chosenLargeMark_localSeed {q : ℝ} {hq : 0 < q ∧ q < 1}
    {n : ℕ → ℕ} {j : ℕ} (input : EnergyInput q hq n j) (center : Vertex)
    {W s : ℝ} (hW : 0 ≤ W) (hs : 0 ≤ s) (hm : 1 ≤ moderate q hq n j)
    (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1) :
    let M := moderate q hq n j
    let R := W * blockSide q hq n j s
    let localSeed := chosenTrialSeed input center R
    let LSeeds := (k : {k // localSeed k}) → ResamplingCoordinate.value input.tile k.val
    let split := MeasurableEquiv.piEquivPiSubtypeProd (ResamplingCoordinate.value input.tile) localSeed
    let decode := readResamplingSample input.exterior ∘ resamplingSampleEquiv input.tile ∘ split.symm
    let Z := chosenCentersInBox q hq n j input.anchor center R
    let event : Set (ExposureOutcome (Center q hq n j) input.sites) := {o |
      ∃ i ∈ Z, s < o.2.2 (.inl i) ∧ Real.log M / 40 < o.2.2 (.inr i)}
    MeasurableSet event ∧ ∃ bad : Set LSeeds,
      MeasurableSet bad ∧
      (Measure.pi fun k : {k // localSeed k} ↦
        resamplingCoordinateLaw input.tile q hq input.mass input.exterior hcap k.val) bad ≤
        ENNReal.ofReal ((2 * W + 5)^2 * M^(-88 : ℝ)) ∧
      ∀ p, decode p ∈ event ↔ p.1 ∈ bad := by
  classical
  intro M R localSeed LSeeds split decode Z event
  let E (k : Center q hq n j ⊕ Center q hq n j) :
      ResamplingCoordinate (Center q hq n j) input.sites := .inr (.inr k)
  have hloc (i : Z) : localSeed (E (.inl i.val)) ∧ localSeed (E (.inr i.val)) := by
    have h := (Finset.mem_filter.mp i.property).2
    exact ⟨h,h⟩
  let left (i : Z) : {k // localSeed k} := ⟨E (.inl i.val),(hloc i).1⟩
  let right (i : Z) : {k // localSeed k} := ⟨E (.inr i.val),(hloc i).2⟩
  let bad : Set LSeeds := {p | ∃ i : Z, s < p (left i) ∧ Real.log M / 40 < p (right i)}
  have hbad : MeasurableSet bad := by
    rw [show bad = ⋃ i : Z, {p : LSeeds | s < p (left i) ∧ Real.log M / 40 < p (right i)} by
      ext p
      simp [bad]]
    apply MeasurableSet.iUnion
    intro i
    let readLeft : LSeeds → ℝ := fun p ↦ p (left i)
    let readRight : LSeeds → ℝ := fun p ↦ p (right i)
    have hl : Measurable readLeft := measurable_pi_apply (left i)
    have hr : Measurable readRight := measurable_pi_apply (right i)
    change MeasurableSet (readLeft ⁻¹' Set.Ioi s ∩ readRight ⁻¹' Set.Ioi (Real.log M / 40))
    exact (measurableSet_Ioi.preimage hl).inter (measurableSet_Ioi.preimage hr)
  have hevent : MeasurableSet event := by
    rw [show event = ⋃ i : Z, {o : ExposureOutcome (Center q hq n j) input.sites |
        s < o.2.2 (.inl i.val) ∧ Real.log M / 40 < o.2.2 (.inr i.val)} by
      ext o
      simp only [event, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨i,hi,h⟩ ↦ ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ ↦ ⟨i.val,i.property,h⟩⟩]
    let readClock : ExposureOutcome (Center q hq n j) input.sites →
        (Center q hq n j ⊕ Center q hq n j → ℝ) := fun o ↦ o.2.2
    have hread : Measurable readClock := measurable_snd.comp measurable_snd
    apply MeasurableSet.iUnion
    intro i
    change MeasurableSet ((Function.eval (.inl i.val) ∘ readClock) ⁻¹' Set.Ioi s ∩
      (Function.eval (.inr i.val) ∘ readClock) ⁻¹' Set.Ioi (Real.log M / 40))
    exact ((measurableSet_Ioi (a := s)).preimage ((measurable_pi_apply (.inl i.val)).comp hread)).inter
      ((measurableSet_Ioi (a := Real.log M / 40)).preimage ((measurable_pi_apply (.inr i.val)).comp hread))
  have hclock (p) (k : Center q hq n j ⊕ Center q hq n j) (hk : localSeed (E k)) :
      (decode p).2.2 k = p.1 ⟨E k,hk⟩ := by
    change (Equiv.piEquivPiSubtypeProd localSeed (ResamplingCoordinate.value input.tile)).symm p (E k) = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left hk]
  have heq (p) : decode p ∈ event ↔ p.1 ∈ bad := by
    change (∃ i ∈ Z, s < (decode p).2.2 (.inl i) ∧ Real.log M / 40 < (decode p).2.2 (.inr i)) ↔
      (∃ i : Z, s < p.1 (left i) ∧ Real.log M / 40 < p.1 (right i))
    constructor
    · rintro ⟨i,hi,hs',hz'⟩
      let ii : Z := ⟨i,hi⟩
      exact ⟨ii, by rwa [← hclock p (.inl i) (hloc ii).1],
        by rwa [← hclock p (.inr i) (hloc ii).2]⟩
    · rintro ⟨i,hi,hz⟩
      exact ⟨i.val,i.property, by rwa [hclock p (.inl i.val) (hloc i).1],
        by rwa [hclock p (.inr i.val) (hloc i).2]⟩
  refine ⟨hevent,bad,hbad,?_,heq⟩
  let μ := resamplingCoordinateLaw (sites := input.sites) input.tile q hq input.mass input.exterior hcap
  let localLaw := Measure.pi fun k : {k // localSeed k} ↦ μ k.val
  let outsideLaw := Measure.pi fun k : {k // ¬localSeed k} ↦ μ k.val
  have hdecode : Measurable decode := (measurable_readResamplingSample input.exterior).comp
    ((resamplingSampleEquiv input.tile).measurable.comp split.symm.measurable)
  have hmap := exposureLaw_from_resamplingBlocks input.sites input.tile q hq input.mass input.exterior
    hcap localSeed
  have hE : decode ⁻¹' event = bad ×ˢ Set.univ := by
    ext p
    simpa using heq p
  have he : finiteExposureLaw input.sites input.exterior input.tile q hq input.mass
      (fun a ↦ hcap (fill input.sites input.exterior a)) event = localLaw bad := by
    rw [← hmap, Measure.map_apply hdecode hevent, hE, Measure.prod_prod, measure_univ, mul_one]
  rw [← he]
  exact chosenCentersInBox_potential_mark_le input center hW hs hm hcap

end Lorentz.Transport
