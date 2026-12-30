module

public import Lorentz.ExposureClock
public import Lorentz.NominationSquare
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

instance nominationMeasurableSpace : MeasurableSpace (Option Vertex) := ⊤
instance nominationMeasurableSingleton : MeasurableSingletonClass (Option Vertex) :=
  ⟨fun _ ↦ trivial⟩

/-- A finite physical filling together with independent hidden nominations
conditional on that filling, and independent lifetime and auxiliary clocks. -/
abbrev ExposureOutcome (ι : Type*) (sites : Finset Vertex) :=
  (sites → Pairing) × ((ι → Option Vertex) × (ι ⊕ ι → ℝ))

noncomputable def clockLaw (ι : Type*) [Fintype ι] : Measure (ι ⊕ ι → ℝ) :=
  Measure.pi fun k ↦ expMeasure (exposureClockRate k)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (clockLaw ι) := by
  unfold clockLaw
  let _ : ∀ k : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (by cases k <;> norm_num [exposureClockRate])
  infer_instance

noncomputable def nominationsLaw {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1) :
    Measure (ι → Option Vertex) :=
  Measure.pi fun i ↦ ((tile i).law q c ω (hcap i)).toMeasure

instance {ι : Type*} [Fintype ι] (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞)
    (ω : Config) (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1) :
    IsProbabilityMeasure (nominationsLaw tile q c ω hcap) := by
  unfold nominationsLaw
  infer_instance

theorem nominationsLaw_singleton {ι : Type*} [Fintype ι] (tile : ι → NominationTile)
    (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1)
    (nom : ι → Option Vertex) :
    nominationsLaw tile q c ω hcap {nom} = ∏ i, (tile i).mass q c ω (nom i) := by
  rw [nominationsLaw, Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), NominationTile.law_apply]

/-- The finite exposure law with a fixed exterior. All candidate tiles can
sample a nomination. The clocks determine which sampled nominations the
exposure reads, and unused coordinates can be integrated out. -/
noncomputable def finiteExposureLaw {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    Measure (ExposureOutcome ι sites) :=
  (Measure.pi fun _ : sites ↦ pairingLaw q hq).bind fun x ↦
    (Measure.dirac x).prod
      ((nominationsLaw tile q c (fill sites exterior x) (hcap x)).prod (clockLaw ι))

theorem finiteExposureLaw_physical_marginal {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    (finiteExposureLaw sites exterior tile q hq c hcap).map Prod.fst =
      (iidLaw q hq).map sites.restrict := by
  rw [iidLaw, Measure.infinitePi_map_restrict, finiteExposureLaw]
  have hf : Measurable (fun x : sites → Pairing ↦
      (Measure.dirac x).prod
        ((nominationsLaw tile q c (fill sites exterior x) (hcap x)).prod (clockLaw ι))) :=
    measurable_of_finite _
  rw [Measure.map_bind hf.aemeasurable measurable_fst.aemeasurable]
  simp [Measure.map_fst_prod, Measure.bind_dirac]

theorem finiteExposureLaw_atom_clock {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (x : sites → Pairing) (nom : ι → Option Vertex) (C : Set (ι ⊕ ι → ℝ))
    (hC : MeasurableSet C) :
    finiteExposureLaw sites exterior tile q hq c hcap ({x} ×ˢ ({nom} ×ˢ C)) =
      iidLaw q hq (patternCylinder sites (fill sites exterior x)) *
        (∏ i, (tile i).mass q c (fill sites exterior x) (nom i)) * clockLaw ι C := by
  classical
  let μ := Measure.pi fun _ : sites ↦ pairingLaw q hq
  have hμ : μ {x} = iidLaw q hq (patternCylinder sites (fill sites exterior x)) := by
    have hset : (fun (ω : Config) (i : sites) ↦ ω i) ⁻¹' {x} = patternCylinder sites (fill sites exterior x) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, patternCylinder, Set.mem_pi]
      constructor
      · intro he y hy
        have hy' : y ∈ sites := hy
        exact (congrFun he ⟨y, hy'⟩).trans (by simp [fill, hy'])
      · intro h
        funext y
        simpa [fill, y.property] using h y y.property
    have hm : Measurable (fun (ω : Config) (i : sites) ↦ ω i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i : Vertex)
    rw [← hset, ← Measure.map_apply hm (measurableSet_singleton _)]
    change μ {x} = ((iidLaw q hq).map sites.restrict) {x}
    rw [iidLaw, Measure.infinitePi_map_restrict]
  rw [finiteExposureLaw, Measure.bind_apply
    ((measurableSet_singleton x).prod ((measurableSet_singleton nom).prod hC))
    (measurable_of_finite _).aemeasurable, ← hμ]
  simp_rw [Measure.prod_prod, nominationsLaw_singleton]
  let mass := (∏ i, (tile i).mass q c (fill sites exterior x) (nom i)) * clockLaw ι C
  have hfun : (fun y : sites → Pairing ↦
      Measure.dirac y {x} * ((∏ i, (tile i).mass q c (fill sites exterior y) (nom i)) *
        clockLaw ι C)) = ({x} : Set (sites → Pairing)).indicator (fun _ ↦ mass) := by
    funext y
    by_cases h : y = x
    · subst y
      simp [mass]
    · simp [h, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hfun, lintegral_indicator_const (measurableSet_singleton x)]
  dsimp [mass, μ]
  ac_rfl

/-- The coordinates not yet revealed when an observation is made. -/
def ClockObservation.free {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    ι ⊕ ι → Prop
  | .inl i => i ∈ O.alive
  | .inr i => i ∈ O.active

def ClockObservation.freeEquiv {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    {k : ι ⊕ ι // O.free k} ≃ O.Coordinate where
  toFun := fun ⟨k, hk⟩ ↦ match k with
    | .inl i => .inl ⟨i, hk⟩
    | .inr i => .inr ⟨i, hk⟩
  invFun := fun k ↦ match k with
    | .inl i => ⟨.inl i, i.property⟩
    | .inr i => ⟨.inr i, i.property⟩
  left_inv := fun ⟨k, _⟩ ↦ by cases k <;> rfl
  right_inv := fun k ↦ by cases k <;> rfl

noncomputable instance {ι : Type*} {D : ClockTest ι} (O : ClockObservation D) :
    Fintype {k : ι ⊕ ι // O.free k} :=
  Fintype.ofEquiv O.Coordinate O.freeEquiv.symm

/-- The unconditioned clock law factors into its unrevealed coordinates
and its revealed coordinates for a fixed observation mask. -/
theorem clockLaw_split {ι : Type*} [Fintype ι] (free : ι ⊕ ι → Prop) [DecidablePred free] :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ⊕ ι ↦ ℝ) free)
      (clockLaw ι)
      ((Measure.pi fun i : {k // free k} ↦ expMeasure (exposureClockRate i.val)).prod
        (Measure.pi fun i : {k // ¬free k} ↦ expMeasure (exposureClockRate i.val))) := by
  let _ : ∀ k : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (by cases k <;> norm_num [exposureClockRate])
  exact measurePreserving_piEquivPiSubtypeProd (fun k ↦ expMeasure (exposureClockRate k)) free

/-- The free-coordinate factor of the full clock law reindexes to the prior
used in the rectangular conditioning calculation. -/
theorem ClockObservation.prior_eq_reindexed {ι : Type*} {D : ClockTest ι}
    (O : ClockObservation D) :
    (Measure.pi fun i : {k : ι ⊕ ι // O.free k} ↦ expMeasure (exposureClockRate i.val)).map
      (MeasurableEquiv.piCongrLeft (fun _ : O.Coordinate ↦ ℝ) O.freeEquiv) = O.prior := by
  classical
  let _ : ∀ k : O.Coordinate, IsProbabilityMeasure (expMeasure (O.rate k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (by cases k <;> norm_num [ClockObservation.rate])
  have hrate (i : {k : ι ⊕ ι // O.free k}) :
      exposureClockRate i.val = O.rate (O.freeEquiv i) := by
    rcases i with ⟨i, _⟩
    cases i <;> rfl
  simp_rw [hrate]
  exact Measure.pi_map_piCongrLeft O.freeEquiv (fun k ↦ expMeasure (O.rate k))

/-- The finite law with the source's four-window nomination rule. The
choice-count proof provides the mass cap used to construct every tile kernel. -/
noncomputable def squareExposureLaw {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (exterior : Config) (squareTile : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (b : ℕ) (η C : ℝ)
    (hη : 0 ≤ η) (hcap : ∀ i, (cap i : ℝ) ≤ C * κ q hq b)
    (hsmall : (4 * C ^ 2) * η ≤ 1 / 2) :
    Measure (ExposureOutcome ι sites) :=
  finiteExposureLaw sites exterior (fun i ↦ (squareTile i).nominationTile (cap i))
    q hq (nominationConstant q hq b η) (fun x i ↦
      ((squareTile i).nomination_mass_cap (cap i) q hq b η C (fill sites exterior x)
        hη (hcap i) hsmall).trans ENNReal.half_le_self)

end Lorentz.Exposure
