import LorentzMirror.Affine.PhysicalProjectedTrace
import LorentzMirror.Moments.ReportCovarianceAverage
import LorentzMirror.Moments.FullBoxCovarianceScale

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section
set_option maxHeartbeats 1200000

/-- The selected projection uses the actual complete-line mean at each
mark's retained physical cell, or has an empty physical core. -/
def IsFullBoxTraceProjection {d B : ℕ} [NeZero B] {V : CutVolume d}
    {ω : Environment d} (mark : Site d → Bool) (anchor : Site d)
    (real : Finset (Site d)) (core : Finset (Site d))
    (P : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ)) : Prop :=
  core = ∅ ∨ ∃ (X : PhysicalCellMeans V ω mark B real) (_ : X.core = core)
    (cell : V.Interior ω X.core → real),
    (∀ i, X.corner i = scaledCellCorner anchor B i.val) ∧
      (∀ x, x.val.val ∈ cellSites (X.corner (cell x)) B) ∧
      HEq (markedCellProjection X cell) P

open Homogenization

/-- Conditional trace of a fixed projected physical charge, over one
positive-mass unsigned fibre. -/
def projectedTraceOnFibre {d : ℕ} (V : CutVolume d) (core : Finset (Site d))
    (a : VolumeFairProfile V) (R : V.Orientation (profileEnvironment V.sites a.1) core)
    (P : (V.Interior (profileEnvironment V.sites a.1) core → ℝ) →ₗ[ℝ]
      (V.Interior (profileEnvironment V.sites a.1) core → ℝ)) (p : ℝ) (axis : Fin d) : ℝ :=
  let ω := profileEnvironment V.sites a.1
  ∫ u, dualEnergy (V.directed ω core R) (V.reachesGround ω core R)
    (unsignedProjectedCharge V core a R P p axis u)
    ∂cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))

/-- The common mean projection and the estimates needed on its unsigned
physical atom. The projected trace remains inside the conditional law. -/
structure FullBoxTraceCertificate {d B : ℕ} [NeZero B] (V : CutVolume d)
    (a : VolumeFairProfile V) (mark : Site d → Bool) (anchor : Site d)
    (real core : Finset (Site d))
    (R : V.Orientation (profileEnvironment V.sites a.1) core)
    (p : ℝ) (axis : Fin d) (A H C : ℝ) where
  project : (V.Interior (profileEnvironment V.sites a.1) core → ℝ) →ₗ[ℝ]
    (V.Interior (profileEnvironment V.sites a.1) core → ℝ)
  physical : IsFullBoxTraceProjection (B := B) mark anchor real core project
  deviation : ∀ t, (∑ x, (t x - project t x)^2) ≤ A * (V.directed _ core R).energy t
  mean : ∀ t x, (project t x)^2 ≤ H * (V.directed _ core R).energy t
  covariance : ∀ w : V.Arrow (profileEnvironment V.sites a.1) core R → ℝ,
    (∫ u, (∑ e, w e * unsignedReferenceSign V core a R u e)^2
      ∂cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))) ≤
      C * ∑ e, (w e)^2
  trace : projectedTraceOnFibre V core a R project p axis ≤
    C * H * ∑ e, (p * V.displacement _ core R axis e)^2

/-- The original full-box core has an unsigned-fibre projected trace
bound with the same physical covariance and grounded cell means as the
four-term residual inequality. An empty core uses the zero projection. -/
theorem fullBox_projectedTrace_atom
    (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p : ℝ) (L K M : ℕ) (slope : ℝ)
    (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (axis : Fin (n+3))
    (cut : CutSample (cellSites anchor (B*b^top)))
    (a : VolumeFairProfile (sampleVolume (cellSites anchor (B*b^top)) cut))
    (ha : RealizedBlank (sampleVolume (cellSites anchor (B*b^top)) cut) a) :
    let V := sampleVolume (cellSites anchor (B*b^top)) cut
    let core := fullBoxMomentCoreRule (B := B) (b := b) (top := top) anchor (by omega : 0 < b) L K M slope cut
      (fairProfileFlags V a) (observedActiveBits V a)
    let ω := profileEnvironment V.sites a.1
    let base := sampledCellBase V.sites anchor B L K M slope true (a.1,cut)
    let real := physicalTileFrontier b top base {0} top
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) L slope).1
    let Q := (projectedCellCosts (n+3) L slope).2
    let H := projectedCellFactor n b * ((10*Q+20)/face)
    let C := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A)
    η < 1 → 0 < face → 16 * projectedCellFactor n b * (10*Q+20) ≤ face →
    fairProfileLaw V.sites V.cuts p (unsignedFibre V core a) ≠ 0 →
    ∀ R : V.Orientation ω core,
    Nonempty (FullBoxTraceCertificate (B := B) V a (sampleMark a.1) anchor real core R p axis A H C) := by
  intro V core ω base real face η A Q H C hη hface hbudget hpos
  let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))
  let mark := sampleMark a.1
  have hA : 0 ≤ A := by dsimp [A,projectedCellCosts]; positivity
  have hC : 0 ≤ C := by dsimp [C,A,projectedCellCosts]; positivity
  have hH : 0 ≤ H := by dsimp [H,Q,projectedCellCosts,projectedCellFactor]; positivity
  by_cases hroot : physicalTileGood b base top 0
  · let transverse := transverseAxis (show 2 ≤ n+3 by omega)
    have hne := transverseAxis_ne (show 2 ≤ n+3 by omega)
    let X := momentCellMeans (ω := ω) (mark := mark) anchor (by omega : 0 < b) L K M slope
      hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hc : X.core = core := by
      symm
      refine (fullBoxMomentCoreRule_observed anchor (by omega : 0 < b) L K M slope cut a).trans ?_
      unfold PhysicalCellMeans.core
      congr 1
      exact (momentCellMeans_corners anchor (by omega : 0 < b)
        L K M slope hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot).symm
    have hexpand : X.Expands slope := momentCellMeans_expands anchor (by omega : 0 < b)
      L K M slope hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hloss : X.HasFaceLoss (K * B^((n+3)-2)) := momentCellMeans_hasFaceLoss anchor (by omega : 0 < b)
      L K M slope hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hv : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ ({0} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner X.origin B x) B := fun z hz => fullBox_cell_cover anchor z hz
    let ghost : Site (n+3) := fun j => if j = axis then 1 else 0
    have hghost : axisStep 0 ghost axis := by
      refine ⟨by simp [ghost],fun j hj => ?_⟩
      simp [ghost,hj]
    have hmark : ∀ x : V.sites, x.val ∈ X.core → fairProfileFlags V a x = true := by
      intro x hx
      rw [hc] at hx
      exact fullBoxMomentCoreRule_isMarked anchor (by omega : 0 < b) L K M slope cut _ _ x hx
    have hp' : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0 := by rwa [hc]
    have hslopePos : 0 < slope := (by positivity : 0 ≤ 2 * ((n+3 : ℕ) : ℝ)).trans_lt hs
    let goal (k : Finset (Site (n+3))) :=
      ∀ R : V.Orientation ω k,
        Nonempty (FullBoxTraceCertificate (B := B) V a mark anchor real k R p axis A H C)
    change goal core
    rw [← hc]
    intro R
    obtain ⟨cell,loc,hd,hm,hcov,ht⟩ :=
      physical_markedCell_projectedTrace b n top hb base 0 ghost axis hroot hghost a X hv
        (face : ℝ) (by exact_mod_cast hface)
        (fun u v i _ => by exact_mod_cast X.sharedPorts_of_faceLoss hloss u v i)
        (fun u v _ => by exact_mod_cast X.outerPorts_of_faceLoss hloss u v.1)
        R hslopePos hexpand p hmark hp' axis hη hbudget
    exact ⟨⟨markedCellProjection X cell,Or.inr ⟨X,rfl,cell,fun _ => rfl,loc,HEq.rfl⟩,hd,hm,hcov,ht⟩⟩
  · have hc : core = ∅ := fullBoxMomentCoreRule_badTop anchor (by omega : 0 < b) L K M slope cut a hroot
    have : IsEmpty (V.Interior ω core) := ⟨fun x => by simpa [hc] using interior_site_mem_core x⟩
    intro R
    let G := V.directed ω core R
    let P : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ) := 0
    have hm (t : V.Interior ω core → ℝ) (x : V.Interior ω core) :
        (P t x)^2 ≤ H * G.energy t := isEmptyElim x
    have hmark (x : V.sites) (hx : x.val ∈ core) : fairProfileFlags V a x = true := by
      simp [hc] at hx
    have hcov (w : V.Arrow ω core R → ℝ) :
        (∫ x, (∑ e, w e * unsignedReferenceSign V core a R x e)^2 ∂μ) ≤ C * ∑ e, (w e)^2 := by
      have hx := actual_unsigned_first_split V core a p R w hmark hpos
      have hz (w' : V.Arrow ω core R → ℝ) : commonDual V core a R w' = 0 := by
        unfold commonDual dualEnergy
        have he (t : V.Interior ω core → ℝ) :
            zeroExtend (T := V.Terminal) t = fun _ => 0 := by
          funext x
          cases x with
          | inl i => exact isEmptyElim i
          | inr => rfl
        simp [energy,energyPair,gradient,he]
      simp only [hz, integral_zero, add_zero] at hx
      exact hx.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by dsimp [C]; nlinarith only [hA]))
    exact ⟨⟨P,Or.inl hc,fun t => by simpa using mul_nonneg hA (G.energy_nonneg t),hm,hcov,
      unsigned_projected_trace_le V core a R P p axis C H hC hH hm hcov⟩⟩


/-- The selected physical core of the representative unsigned atom. -/
abbrev selectedTraceCore {d : ℕ} (V : CutVolume d)
    (select : BoxFlags V → BoxBits V → Finset (Site d)) (a : VolumeFairProfile V) :=
  select (fairProfileFlags V a) (observedActiveBits V a)

/-- A reference projection for each actual finite unsigned fibre. -/
abbrev MarkedTraceProjection {d : ℕ} (sites : Finset (Site d))
    (select : ∀ cut : CutSample sites, BoxFlags (sampleVolume sites cut) →
      BoxBits (sampleVolume sites cut) → Finset (Site d)) :=
  ∀ (cut : CutSample sites) (a : VolumeFairProfile (sampleVolume sites cut)),
    let V := sampleVolume sites cut
    let J := V.Interior (profileEnvironment V.sites a.1) (selectedTraceCore V (select cut) a)
    (J → ℝ) →ₗ[ℝ] (J → ℝ)

/-- The representatives in a projection family use the physical
retained-cell means on every genuine positive-mass unsigned atom. -/
def PhysicalFullBoxProjection {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
    {select : ∀ cut : CutSample sites, BoxFlags (sampleVolume sites cut) →
      BoxBits (sampleVolume sites cut) → Finset (Site d)}
    (anchor : Site d) (b top L K M : ℕ) (slope p : ℝ)
    (P : MarkedTraceProjection sites select) : Prop :=
  ∀ (cut : CutSample sites) (a : VolumeFairProfile (sampleVolume sites cut)),
    let V := sampleVolume sites cut
    let core := selectedTraceCore V (select cut) a
    let base := sampledCellBase V.sites anchor B L K M slope true (a.1,cut)
    RealizedBlank V a →
    fairProfileLaw V.sites V.cuts p (unsignedFibre V core a) ≠ 0 →
    IsFullBoxTraceProjection (B := B) (sampleMark a.1) anchor
      (physicalTileFrontier b top base {0} top) core (P cut a)

/-- Reference increments in the physical direction of the atom's
representative. Their squared sum does not depend on its signs. -/
def traceReferenceSquare {d : ℕ} (V : CutVolume d) (select : BoxFlags V → BoxBits V → Finset (Site d))
    (p : ℝ) (axis : Fin d) (a : VolumeFairProfile V) : ℝ :=
  let ω := profileEnvironment V.sites a.1
  let k := selectedTraceCore V select a
  let R := V.orientationFromSigns ω k (V.pathSignsOfHalfSigns ω a.2)
  ∑ e : V.Arrow ω k R, (p * V.displacement ω k R axis e)^2

/-- Conditional trace from the original fair-profile law, then averaged
against that very law and normalized by the original `pV`. -/
def markedProjectedTraceCost {d : ℕ} {sites : Finset (Site d)}
    {select : ∀ cut : CutSample sites, BoxFlags (sampleVolume sites cut) →
      BoxBits (sampleVolume sites cut) → Finset (Site d)}
    (P : MarkedTraceProjection sites select) (p : ℝ) (rate : I) (axis : Fin d) : ℝ :=
  (∫ cut : CutSample sites, ∫ a,
    let V := sampleVolume sites cut
    let k := selectedTraceCore V (select cut) a
    let ω := profileEnvironment V.sites a.1
    let R := V.orientationFromSigns ω k (V.pathSignsOfHalfSigns ω a.2)
    projectedTraceOnFibre V k a R (P cut a) p axis
    ∂fairProfileLaw (sampleVolume sites cut).sites (sampleVolume sites cut).cuts p
    ∂cutLaw sites rate) / (p * sites.card)

/-- The full-box projected trace is bounded after averaging the
conditional trace over the original unsigned atoms. The same family
of reference projections works at every cut rate. -/
theorem exists_fullBox_projectedTrace_le (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p : ℝ) (hp : 0 < p) (L K M : ℕ) (slope : ℝ)
    (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope) (axis : Fin (n+3)) :
    let sites := cellSites anchor (B*b^top)
    let select := fullBoxMomentCoreRule (B := B) (top := top) anchor (by omega : 0 < b) L K M slope
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) L slope).1
    let Q := (projectedCellCosts (n+3) L slope).2
    let H := projectedCellFactor n b * ((10*Q+20)/face)
    let C := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A)
    η < 1 → 0 < face → 16 * projectedCellFactor n b * (10*Q+20) ≤ face →
    ∃ P : MarkedTraceProjection sites select,
      PhysicalFullBoxProjection (B := B) anchor b top L K M slope p P ∧ ∀ rate : I,
      markedProjectedTraceCost P p rate axis ≤ C * H *
        ((∫ cut : CutSample sites, ∫ a, traceReferenceSquare (sampleVolume sites cut) (select cut) p axis a
          ∂fairProfileLaw (sampleVolume sites cut).sites (sampleVolume sites cut).cuts p
          ∂cutLaw sites rate) / (p * sites.card)) := by
  intro sites select face η A Q H C hη hface hbudget
  let valid (cut : CutSample sites) (a : VolumeFairProfile (sampleVolume sites cut)) :=
    RealizedBlank (sampleVolume sites cut) a
  let pos (cut : CutSample sites) (a : VolumeFairProfile (sampleVolume sites cut)) :=
    let V := sampleVolume sites cut
    fairProfileLaw V.sites V.cuts p (unsignedFibre V (selectedTraceCore V (select cut) a) a) ≠ 0
  let orientation (cut : CutSample sites) (a : VolumeFairProfile (sampleVolume sites cut)) :=
    let V := sampleVolume sites cut
    let ω := profileEnvironment V.sites a.1
    V.orientationFromSigns ω (selectedTraceCore V (select cut) a) (V.pathSignsOfHalfSigns ω a.2)
  have cert (cut : CutSample sites) (a : VolumeFairProfile (sampleVolume sites cut))
      (ha : valid cut a) (hz : pos cut a) :=
    fullBox_projectedTrace_atom n B b top hb anchor p L K M slope hK hs axis cut a ha
      hη hface hbudget hz (orientation cut a)
  let P : MarkedTraceProjection sites select := fun cut a =>
    if ha : valid cut a then if hz : pos cut a then (Classical.choice (cert cut a ha hz)).project else 0 else 0
  refine ⟨P,?_,fun rate => ?_⟩
  · intro cut a V core base ha hz
    have he : P cut a = (Classical.choice (cert cut a ha hz)).project := by
      simp only [P, dite_eq_left (show valid cut a from ha), dite_eq_left (show pos cut a from hz)]
    rw [he]
    exact (Classical.choice (cert cut a ha hz)).physical
  · unfold markedProjectedTraceCost
    rw [← mul_div_assoc, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hp.le (Nat.cast_nonneg _))
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro cut
    let V := sampleVolume sites cut
    let μ := fairProfileLaw V.sites V.cuts p
    let lhs (a : VolumeFairProfile V) :=
      projectedTraceOnFibre V (selectedTraceCore V (select cut) a) a (orientation cut a) (P cut a) p axis
    let rhs (a : VolumeFairProfile V) := traceReferenceSquare V (select cut) p axis a
    change (∫ a, lhs a ∂μ) ≤ (C*H) * ∫ a, rhs a ∂μ
    rw [← integral_const_mul]
    apply integral_mono_ae (μ := μ) Integrable.of_finite Integrable.of_finite
    filter_upwards [V.validMarkedProfile_ae p] with a ha
    change lhs a ≤ C*H*rhs a
    by_cases hz : pos cut a
    · simpa only [lhs, rhs, P, dite_eq_left (show valid cut a from ha), dite_eq_left hz, traceReferenceSquare] using
        (Classical.choice (cert cut a ha hz)).trace
    · have hzero : μ (unsignedFibre V (selectedTraceCore V (select cut) a) a) = 0 :=
        not_ne_iff.mp hz
      change (fairProfileLaw V.sites V.cuts p) (unsignedFibre V (selectedTraceCore V (select cut) a) a) = 0 at hzero
      unfold lhs projectedTraceOnFibre
      rw [cond_eq_zero_of_meas_eq_zero hzero, integral_zero_measure]
      apply mul_nonneg
      · dsimp [C,A,H,Q,projectedCellCosts,projectedCellFactor]
        positivity
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end LorentzMirror.Affine.Raw
