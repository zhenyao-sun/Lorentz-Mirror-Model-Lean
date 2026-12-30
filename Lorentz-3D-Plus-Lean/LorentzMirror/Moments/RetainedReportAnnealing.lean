import LorentzMirror.Moments.RetainedReportMoments
import LorentzMirror.Moments.RetainedStoppedPayoff
import LorentzMirror.Moments.JumpFootprint
import LorentzMirror.Escape.Retention.FairExposureAverage

namespace LorentzMirror.Moments

open MeasureTheory Retention Homogenization Filter
open scoped Classical BigOperators Topology unitInterval

variable {d : ℕ}

noncomputable section

variable (sites : Finset (Site d)) (p : ℝ) (rate : I)
  (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d))

abbrev MomentReport (c : CutSample sites) := Option (FiniteObservedGrid (sampleVolume sites c))

/-- The actual graph-report fibre under the frozen law after the cut
configuration has been sampled. -/
def momentReportFibre (c : CutSample sites) (b : MomentReport sites c) :
    Set (FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts) :=
  finiteObservedGrid (sampleVolume sites c) (selectCore c) ⁻¹' {b}

noncomputable def momentReportLaw (c : CutSample sites) :=
  fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p

/-- Every positive report has one physical frozen representative. This
choice is used consistently at every walk truncation. -/
def momentReportRepresentative (c : CutSample sites) (b : MomentReport sites c)
    (hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0) :
    FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts :=
  (CutVolume.exists_valid_retainedFairReport (sampleVolume sites c) p (selectCore c) b hb).choose

theorem momentReportRepresentative_valid (c : CutSample sites) (b : MomentReport sites c)
    (hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0) :
    validMarkedProfile (sampleVolume sites c) (momentReportRepresentative sites p selectCore c b hb) :=
  (CutVolume.exists_valid_retainedFairReport (sampleVolume sites c) p (selectCore c) b hb).choose_spec.1

theorem momentReportRepresentative_report (c : CutSample sites) (b : MomentReport sites c)
    (hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0) :
    finiteObservedGrid (sampleVolume sites c) (selectCore c)
      (momentReportRepresentative sites p selectCore c b hb) = b :=
  (CutVolume.exists_valid_retainedFairReport (sampleVolume sites c) p (selectCore c) b hb).choose_spec.2

/-- The stopped scalar physical walk payoff on a report of positive
mass, extended by zero on annulled reports. -/
def momentReportWalkPayoff (c : CutSample sites) (b : MomentReport sites c) (j : Fin d) (n : ℕ) : ℝ :=
  if hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0 then
    let V := sampleVolume sites c
    let u := momentReportRepresentative sites p selectCore c b hb
    let ω := profileEnvironment V.sites u.1
    let s := V.pathSignsOfHalfSigns ω u.2
    let core := selectCore c (fun i => (u.1 i).1) (observedActiveBits V u)
    let G := V.directed ω core (V.orientationFromSigns ω core s)
    let coord (z : V.Interior ω core ⊕ V.Terminal) :=
      (z.elim (fun x => realSite x.val.val) V.terminalPosition) j
    ∑ q : G.CompleteSourceTape n, G.sourceTapeWeight q.val *
      G.completedEndpointPower (41/20) coord q.val
  else 0

/-- Count the arrows of the exact same graph used by the conditional
completed walk. Null reports have zero count in the annealed sum. -/
def momentReportArrowCount (c : CutSample sites) (b : MomentReport sites c) : ℕ :=
  if hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0 then
    let V := sampleVolume sites c
    let u := momentReportRepresentative sites p selectCore c b hb
    let ω := profileEnvironment V.sites u.1
    let s := V.pathSignsOfHalfSigns ω u.2
    let core := selectCore c (fun i => (u.1 i).1) (observedActiveBits V u)
    Fintype.card (V.Arrow ω core (V.orientationFromSigns ω core s))
  else 0

/-- The actual cut and fair-report weights preserve the linear physical
arrow count used in the stopped-walk source estimate. -/
theorem momentReportArrowCount_annealed_le :
    (∑ c : CutSample sites, (cutLaw sites rate).real {c} *
      ∑ b : MomentReport sites c, (momentReportLaw sites p c).real
        (momentReportFibre sites selectCore c b) * momentReportArrowCount sites p selectCore c b) ≤
      4 * d * sites.card := by
  let K : ℝ := 4 * d * sites.card
  have hcard (c : CutSample sites) (b : MomentReport sites c) :
      (momentReportArrowCount sites p selectCore c b : ℝ) ≤ K := by
    unfold momentReportArrowCount
    split
    · rename_i hb
      let V := sampleVolume sites c
      let u := momentReportRepresentative sites p selectCore c b hb
      let ω := profileEnvironment V.sites u.1
      let s := V.pathSignsOfHalfSigns ω u.2
      let core := selectCore c (fun i => (u.1 i).1) (observedActiveBits V u)
      change (Fintype.card (V.Arrow ω core (V.orientationFromSigns ω core s)) : ℝ) ≤
        4 * d * V.sites.card
      exact_mod_cast V.arrow_count_le ω core (V.orientationFromSigns ω core s)
    · simpa only [Nat.cast_zero] using (show 0 ≤ K by positivity)
  have hreport (c : CutSample sites) :
      ∑ b : MomentReport sites c, (momentReportLaw sites p c).real
        (momentReportFibre sites selectCore c b) = 1 := by
    let V := sampleVolume sites c
    let f := finiteObservedGrid V (selectCore c)
    change ∑ b : MomentReport sites c, (fairProfileLaw V.sites V.cuts p).real (f ⁻¹' {b}) = 1
    rw [sum_measureReal_preimage_singleton Finset.univ (fun _ _ => MeasurableSet.of_discrete),
      Finset.coe_univ, Set.preimage_univ]
    simp [measureReal_def]
  have hcut : ∑ c : CutSample sites, (cutLaw sites rate).real {c} = 1 := by
    simpa using (sum_measureReal_singleton (μ := cutLaw sites rate) (Finset.univ : Finset (CutSample sites)))
  change _ ≤ K
  calc
    _ ≤ ∑ c : CutSample sites, (cutLaw sites rate).real {c} *
      ∑ b : MomentReport sites c, (momentReportLaw sites p c).real
        (momentReportFibre sites selectCore c b) * K := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcard c b) ENNReal.toReal_nonneg
    _ = _ := by simp [← Finset.sum_mul, hreport, hcut]

/-- Conditioning first on each actual cut and report gives the weights
used in the annealed completed walk. -/
def retainedReportWalkAverage (n : ℕ) : ℝ :=
  ∑ c : CutSample sites, (cutLaw sites rate).real {c} *
    ∑ b : MomentReport sites c, (momentReportLaw sites p c).real
      (momentReportFibre sites selectCore c b) *
      ∑ j : Fin d, momentReportWalkPayoff sites p selectCore c b j n

private def momentReportCoordinateAverage (c : CutSample sites) (b : MomentReport sites c) (j : Fin d) : ℝ :=
  if hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0 then
    let V := sampleVolume sites c
    let u := momentReportRepresentative sites p selectCore c b hb
    let B := V.exposureBoxOrientation (profileEnvironment V.sites u.1)
      (V.pathSignsOfHalfSigns (profileEnvironment V.sites u.1) u.2)
    let position (t : BoxTerminal V.sites V.cuts) := V.terminalPosition (V.retentionTerminalEquiv.symm t)
    ∫ v : FairProfile V.sites V.cuts, ∑ a : B.Entry,
      B.sourceTerminalPayoff (fun t => |position t j - position (B.entryTerminal a) j|^(41/20 : ℝ)) a v
      ∂ProbabilityTheory.cond (momentReportLaw sites p c) (momentReportFibre sites selectCore c b)
  else 0

variable
  (hmarked : ∀ (c : CutSample sites) (u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts)
    (x : (sampleVolume sites c).sites),
    x.val ∈ selectCore c (fun i => (u.1 i).1) (observedActiveBits (sampleVolume sites c) u) →
      (u.1 x).1 = true)

include hmarked in
private theorem momentReportWalkPayoff_tendsto (c : CutSample sites) (b : MomentReport sites c) (j : Fin d) :
    Tendsto (momentReportWalkPayoff sites p selectCore c b j) atTop
      (𝓝 (momentReportCoordinateAverage sites p selectCore c b j)) := by
  change Tendsto (fun n => momentReportWalkPayoff sites p selectCore c b j n) atTop _
  by_cases hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0
  · simp only [momentReportWalkPayoff, momentReportCoordinateAverage, dite_eq_left hb]
    let V := sampleVolume sites c
    let u := momentReportRepresentative sites p selectCore c b hb
    let ω := profileEnvironment V.sites u.1
    let s := V.pathSignsOfHalfSigns ω u.2
    let flags := fun i => (u.1 i).1
    let core := selectCore c flags (observedActiveBits V u)
    let B := V.exposureBoxOrientation ω s
    have hu := momentReportRepresentative_valid sites p selectCore c b hb
    have hp := momentReportRepresentative_report sites p selectCore c b hb
    have hblank (i : V.sites) (hi : flags i = false) : ω i.val = Matching.straight d := by
      simpa only [ω,profileEnvironment,i.property,dite_eq_left] using hu i hi
    have hF : momentReportFibre sites selectCore c b =
        B.endpointFibre flags (V.exposureKnown ω core) (V.exposure_feasible ω s core flags hblank) := by
      unfold momentReportFibre
      rw [← hp]
      exact V.retainedFairReport_fibre (selectCore c) u hu
    have hpos := hb
    rw [hF] at hpos
    let cost (a : B.Entry) (t : BoxTerminal V.sites V.cuts) :=
      |V.terminalPosition (V.retentionTerminalEquiv.symm t) j -
        V.terminalPosition (V.retentionTerminalEquiv.symm (B.entryTerminal a)) j|^(41/20 : ℝ)
    let target (F : Set (FairProfile V.sites V.cuts)) :=
      ∫ v : FairProfile V.sites V.cuts, ∑ a : B.Entry, B.sourceTerminalPayoff (cost a) a v
        ∂ProbabilityTheory.cond (momentReportLaw sites p c) F
    change Tendsto _ atTop (𝓝 (target (momentReportFibre sites selectCore c b)))
    rw [congrArg target hF]
    exact V.retainedFairPayoff_is_completedWalk_limit ω s core flags hblank (hmarked c u) p (41/20)
      (fun z => (z.elim (fun x => realSite x.val.val) V.terminalPosition) j) hpos
  · simp only [momentReportWalkPayoff, momentReportCoordinateAverage, dite_eq_right hb]
    exact tendsto_const_nhds

private theorem terminalMoment_cond_le_reportCoordinateAverage (c : CutSample sites) (b : MomentReport sites c) :
    (∫ u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts,
      (sampleVolume sites c).terminalMoment (profileEnvironment (sampleVolume sites c).sites u.1) (41/20)
      ∂ProbabilityTheory.cond (momentReportLaw sites p c) (momentReportFibre sites selectCore c b)) ≤
      (d : ℝ)^(1/40 : ℝ) * ∑ j : Fin d, momentReportCoordinateAverage sites p selectCore c b j := by
  by_cases hb : momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0
  · simp only [momentReportCoordinateAverage, dite_eq_left hb]
    let V := sampleVolume sites c
    let u := momentReportRepresentative sites p selectCore c b hb
    let ω := profileEnvironment V.sites u.1
    let s := V.pathSignsOfHalfSigns ω u.2
    let flags := fun i => (u.1 i).1
    let core := selectCore c flags (observedActiveBits V u)
    let B := V.exposureBoxOrientation ω s
    have hu := momentReportRepresentative_valid sites p selectCore c b hb
    have hp := momentReportRepresentative_report sites p selectCore c b hb
    have hblank (i : V.sites) (hi : flags i = false) : ω i.val = Matching.straight d := by
      simpa only [ω,profileEnvironment,i.property,dite_eq_left] using hu i hi
    have hF : momentReportFibre sites selectCore c b =
        B.endpointFibre flags (V.exposureKnown ω core) (V.exposure_feasible ω s core flags hblank) := by
      unfold momentReportFibre
      rw [← hp]
      exact V.retainedFairReport_fibre (selectCore c) u hu
    have hpos := hb
    rw [hF] at hpos
    let R (F : Set (FairProfile V.sites V.cuts)) : Prop :=
      (∫ v : FairProfile V.sites V.cuts,
        V.terminalMoment (profileEnvironment V.sites v.1) (41/20)
        ∂ProbabilityTheory.cond (momentReportLaw sites p c) F) ≤
        (d : ℝ)^(1/40 : ℝ) * ∑ j : Fin d, ∫ v, ∑ a : B.Entry,
          B.sourceTerminalPayoff
            (fun t => |V.terminalPosition (V.retentionTerminalEquiv.symm t) j -
              V.terminalPosition (V.retentionTerminalEquiv.symm (B.entryTerminal a)) j|^(41/20 : ℝ)) a v
          ∂ProbabilityTheory.cond (momentReportLaw sites p c) F
    change R (momentReportFibre sites selectCore c b)
    apply (congrArg R hF).mpr
    have h := V.fairFibre_terminalMoment_le_coordinatePayoffs ω s core p (41/20)
      (by norm_num) flags (V.exposureKnown ω core) (V.exposure_feasible ω s core flags hblank) hpos
    norm_num at h ⊢
    exact h
  · have hz : momentReportLaw sites p c (momentReportFibre sites selectCore c b) = 0 := not_ne_iff.mp hb
    simp [momentReportCoordinateAverage, hb, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hz]

include hmarked in
/-- Pass the cutoff-independent bound on the actual annealed scalar
completed walk to the original finite Euclidean endpoint moment. -/
theorem expectedTerminalMoment_le_of_retainedReportWalkAverage (L : ℝ)
    (hL : ∀ n, retainedReportWalkAverage sites p rate selectCore n ≤ L) :
    expectedTerminalMoment sites (41/20) p rate ≤ (d : ℝ)^(1/40 : ℝ) * L := by
  let A (c : CutSample sites) (b : MomentReport sites c) :=
    (momentReportLaw sites p c).real (momentReportFibre sites selectCore c b)
  let C (c : CutSample sites) := (cutLaw sites rate).real {c}
  let U (c : CutSample sites) (b : MomentReport sites c) :=
    ∑ j : Fin d, momentReportCoordinateAverage sites p selectCore c b j
  have hlim : Tendsto (retainedReportWalkAverage sites p rate selectCore) atTop
      (𝓝 (∑ c, C c * ∑ b, A c b * U c b)) := by
    unfold retainedReportWalkAverage
    apply tendsto_finsetSum
    intro c _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro b _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    exact momentReportWalkPayoff_tendsto sites p selectCore hmarked c b j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_tendsto' hlim hL)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [expectedTerminalMoment_eq_retainedReportAverage sites (41/20) p rate selectCore]
  let Q (c : CutSample sites) (b : MomentReport sites c) :=
    ∫ u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts,
      (sampleVolume sites c).terminalMoment (profileEnvironment (sampleVolume sites c).sites u.1) (41/20)
      ∂ProbabilityTheory.cond (momentReportLaw sites p c) (momentReportFibre sites selectCore c b)
  let Z (c : CutSample sites) := ∑ b : MomentReport sites c, A c b * Q c b
  let K := (d : ℝ)^(1/40 : ℝ)
  change (∫ c, Z c ∂cutLaw sites rate) ≤ K * ∑ c, C c * ∑ b, A c b * U c b
  have hi : Integrable Z (cutLaw sites rate) :=
    (SimpleFunc.ofFinite Z).integrable_of_isFiniteMeasure
  rw [integral_fintype hi, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  change C c * Z c ≤ K * (C c * ∑ b, A c b * U c b)
  calc
    _ ≤ C c * ∑ b : MomentReport sites c, A c b * (K * U c b) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left
        (terminalMoment_cond_le_reportCoordinateAverage sites p selectCore c b) ENNReal.toReal_nonneg
    _ = _ := by
      simp only [mul_left_comm (A c _) K, ← Finset.mul_sum]
      ring

/-- The exact volume and cut-rate normalization of the stopped walk
gives the uniform finite endpoint estimate. -/
theorem uniformCutMomentEstimate_of_retainedReportWalkAverage {B b : ℕ} {p : ℝ}
    (hd : 0 < d)
    (select : ∀ n (c : CutSample (cube d (B * b^n))), BoxFlags (sampleVolume _ c) →
      BoxBits (sampleVolume _ c) → Finset (Site d))
    (hmark : ∀ n (c : CutSample (cube d (B * b^n)))
      (u : FairProfile (sampleVolume _ c).sites (sampleVolume _ c).cuts)
      (x : (sampleVolume _ c).sites),
      x.val ∈ select n c (fun i => (u.1 i).1) (observedActiveBits (sampleVolume _ c) u) →
        (u.1 x).1 = true)
    {C : ℝ} (hC : 0 < C)
    (hbudget : ∀ n (rate : I), 0 < (rate : ℝ) → (rate : ℝ) ≤ p → ∀ k,
      retainedReportWalkAverage (cube d (B * b^n)) p rate (select n) k ≤
        C * ((B * b^n : ℕ) : ℝ)^d * (rate : ℝ)^(-(1/40) : ℝ)) :
    UniformCutMomentEstimate d B b p := by
  refine ⟨(d : ℝ)^(1/40 : ℝ) * C, mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hd) _) hC, ?_⟩
  intro n rate hr hrp
  have h := expectedTerminalMoment_le_of_retainedReportWalkAverage (cube d (B * b^n)) p rate
    (select n) (hmark n) _ (hbudget n rate hr hrp)
  rw [show (1 - (41/20 : ℝ) / 2) = -(1/40) by norm_num]
  simpa only [mul_assoc] using h

end

end LorentzMirror.Moments
