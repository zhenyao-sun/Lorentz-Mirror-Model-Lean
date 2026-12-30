import LorentzMirror.Homogenization.TerminalPhysicalMassReduction
import LorentzMirror.Homogenization.TerminalAnchorTestShift

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators Topology unitInterval ENNReal

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b : ℕ} [NeZero b]

/-- The actual Palm gate of the projected rooted sample. -/
def terminalMassPalmGate (rank : State d → ℕ) (a : State d) : Set (RootedSignedSample b d) :=
  rootedDoubleSourceProjection ⁻¹' doubleSourceEvent a rank

theorem terminalMassPalmGate_measurableSet (p : ℝ) (rate : I) (rank : State d → ℕ) (a : State d) :
    MeasurableSet (terminalMassPalmGate (b := b) rank a) :=
  (measurableSet_doubleSourceEvent _ _).preimage (rootedDoubleSourceProjection_preserves p rate).measurable

theorem terminalMassPalmGate_mass_le (p : ℝ) (rate : I) (rank : State d → ℕ) (a : State d) :
    (rootedSignedLaw b d p rate).real (terminalMassPalmGate rank a) ≤ (rate : ℝ) := by
  let μ := rootedSignedLaw b d p rate
  have : IsProbabilityMeasure μ := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  have hsubset : terminalMassPalmGate rank a ⊆
      {s : RootedSignedSample b d | sampleCut s.1 (physicalBond a) = true} :=
    fun s hs => hs.1.1
  exact (measureReal_mono hsubset).trans_eq (rootedSignedCut_mass_real p rate a)

/-- Exact conversion between conditional Palm payoffs and unnormalized
terminal payoffs, including zero-mass atoms. -/
theorem terminalMass_integral_restrict_eq_palm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (D : Set Ω) (hD : MeasurableSet D) (g : Ω → ℝ) :
    (∫ s in D, g s ∂μ) = μ.real D * ∫ s, g s ∂cond μ D := by
  have he : (μ D) • cond μ D = μ.restrict D := by
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul, mul_comm,cond_mul_eq_inter hD A μ,
      Measure.restrict_apply hA,inter_comm]
  rw [← he, integral_smul_measure, smul_eq_mul, measureReal_def]

/-- The two normalized Palm errors for (24) on the original signed law.
The average is evaluated in the cell of the positive bond representative. -/
def terminalMassPalmError (p : ℝ) (rate : I) (rank : State d → ℕ) (a : State d)
    (u : State d → RootedSignedSample b d → ℂ) (M : RootedSignedSample b d → ℂ) : ℝ :=
  ∫ s, ‖u a s-M s‖ + ‖u (reverseState a) s-M s‖
    ∂cond (rootedSignedLaw b d p rate) (terminalMassPalmGate rank a)

/-- The two-source sum of the actual harmonic values costs at most
twice the rate times its conditional Palm error when replaced by the
chosen anchor mean. -/
theorem rootedDoubleSourceMassSlot_palm_error_le (p : ℝ) (rate : I)
    (rank : State d → ℕ) (a : State d) (φ : PhysicalBond d → ℝ)
    (hφ : |φ (physicalBond a)| ≤ 1) (f : PhysicalBond d → ℂ)
    (u : State d → RootedSignedSample b d → ℂ) (M : RootedSignedSample b d → ℂ)
    (hI : IntegrableOn (fun s => ‖u a s-M s‖ + ‖u (reverseState a) s-M s‖)
      (terminalMassPalmGate rank a) (rootedSignedLaw b d p rate)) :
    (∫ s, ‖rootedDoubleSourceMassSlot rank a φ f u s -
      rootedDoubleSourceMassSlot rank a φ f (fun _ => M) s‖ ∂rootedSignedLaw b d p rate) ≤
      2 * (rate : ℝ) * terminalMassPalmError p rate rank a u M := by
  let μ := rootedSignedLaw b d p rate
  let D := terminalMassPalmGate (b := b) rank a
  let g (s : RootedSignedSample b d) := ‖u a s-M s‖ + ‖u (reverseState a) s-M s‖
  have hD : MeasurableSet D := terminalMassPalmGate_measurableSet p rate rank a
  have : IsProbabilityMeasure μ := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  have hgi : Integrable (fun s => 2 * D.indicator g s) μ := (hI.integrable_indicator hD).const_mul _
  have hpt (s : RootedSignedSample b d) :
      ‖rootedDoubleSourceMassSlot rank a φ f u s -
        rootedDoubleSourceMassSlot rank a φ f (fun _ => M) s‖ ≤ 2 * D.indicator g s := by
    by_cases hs : rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank
    · have hs' : s ∈ D := hs
      simp only [rootedDoubleSourceMassSlot, if_pos hs, indicator_of_mem hs', ← smul_sub, norm_smul,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      have he : f (physicalBond a) - u a s + (f (physicalBond a) - u (reverseState a) s) -
          (f (physicalBond a)-M s+(f (physicalBond a)-M s)) =
          -(u a s-M s + (u (reverseState a) s-M s)) := by abel
      rw [he,norm_neg]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hφ]) (by positivity)
    · have hs' : s ∉ D := hs
      simp [rootedDoubleSourceMassSlot, hs, indicator_of_notMem hs']
  calc
    _ ≤ ∫ s, 2 * D.indicator g s ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hgi (ae_of_all _ hpt)
    _ = 2 * (μ.real D * terminalMassPalmError p rate rank a u M) := by
      rw [integral_const_mul, integral_indicator hD,terminalMass_integral_restrict_eq_palm μ D hD]
      rfl
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (terminalMassPalmGate_mass_le p rate rank a) (integral_nonneg fun _ => by positivity)) (by norm_num)

/-- The Palm mean over the actual candidate sites and directions. The
spatial mesh weight is `ε^d`; the conditional expectation is already
normalized at each physical double-source event. -/
def terminalBoxPalmError (p ε : ℝ) (rate : I) (l u : Space d) (rank : State d → ℕ)
    (harmonic : State d → RootedSignedSample b d → ℂ)
    (M : Site d → RootedSignedSample b d → ℂ) : ℝ :=
  ε^d * ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
    terminalMassPalmError p rate rank (x,(i,true)) harmonic (M x)

/-- The original double-source harmonic term on one physical box. -/
def rootedDoubleSourceBoxMass (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : Site d → ℝ) (f : Site d → ℂ) (harmonic : State d → RootedSignedSample b d → ℂ)
    (s : RootedSignedSample b d) : ℂ :=
  (ε^(d-2) : ℝ) • ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
    rootedDoubleSourceMassSlot rank (x,(i,true)) (fun _ => φ x) (fun _ => f x) harmonic s

/-- Replacing the two actual harmonic source values in the continuum
mass sum costs twice the spatially averaged Palm error. This is the
precise interface for the geometry and harmonic limit in (24). -/
theorem rootedDoubleSourceBoxMass_palm_error_le (hd : 2 < d) (p ε : ℝ) (hε : 0 < ε)
    (hle : ε ≤ 1) (l u : Space d) (rank : State d → ℕ)
    (φ : Space d → ℝ) (hφ : ∀ x, |φ x| ≤ 1) (f : Space d → ℂ)
    (harmonic : State d → RootedSignedSample b d → ℂ)
    (M : Space d → RootedSignedSample b d → ℂ)
    (hI : ∀ x ∈ terminalMassSites ε l u, ∀ i : Fin d,
      IntegrableOn (fun s => ‖harmonic (x,(i,true)) s-M (terminalMassMeshPoint ε x) s‖ +
        ‖harmonic (reverseState (x,(i,true))) s-M (terminalMassMeshPoint ε x) s‖)
        (terminalMassPalmGate rank (x,(i,true))) (rootedSignedLaw b d p (quadraticTerminalCutRate ε hε hle))) :
    let rate := quadraticTerminalCutRate ε hε hle
    let P := terminalMassMeshPoint (d := d) ε
    (∫ s : RootedSignedSample b d,
      ‖rootedDoubleSourceBoxMass ε l u rank (φ ∘ P) (f ∘ P) harmonic s -
        terminalMassPairing ε l u rank (rootedDoubleSourceProjection s)
          (fun x => φ x • (f x-M x s))‖ ∂rootedSignedLaw b d p rate) ≤
      2 * terminalBoxPalmError p ε rate l u rank harmonic (M ∘ P) := by
  intro rate P
  let μ := rootedSignedLaw b d p rate
  have : IsProbabilityMeasure μ := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  let S := terminalMassSites ε l u
  let A (x : Site d) (i : Fin d) (s : RootedSignedSample b d) :=
    rootedDoubleSourceMassSlot rank (x,(i,true)) (fun _ => φ (P x)) (fun _ => f (P x)) harmonic s
  let B (x : Site d) (i : Fin d) (s : RootedSignedSample b d) :=
    rootedDoubleSourceMassSlot rank (x,(i,true)) (fun _ => φ (P x)) (fun _ => f (P x))
      (fun _ => M (P x)) s
  have hB (s : RootedSignedSample b d) :
      terminalMassPairing ε l u rank (rootedDoubleSourceProjection s) (fun x => φ x • (f x-M x s)) =
        (ε^(d-2) : ℝ) • ∑ x ∈ S, ∑ i, B x i s := by
    unfold terminalMassPairing
    simp only [terminalMassAtom,mul_smul,Finset.sum_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    unfold B rootedDoubleSourceMassSlot
    by_cases h : rootedDoubleSourceProjection s ∈ doubleSourceEvent (x,(i,true)) rank
    · simp only [indicator_of_mem h,if_pos h]
      simp only [P, Algebra.smul_def, map_mul, map_ofNat]
      ring
    · simp [indicator_of_notMem h,h]
  let g (x : Site d) (i : Fin d) (s : RootedSignedSample b d) :=
    let a : State d := (x,(i,true))
    (terminalMassPalmGate rank a).indicator
      (fun s => ‖harmonic a s-M (P x) s‖ + ‖harmonic (reverseState a) s-M (P x) s‖) s
  have hg (x : Site d) (hx : x ∈ S) (i : Fin d) : Integrable (g x i) μ :=
    (hI x hx i).integrable_indicator (terminalMassPalmGate_measurableSet p rate rank (x,(i,true)))
  have hInt : Integrable (fun s => (ε^(d-2)*2) * ∑ x ∈ S, ∑ i, g x i s) μ :=
    (integrable_finsetSum _ fun x hx => integrable_finsetSum _ fun i _ => hg x hx i).const_mul _
  have hpoint (s : RootedSignedSample b d) :
      ‖rootedDoubleSourceBoxMass ε l u rank (φ ∘ P) (f ∘ P) harmonic s -
        terminalMassPairing ε l u rank (rootedDoubleSourceProjection s)
          (fun x => φ x • (f x-M x s))‖ ≤
        (ε^(d-2)*2) * ∑ x ∈ S, ∑ i, g x i s := by
    rw [hB]
    change ‖(ε^(d-2) : ℝ) • (∑ x ∈ S, ∑ i, A x i s) -
      (ε^(d-2) : ℝ) • (∑ x ∈ S, ∑ i, B x i s)‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hε.le _)]
    rw [← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hε.le _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε.le _)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    unfold A B rootedDoubleSourceMassSlot g
    by_cases hs : rootedDoubleSourceProjection s ∈ doubleSourceEvent (x,(i,true)) rank
    · simp only [if_pos hs,indicator_of_mem (show s ∈ terminalMassPalmGate rank (x,(i,true)) from hs),
        ← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_two]
      have he : f (P x)-harmonic (x,(i,true)) s+(f (P x)-harmonic (reverseState (x,(i,true))) s) -
          (f (P x)-M (P x) s+(f (P x)-M (P x) s)) =
          -(harmonic (x,(i,true)) s-M (P x) s+(harmonic (reverseState (x,(i,true))) s-M (P x) s)) := by abel
      rw [he,norm_neg]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hφ (P x)]) (by positivity))
    · simp [hs, show s ∉ terminalMassPalmGate rank (x,(i,true)) from hs]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hInt (ae_of_all _ hpoint)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun x hx => integrable_finsetSum _ (fun i _ => hg x hx i))]
  -- Reinsert the exact Palm normalization for every candidate.
  have hone (x : Site d) (i : Fin d) :
      (∫ s, g x i s ∂μ) ≤ (rate : ℝ) * terminalMassPalmError p rate rank (x,(i,true)) harmonic (M (P x)) := by
    let a : State d := (x,(i,true))
    dsimp only [g]
    rw [integral_indicator (terminalMassPalmGate_measurableSet p rate rank a)]
    rw [terminalMass_integral_restrict_eq_palm μ _ (terminalMassPalmGate_measurableSet p rate rank a)]
    exact mul_le_mul_of_nonneg_right (terminalMassPalmGate_mass_le p rate rank a)
      (integral_nonneg fun _ => by positivity)
  let H (x : Site d) (i : Fin d) := terminalMassPalmError p rate rank (x,(i,true)) harmonic (M (P x))
  have hsum : (∑ x ∈ S, ∫ s, ∑ i, g x i s ∂μ) ≤
      (∑ x ∈ S, ∑ i, (rate : ℝ) * H x i) := by
    apply Finset.sum_le_sum
    intro x hx
    rw [integral_finsetSum _ (fun i _ => hg x hx i)]
    exact Finset.sum_le_sum fun i _ => hone x i
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  simp_rw [← Finset.mul_sum]
  change ε^(d-2)*2*((ε^2) * ∑ x ∈ S, ∑ i, H x i) =
    2*(ε^d * ∑ x ∈ S, ∑ i, H x i)
  rw [← terminalMassScale_eq ε hd.le]
  ring

end
end LorentzMirror.Homogenization
