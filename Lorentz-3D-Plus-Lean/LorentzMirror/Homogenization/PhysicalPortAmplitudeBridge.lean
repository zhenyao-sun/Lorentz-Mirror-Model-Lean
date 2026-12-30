import LorentzMirror.Homogenization.PhysicalAnchorMacroCube
import LorentzMirror.Homogenization.RareRoot.RootedAnchorMeans
import LorentzMirror.Homogenization.PredictionAmplitudeTransfer

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

/-- The originally selected retained anchor has exactly the same
harmonic walk value in the rare-root and spatial observations. -/
theorem rootedAnchorWalkValue_eq_spatialAnchorValue (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (z : RootedSignedSample b d) :
    rootedAnchorWalkValue (B := B) L M K h rank f ref q z =
      spatialAnchorValue (B := B) L M K h rank f ref q z := by
  unfold rootedAnchorWalkValue spatialAnchorValue rootedOldAnchor
  have hc := reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K h rank z ref
  simp only
  rw [hc]
  rfl

/-- The exclusion cube and the spatial cube use the same physical
cells with the same uniform normalization. -/
theorem rootedAnchorMean_eq_physicalAnchorCubeMean (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (R : ℕ) (z : RootedSignedSample b d) :
    rootedAnchorMean (B := B) L M K h rank f ref 0 R z =
      physicalAnchorCubeMean (B := B) L M K h rank f ref R z := by
  have hi : Function.Injective (anchorCubeCell (d := d) R) := by
    intro x y h
    funext i
    apply Fin.ext
    have hi := congrFun h i
    dsimp [anchorCubeCell] at hi
    omega
  unfold rootedAnchorMean exclusionCubeMean physicalAnchorCubeMean anchorVectorAverage
  simp_rw [rootedAnchorWalkValue_eq_spatialAnchorValue,zeroWalkCellWindow_card]
  rw [zeroWalkCellWindow, Finset.sum_image hi.injOn]
  have he (x : Fin d → Fin (2*R+1)) : exclusionCubeSite 0 R x = anchorCubeCell R x := by
    funext i
    change (0 : ℤ) - R + (x i : ℤ) = (x i : ℤ) - R
    omega
  simp_rw [he]
  rw [div_eq_inv_mul,Complex.real_smul]
  push_cast
  rfl

/-- Grounded-plane-wave amplitude at the actual head of the given
physical outgoing source. -/
noncomputable def rootedSourceFourierValue (L M K h : ℝ) (rank : State d → ℕ)
    (k : Space d) (ε : ℝ) (a : State d) (z : RootedSignedSample b d) : ℂ :=
  chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
    (rootedWalkSourceHead (B := B) L M K h a z) (midpointFourierPayoff k ε)

theorem norm_rootedSourceFourierValue_le (L M K h : ℝ) (rank : State d → ℕ)
    (k : Space d) (ε : ℝ) (a : State d) (z : RootedSignedSample b d) :
    ‖rootedSourceFourierValue (B := B) L M K h rank k ε a z‖ ≤ 1 :=
  norm_chartWalkMean_le _ _ _ zero_le_one (fun s => (norm_midpointFourierPayoff k ε s).le)

theorem measurable_rootedSourceFourierValue (L M K h : ℝ) (rank : State d → ℕ)
    (k : Space d) (ε : ℝ) (a : State d) :
    Measurable (rootedSourceFourierValue (B := B) (b := b) L M K h rank k ε a) := by
  have hm := (measurable_reportedWalkMean a (midpointFourierPayoff k ε)).comp
    (measurable_rootedGraphReport (B := B) (b := b) L M K h rank)
  have he (z : RootedSignedSample b d) :
      reportedWalkMean a (midpointFourierPayoff k ε) (rootedGraphReport (B := B) L M K h rank z) =
        rootedSourceFourierValue (B := B) L M K h rank k ε a z := by
    change chartWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z))
      (reportedSourceHead (rootedGraphReport (B := B) L M K h rank z) a) _ = _
    rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z a.2,
      reportedSourceHead_eq_rootedSourceHead]
    rfl
  exact (funext he) ▸ hm

theorem predictionMidpointPhase_scale (k : Space d) (ε : ℝ) (a q : State d) :
    predictionMidpointPhase (ε • k) a q =
      Complex.exp (-(↑(ε * ⟪k,bondMidpoint a⟫_ℝ) * Complex.I)) * midpointFourierPayoff k ε q := by
  unfold predictionMidpointPhase midpointFourierPayoff
  rw [real_inner_smul_left,inner_sub_right,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem reportedWalkMean_prediction_scale (L M K h : ℝ) (rank : State d → ℕ)
    (k : Space d) (ε : ℝ) (a s : State d) (z : RootedSignedSample b d) :
    reportedWalkMean s (predictionMidpointPhase (ε • k) a)
      (rootedGraphReport (B := B) L M K h rank z) =
      Complex.exp (-(↑(ε * ⟪k,bondMidpoint a⟫_ℝ) * Complex.I)) *
        rootedSourceFourierValue (B := B) L M K h rank k ε s z := by
  have hsource := reportedSourceHead_eq_rootedSourceHead (B := B) L M K h rank z s
  have hchart := reportedWalkChart_eq_rootedInfiniteChart (B := B) L M K h rank z a.2
  have hpay : predictionMidpointPhase (ε • k) a =
      fun q => Complex.exp (-(↑(ε * ⟪k,bondMidpoint a⟫_ℝ) * Complex.I)) * midpointFourierPayoff k ε q :=
    funext (predictionMidpointPhase_scale k ε a)
  change chartWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z))
    (reportedSourceHead (rootedGraphReport (B := B) L M K h rank z) s)
    (predictionMidpointPhase (ε • k) a) = _
  rw [hchart,hsource,hpay,chartWalkMean_phase]
  rfl

theorem physicalWindowMode_eventually_eq (p s : ℝ) (hp : 0 ≤ p) (hs : 0 < s) (ζ : Space d) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt (p/(N : ℝ)) • ζ =
      Real.sqrt (physicalWindowRate s N : ℝ) • (Real.sqrt (p/s) • ζ) := by
  filter_upwards [physicalWindowRate_eventually_eq s hs,eventually_gt_atTop (0 : ℕ)] with N hn hN
  rw [hn,smul_smul,← Real.sqrt_mul (div_nonneg hs.le (by positivity))]
  congr 2
  field_simp

/-- Absorbing a bounded error on the vanishing returning-circuit
fraction converts escaping Palm convergence into convergence under
the full original two-source law used by the physical clocks. -/
theorem reportedAmplitude_tendsto_of_escapingPalm (L M K h : ℝ)
    (rank : State d → ℕ) (a t : State d) (p s : ℝ)
    (hs : 0 < s) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (ξ : ℕ → Space d) (c : ℂ)
    (hEsc : Tendsto (fun N => ∫ z, ‖reportedWalkMean t (predictionMidpointPhase (ξ N) a)
      (rootedGraphReport (B := B) L M K h rank z)-c‖
      ∂escapingSignedPalm (b := b) p (physicalWindowRate s N) a rank) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, ‖reportedWalkMean t (predictionMidpointPhase (ξ N) a)
      (rootedGraphReport (B := B) L M K h rank z)-c‖
      ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank) atTop (𝓝 0) := by
  let μ N := predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank
  let ν N := escapingSignedPalm (b := b) p (physicalWindowRate s N) a rank
  let A := predictionEscapeEvent (b := b) a
  let G (N : ℕ) (z : RootedSignedSample b d) :=
    ‖reportedWalkMean t (predictionMidpointPhase (ξ N) a)
      (rootedGraphReport (B := B) L M K h rank z)-c‖
  have hν (N : ℕ) : ν N = ProbabilityTheory.cond (μ N) A :=
    (predictionDoubleSourceLaw_escaping_cond p (physicalWindowRate s N) a rank).symm
  have hA : MeasurableSet A := measurableSet_predictionEscapeEvent _
  have hρ : Tendsto (fun N => (μ N).real Aᶜ) atTop (𝓝 0) := by
    have hh := (physical_separated_fraction_tendsto_zero p a hθ).comp
      (predictionWindowRate_tendsto s hs)
    exact hh.congr (fun N => (predictionDoubleSourceLaw_returning_real p (physicalWindowRate s N)
      (physicalWindowRate_pos s N) a rank hθ).symm)
  have hcut : Tendsto (fun N => (μ N).real A) atTop (𝓝 1) :=
    predictionDoubleSourceLaw_escape_tendsto p a rank s hs hθ
  have hG (N : ℕ) : Measurable (G N) :=
    (((measurable_reportedWalkMean t (predictionMidpointPhase (ξ N) a)).comp
      (measurable_rootedGraphReport (B := B) L M K h rank)).sub measurable_const).norm
  have hB (N : ℕ) (z : RootedSignedSample b d) : G N z ≤ 1+‖c‖ := by
    have hu : ‖reportedWalkMean t (predictionMidpointPhase (ξ N) a)
        (rootedGraphReport (B := B) L M K h rank z)‖ ≤ 1 :=
      norm_chartWalkMean_le _ _ _ zero_le_one (fun _ => (norm_predictionMidpointPhase _ _ _).le)
    exact (norm_sub_le _ _).trans (add_le_add_left hu _)
  have hu (N : ℕ) : Integrable (G N) (μ N) := by
    let : IsFiniteMeasure (μ N) := inferInstanceAs (IsFiniteMeasure
      (ProbabilityTheory.cond (rootedSignedLaw b d p (physicalWindowRate s N)) _))
    exact Integrable.of_bound (hG N).aestronglyMeasurable (1+‖c‖)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hB N z)
  have hUp : ∀ᶠ N in atTop, (∫ z, G N z ∂μ N) ≤
      (μ N).real A * (∫ z, G N z ∂ν N) + (1+‖c‖) * (μ N).real Aᶜ := by
    filter_upwards [hcut.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with N hmass
    have heq : (μ N).real A * (∫ z, G N z ∂ν N) = ∫ z in A, G N z ∂μ N := by
      rw [hν,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
      change (μ N).real A * (((μ N).real A)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ hmass.ne', one_mul]
    have hrest : (∫ z in Aᶜ, G N z ∂μ N) ≤ (1+‖c‖) * (μ N).real Aᶜ := by
      let : IsFiniteMeasure (μ N) := inferInstanceAs (IsFiniteMeasure
        (ProbabilityTheory.cond (rootedSignedLaw b d p (physicalWindowRate s N)) _))
      refine (integral_mono (hu N).restrict (integrable_const (1+‖c‖)) (hB N)).trans_eq ?_
      rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
      ring
    rw [← integral_add_compl hA (hu N),heq]
    exact add_le_add le_rfl hrest
  have h0 : Tendsto (fun N => (μ N).real A * (∫ z, G N z ∂ν N) +
      (1+‖c‖) * (μ N).real Aᶜ) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hcut.mul hEsc).add (hρ.const_mul _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) hUp

/-- This is the per-port limit in the exact clock interface, supplied
from convergence of the actual uncentered source expectation on the
escaping Palm law. The frequency ratio is the physical sqrt(p/s). -/
theorem physicalPortAmplitude_tendsto_of_escapingSource (L M K h p s : ℝ)
    (hp : 0 ≤ p) (hs : 0 < s) (hb : 1 < b) (rank : State d → ℕ)
    (a t : State d) (ζ : Space d) (c : ℂ)
    (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (hEsc : Tendsto (fun N => ∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank
        (Real.sqrt (p/s) • ζ) (Real.sqrt (physicalWindowRate s N : ℝ)) t z - c‖
      ∂escapingSignedPalm (b := b) p (physicalWindowRate s N) a rank) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, ‖reportedWalkMean t
      (predictionMidpointPhase (Real.sqrt (p/(N : ℝ)) • ζ) a)
      (rootedGraphReport (B := B) L M K h rank z)-c‖
      ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) a rank) atTop (𝓝 0) := by
  let r N := physicalWindowRate s N
  let ε N := Real.sqrt (r N : ℝ)
  let k := Real.sqrt (p/s) • ζ
  let ν N := escapingSignedPalm (b := b) p (r N) a rank
  let P N := Complex.exp (-(↑(ε N * ⟪k,bondMidpoint a⟫_ℝ) * Complex.I))
  let V N (z : RootedSignedSample b d) := rootedSourceFourierValue (B := B) L M K h rank k (ε N) t z
  let G (N : ℕ) (z : RootedSignedSample b d) := ‖reportedWalkMean t
    (predictionMidpointPhase (Real.sqrt (p/(N : ℝ)) • ζ) a)
    (rootedGraphReport (B := B) L M K h rank z)-c‖
  apply reportedAmplitude_tendsto_of_escapingPalm (B := B) L M K h rank a t p s hs hθ
    (fun N => Real.sqrt (p/(N:ℝ)) • ζ) c
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hrate := (predictionWindowRate_tendsto s hs).mono_right nhdsWithin_le_nhds
    have he : Tendsto ε atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto _).comp hrate
    simpa only [Real.sqrt_zero] using he
  have hP : Tendsto P atTop (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ => Complex.exp (-(↑(x * ⟪k,bondMidpoint a⟫_ℝ) * Complex.I))) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul_const _)).mul_const _).neg)
    have ht := (hcont.tendsto 0).comp hε
    simpa only [P,Function.comp_def,id_eq,zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero] using ht
  have hP' : Tendsto (fun N => ‖P N - 1‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hP.sub_const 1).norm
  have h0 : Tendsto (fun N => (∫ z, ‖V N z-c‖ ∂ν N) + ‖P N-1‖) atTop (𝓝 0) := by
    simpa only [zero_add] using hEsc.add hP'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun N => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [physicalWindowMode_eventually_eq p s hp hs ζ] with N hmode
  let : IsFiniteMeasure (ν N) := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p (r N)) _))
  have hV (z : RootedSignedSample b d) : ‖V N z‖ ≤ 1 :=
    norm_rootedSourceFourierValue_le (B := B) L M K h rank k (ε N) t z
  have hm : Measurable (V N) := measurable_rootedSourceFourierValue L M K h rank k (ε N) t
  have hi : Integrable (fun z => ‖V N z-c‖) (ν N) :=
    Integrable.of_bound (hm.sub measurable_const).norm.aestronglyMeasurable (1+‖c‖)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add_left (hV z) _))
  have hpoint (z : RootedSignedSample b d) : G N z ≤ ‖V N z-c‖ + ‖P N-1‖ := by
    dsimp only [G]
    rw [hmode,reportedWalkMean_prediction_scale]
    change ‖P N * V N z-c‖ ≤ _
    rw [show P N * V N z-c = (V N z-c) + (P N-1)*V N z by ring]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hV z)
  have hmass : (ν N).real univ ≤ 1 := by
    -- A conditional probability is bounded even on a null gate.
    unfold Measure.real ν escapingSignedPalm ProbabilityTheory.cond
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    refine (ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) ?_).trans_eq ENNReal.toReal_one
    exact ENNReal.inv_mul_le_one _
  change (∫ z, G N z ∂ν N) ≤ _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.add (integrable_const _)) (Eventually.of_forall hpoint)).trans ?_
  change (∫ z, ‖V N z-c‖ + ‖P N-1‖ ∂ν N) ≤ _
  rw [integral_add hi (integrable_const _),integral_const,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg (P N-1)) hmass)

/-- Phase variation on the actual cell window is bounded by its
physical radius, uniformly in the cut rate. -/
theorem norm_positiveAnchorShiftPhase_sub_one_le_window
    (k : Space d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (q : Site d)
    (hq : q ∈ zeroWalkCellWindow d ⌊δ/(ε*(B : ℝ))⌋₊) :
    ‖positiveAnchorShiftPhase B k ε q - 1‖ ≤ δ * (Real.sqrt d * ‖k‖) := by
  let R := ⌊δ/(ε*(B : ℝ))⌋₊
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hmesh : 0 < ε*(B : ℝ) := mul_pos hε hB
  have hr := Nat.floor_le (show 0 ≤ δ/(ε*(B : ℝ)) from div_nonneg hδ.le hmesh.le)
  change (R : ℝ) ≤ δ/(ε*(B : ℝ)) at hr
  have hR := (le_div_iff₀ hmesh).mp hr
  have hq' := (mem_zeroWalkCellWindow R q).mp hq
  let X := ε • realSite (cellOffset B q)
  have hcoord (i : Fin d) : ‖X i‖ ≤ δ := by
    change |ε * (((B : ℤ) * q i : ℤ) : ℝ)| ≤ δ
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hε,abs_mul,abs_of_nonneg (by positivity),← mul_assoc]
    refine le_trans (b := (ε*(B : ℝ))*(R : ℝ)) (mul_le_mul_of_nonneg_left ?_ hmesh.le) ?_
    · rw [abs_le]
      exact ⟨by exact_mod_cast (hq' i).1,by exact_mod_cast (hq' i).2⟩
    · simpa only [mul_comm (ε*(B : ℝ)) (R : ℝ)] using hR
  have hX : ‖X‖ ≤ Real.sqrt d * δ := by
    rw [PiLp.norm_eq_of_L2,← Real.sqrt_sq hδ.le,← Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ))]
    apply Real.sqrt_le_sqrt
    exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2)).trans_eq
      (by simp [nsmul_eq_mul])
  unfold positiveAnchorShiftPhase
  rw [← real_inner_smul_right]
  change ‖Complex.exp ((↑⟪k,X⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ _
  rw [mul_comm (↑⟪k,X⟫_ℝ : ℂ) _]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left hX (norm_nonneg _)).trans_eq (by ring))

end LorentzMirror.Homogenization
