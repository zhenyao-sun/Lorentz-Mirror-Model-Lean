import LorentzMirror.Homogenization.PhysicalWaveGraphSymmetry
import LorentzMirror.Homogenization.PositiveSignedAnchorTail
import LorentzMirror.Homogenization.PhysicalPortAmplitudeBridge

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {B b n : ℕ} [NeZero B] [NeZero b]

private theorem zeroCutAnchor_signed_none_iff
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (f : Site (n+3) → Bool × Matching (n+3)) (digits : GridDigits b (n+3))
    (q : Site (n+3)) (L M K h : ℝ) (hb : 3 ≤ b) (hsize : K+1 < B) (hpos : 0 < h) :
    zeroCutAnchor (B := B) L M K h (fun x => (signedMarkedEnvironment B e flip f x).1)
      (fun x => (signedMarkedEnvironment B e flip f x).2) (fun i m => signedGridDigits e flip digits (i,m))
      (signedCellName e flip q) = none ↔
    zeroCutAnchor (B := B) L M K h (fun x => (f x).1) (fun x => (f x).2)
      (fun i m => digits (i,m)) q = none := by
  let D := fun i m => digits (i,m)
  let D' := fun i m => signedGridDigits e flip digits (i,m)
  let S := signedCellName e flip
  let F := signedMarkedEnvironment B e flip f
  let base := zeroCutMarkedGridBase (B := B) L M K h (fun x => (f x).1) (fun x => (f x).2)
  let new := zeroCutMarkedGridBase (B := B) L M K h (fun x => (F x).1) (fun x => (F x).2)
  have he (k : ℕ) : goodAt (L := fun _ => Site (n+3)) (alignedTileChildren D') new k (alignedAncestor D' (S q) k) ↔
      goodAt (L := fun _ => Site (n+3)) (alignedTileChildren D) base k (alignedAncestor D q k) := by
    rw [alignedAncestor_signedGridDigits]
    exact signedGrid_goodAt_iff e flip digits base new
      (fun x => zeroCutMarkedGridBase_signed_iff e flip f x L M K h) k _
  have hn : 2 ≤ b^(n+3) := by
    have hpow := Nat.pow_le_pow_right (NeZero.pos b) (show 1 ≤ n+3 by omega)
    rw [pow_one] at hpow
    omega
  have h01 : (0 : Fin (n+3)) ≠ 1 := by simp
  constructor
  · intro hnone
    cases hx : zeroCutAnchor (B := B) L M K h (fun x => (f x).1) (fun x => (f x).2) D q with
    | none => rfl
    | some v =>
      obtain ⟨j,x⟩ := v
      obtain ⟨hg,_⟩ := zeroCutAnchor_some_retained L M K h (fun x => (f x).1) (fun x => (f x).2)
        D q j x hx
      have ha : ∃ m, ∀ k ≥ m, goodAt (L := fun _ => Site (n+3)) (alignedTileChildren D') new k (alignedAncestor D' (S q) k) :=
        ⟨j,fun k hk => (he k).mpr (hg k hk)⟩
      obtain ⟨m,y,hy,_,_⟩ := zeroCutAnchor_exists L M K h (fun x => (F x).1) (fun x => (F x).2)
        D' (NeZero.pos b) hn 0 1 h01 hsize hpos (S q) ha
      change zeroCutAnchor (B := B) L M K h (fun x => (F x).1) (fun x => (F x).2) D' (S q) = none at hnone
      rw [hy] at hnone
      cases hnone
  · intro hnone
    cases hx : zeroCutAnchor (B := B) L M K h (fun x => (F x).1) (fun x => (F x).2) D' (S q) with
    | none => rfl
    | some v =>
      obtain ⟨j,x⟩ := v
      obtain ⟨hg,_⟩ := zeroCutAnchor_some_retained L M K h (fun x => (F x).1) (fun x => (F x).2)
        D' (S q) j x hx
      have ha : ∃ m, ∀ k ≥ m, goodAt (L := fun _ => Site (n+3)) (alignedTileChildren D) base k (alignedAncestor D q k) :=
        ⟨j,fun k hk => (he k).mp (hg k hk)⟩
      obtain ⟨m,y,hy,_,_⟩ := zeroCutAnchor_exists L M K h (fun x => (f x).1) (fun x => (f x).2)
        D (NeZero.pos b) hn 0 1 h01 hsize hpos q ha
      change zeroCutAnchor (B := B) L M K h (fun x => (f x).1) (fun x => (f x).2) D q = none at hnone
      rw [hy] at hnone
      cases hnone

/-- The actual error for transformed lexicographic anchors is exactly
the discrepancy between the two original-law Fourier reads, after the
constant affine phase and physical port labels are transported. -/
theorem norm_spatialAnchorValue_signed_sub_eq (hb : 3 ≤ b) (L M K h : ℝ)
    (hsize : K+1 < B) (hpos : 0 < h)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (ref : Port (n+3)) (q : Site (n+3))
    (k : Space (n+3)) (ε : ℝ) (z : RootedSignedSample b (n+3)) :
    let S := signedCellState B e flip
    let g := signedLatticeSymmetry e flip
    let phase := Complex.exp (Complex.I * ((ε * ∑ i, k i * (signedCellOffset B flip i : ℝ) : ℝ) : ℂ))
    ‖spatialAnchorValue (B := B) L M K h (rank ∘ S.symm) (midpointFourierPayoff k ε) ref
        (signedCellName e flip q) (signedPositiveSample B e flip z) -
      phase * spatialAnchorValue (B := B) L M K h rank
        (midpointFourierPayoff (signedWaveVector e flip k) ε) (g.port.symm ref) q z‖ =
      signedAnchorFourierError (B := B) L M K h k ε e flip rank ref q z := by
  intro S g phase
  let z' := signedPositiveSample B e flip z
  let A := rootedInfiniteChart (B := B) L M K h rank z
  let C := rootedInfiniteChart (B := B) L M K h (rank ∘ S.symm) z'
  let f := midpointFourierPayoff k ε
  let f' := midpointFourierPayoff (signedWaveVector e flip k) ε
  let a := zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q
  let a' := zeroCutAnchor (B := B) L M K h (sampleMark z'.1) (sampleMatching z'.1)
    (sampleDigits z'.1) (signedCellName e flip q)
  have hn : a' = none ↔ a = none :=
    zeroCutAnchor_signed_none_iff e flip z.1.2.1 z.1.1 q L M K h hb hsize hpos
  have ⟨hout,hend⟩ := rootedInfiniteChart_signedPositiveSample (B := B) e flip L M K h rank z
  have hf : f ∘ S = fun s => phase * f' s := funext (midpointFourierPayoff_signedCellState B e flip k ε)
  rw [← rootedAnchorWalkValue_eq_spatialAnchorValue,← rootedAnchorWalkValue_eq_spatialAnchorValue]
  unfold rootedAnchorWalkValue rootedOldAnchor signedAnchorFourierError signedAnchorPairRead
  have ha₀ : zeroCutAnchor (B := B) L M K h (sampleMark z.1)
      (sampleMatching z.1) (sampleDigits z.1) q = a := rfl
  have ha₁ : zeroCutAnchor (B := B) L M K h (sampleMark (signedPositiveSample B e flip z).1)
      (sampleMatching (signedPositiveSample B e flip z).1) (sampleDigits (signedPositiveSample B e flip z).1)
      (signedCellName e flip q) = a' := rfl
  simp only [ha₀,ha₁]
  cases ha : a with
  | none =>
    rw [hn.mpr ha]
    simp
  | some t =>
    rcases t with ⟨j,x⟩
    cases ha' : a' with
    | none =>
      have hx : (some (j,x) : Option (ℕ × Site (n+3))) = none := ha.symm.trans (hn.mp ha')
      contradiction
    | some t =>
      rcases t with ⟨m,y⟩
      have hc := chartWalkMean_signedCellDart (B := B) e flip A C hout hend f
        (fun t => (norm_midpointFourierPayoff k ε t).le) (.inl (x,g.port.symm ref))
      rw [hf,chartWalkMean_phase] at hc
      have hport : signedCellDart B e flip (.inl (x,g.port.symm ref)) =
          .inl (signedCellSite B e flip x,ref) := by
        change (Sum.inl (signedCellSiteEquiv B e flip x,g.port (g.port.symm ref)) : PhysicalDart (n+3)) =
          .inl (signedCellSite B e flip x,ref)
        rw [Equiv.apply_symm_apply,signedCellSiteEquiv_apply]
      rw [hport] at hc
      simp only [chartGroundedWalkMean]
      rw [← hc,norm_sub_rev]

/-- The unmultiplied root expectation is independent of the
implementation rank and of the incoming port used at the anchor. -/
theorem integral_spatialAnchorValue_rank_port_eq (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank other : State (n+3) → ℕ)
    (hr : Function.Injective rank) (ho : Function.Injective other)
    (ref port : Port (n+3)) (q : Site (n+3)) (f : State (n+3) → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    (∫ z, spatialAnchorValue (B := B) L M K h rank f ref q z ∂rootedSignedLaw b (n+3) p rate) =
      ∫ z, spatialAnchorValue (B := B) L M K h other f port q z ∂rootedSignedLaw b (n+3) p rate := by
  have hport (z : RootedSignedSample b (n+3)) :
      spatialAnchorValue (B := B) L M K h other f ref q z =
        spatialAnchorValue (B := B) L M K h other f port q z := by
    simp_rw [← rootedAnchorWalkValue_eq_spatialAnchorValue]
    unfold rootedAnchorWalkValue
    cases rootedOldAnchor (B := B) L M K h q z with
    | none => rfl
    | some v =>
      obtain ⟨j,x⟩ := v
      let A := rootedInfiniteChart (B := B) L M K h other z
      change chartWalkMean A (.inl (x,ref)) f = chartWalkMean A (.inl (x,port)) f
      by_cases hs : (A.outgoing x).Nonempty
      · exact chartWalkMean_congr_incoming A x ref port f zero_le_one hf hs
      have hstar := Finset.not_nonempty_iff_eq_empty.mp hs
      have hz (v : Port (n+3)) : chartWalkMean A (.inl (x,v)) f = 0 := by
        have hp (tape : ℕ → PortCoin (n+3)) (n : ℕ) :
            A.headAt (.inl (x,v)) tape n = .inl (x,v) := by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [PortWalkChart.headAt,ih]
            simp [PortWalkChart.nextHead,hstar,selectPhysicalPort]
        unfold chartWalkMean
        simp [chartExitPayoff,hp]
      rw [hz,hz]
  have hread (r : State (n+3) → ℕ) :
      (∫ z, positiveObservedAnchorValue (B := B) L M K h f ref q z
        ∂positiveObservedLaw b (n+3) p rate r) =
      ∫ z, spatialAnchorValue (B := B) L M K h r f ref q z ∂rootedSignedLaw b (n+3) p rate := by
    rw [positiveObservedLaw,integral_map (measurable_observePositiveSigns r).aemeasurable
      (measurable_positiveObservedAnchorValue (B := B) (b := b) L M K h f ref q).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_positiveObservedAnchorValue_eq_spatialAnchorValue
      (B := B) (b := b) L M K h f ref p rate hpos hb r] with z hz
    exact hz q
  rw [← hread rank,positiveObservedLaw_rank_eq B p rate hpos hb rank other hr ho,hread other]
  exact integral_congr_ae (Eventually.of_forall hport)

/-- Actual signed-permutation symmetry for the unmultiplied root
means, at all nonzero or zero modes. The same original hierarchy,
rank and incoming port can be used on both sides. -/
theorem spatialRootMean_signedWave_sub_tendsto_zero (hb : 3 ≤ b) (L K M : ℕ)
    (h p : ℝ) (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (hrate : ∀ m, (rate m:ℝ) = (ε m)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (k : Space (n+3)) (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank) (ref : Port (n+3))
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    Tendsto (fun m =>
      (∫ z, spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε m)) ref 0 z
        ∂rootedSignedLaw b (n+3) p (rate m)) -
      (∫ z, spatialAnchorValue (B := B) L M K h rank
        (midpointFourierPayoff (signedWaveVector e flip k) (ε m)) ref 0 z
        ∂rootedSignedLaw b (n+3) p (rate m))) atTop (𝓝 0) := by
  let S := signedCellState B e flip
  let P := signedPositiveSample (b := b) B e flip
  let g := signedLatticeSymmetry e flip
  let μ m := rootedSignedLaw b (n+3) p (rate m)
  let f m := midpointFourierPayoff k (ε m)
  let f' m := midpointFourierPayoff (signedWaveVector e flip k) (ε m)
  let U m := spatialAnchorValue (B := B) (b := b) L M K h (rank ∘ S.symm) (f m) ref 0
  let V m := spatialAnchorValue (B := B) (b := b) L M K h rank (f' m) (g.port.symm ref) 0
  let F m := ∫ z, V m z ∂μ m
  let phase (x : ℝ) := Complex.exp (Complex.I * ((x * ∑ i, k i * (signedCellOffset B flip i : ℝ) : ℝ) : ℂ))
  let C m := ∫ z, U m z ∂μ m
  let D m := ∫⁻ z, ENNReal.ofReal
    (signedAnchorFourierError (B := B) L M K h k (ε m) e flip rank ref 0 z) ∂μ m
  let : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let : ∀ m, IsProbabilityMeasure (μ m) := fun _ => by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  have hD : Tendsto D atTop (𝓝 0) := signedAnchorFourierError_mean_tendsto (B := B)
    hb L K M h p hcap hsize hpos rate ε hε hrate hlim k e flip rank hrank ref 0 r hr hw
  have hP (m : ℕ) : MeasurePreserving P (μ m) (μ m) := signedPositiveSample_preserves B e flip p (rate m)
  have hU (m : ℕ) : Measurable (U m) := measurable_spatialAnchorValue (B := B) L M K h _ _ ref 0
  have hV (m : ℕ) : Measurable (V m) := measurable_spatialAnchorValue (B := B) L M K h rank _ _ 0
  have hu (m : ℕ) (z : RootedSignedSample b (n+3)) : ‖U m z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h _ (f m) ref 0 (fun t => (norm_midpointFourierPayoff _ _ t).le) z
  have hv (m : ℕ) (z : RootedSignedSample b (n+3)) : ‖V m z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank (f' m) _ 0 (fun t => (norm_midpointFourierPayoff _ _ t).le) z
  have hphase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hd (m : ℕ) : ENNReal.ofReal ‖C m - phase (ε m)*F m‖ ≤ D m := by
    let E z := U m (P z) - phase (ε m)*V m z
    have hpoint (z : RootedSignedSample b (n+3)) :
        ‖E z‖ = signedAnchorFourierError (B := B) L M K h k (ε m) e flip rank ref 0 z := by
      have hs : signedCellName e flip (0 : Site (n+3)) = 0 := by ext i; simp [signedCellName]
      simpa only [E,U,V,hs] using norm_spatialAnchorValue_signed_sub_eq
        (B := B) hb L M K h hsize hpos e flip rank ref 0 k (ε m) z
    have hUi : Integrable (fun z => U m (P z)) (μ m) := Integrable.of_bound
      ((hU m).comp (hP m).measurable).aestronglyMeasurable 1 (Eventually.of_forall fun z => hu m (P z))
    have hVi : Integrable (V m) (μ m) :=
      Integrable.of_bound (hV m).aestronglyMeasurable 1 (Eventually.of_forall (hv m))
    have hi : Integrable E (μ m) := hUi.sub (hVi.const_mul _)
    have he : (∫ z, E z ∂μ m) = C m - phase (ε m)*F m := by
      rw [integral_sub hUi (hVi.const_mul _),integral_const_mul]
      have hmap := integral_map (μ := μ m) (hP m).measurable.aemeasurable (hU m).aestronglyMeasurable
      rw [(hP m).map_eq] at hmap
      rw [← hmap]
    rw [← he]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm E)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp_rw [hpoint]
    exact le_rfl
  have hzero : Tendsto (fun m => C m-phase (ε m)*F m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hd)
    simpa only [Function.comp_def,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_zero] using
      ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp hh
  have hφ : Continuous phase := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul_const _)))
  have hφ₀ : Tendsto (fun m => phase (ε m) - 1) atTop (𝓝 0) := by
    have hh := ((hφ.tendsto 0).comp hlim).sub_const 1
    simpa only [phase,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self,Function.comp_def] using hh
  have hF (m : ℕ) : ‖F m‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall (hv m))).trans_eq (by simp)
  have hE : Tendsto (fun m => (phase (ε m)-1)*F m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu (m : ℕ) : ‖(phase (ε m)-1)*F m‖ ≤ ‖phase (ε m)-1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hF m)
    exact squeeze_zero (fun _ => norm_nonneg _) hu (by simpa only [norm_zero] using hφ₀.norm)
  have hfinal : Tendsto (fun m => C m-F m) atTop (𝓝 0) := by
    convert hzero.add hE using 1
    · funext m
      ring
    · simp
  have hratePos (m : ℕ) : 0 < (rate m:ℝ) := by rw [hrate]; exact sq_pos_of_pos (hε m)
  refine hfinal.congr fun m => congrArg₂ (·-·) ?_ ?_
  · exact integral_spatialAnchorValue_rank_port_eq (B := B) L M K h p (rate m) (hratePos m)
      (by omega) (rank ∘ S.symm) rank (hrank.comp S.symm.injective) hrank ref ref 0 (f m)
      (fun t => (norm_midpointFourierPayoff _ _ t).le)
  · exact integral_spatialAnchorValue_rank_port_eq (B := B) L M K h p (rate m) (hratePos m)
      (by omega) rank rank hrank hrank (g.port.symm ref) ref 0 (f' m)
      (fun t => (norm_midpointFourierPayoff _ _ t).le)

end LorentzMirror.Homogenization
