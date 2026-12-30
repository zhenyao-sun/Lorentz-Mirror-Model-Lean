import LorentzMirror.Homogenization.SpatialAnchorWindowCard
import LorentzMirror.Homogenization.SpatialCappedPairing
import LorentzMirror.Homogenization.SpatialDepartureShift

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The exposed finite word has finite mean at each positive rate,
with the same original law and any bounded measurable multiplier. -/
theorem integrable_exposedCappedAnchorIntegral
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (q : Site d) (i : Fin d) (J : ℕ) :
    Integrable (exposedCappedAnchorIntegral (B := B) L M K h rank (midpointFourierPayoff k ε)
      ε q i J) (rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let W := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
  let x : Space d := (ε * (B : ℝ)) • realSite q
  have hεB : 0 < ε * (B : ℝ) := mul_pos hε (by exact_mod_cast NeZero.pos B)
  have hx : (fun j => ⌊x j / (ε * B)⌋) = q := by
    have hh := spatialFloorCell_add_offset (0 : Space d) q (ε * B) hεB
    funext j
    simpa [x,Pi.add_apply] using congrFun hh j
  let T (w : OriginalRouteWord d) (a : OriginalRouteLetter d) (side : Bool) :=
    cappedPhysicalLetterTerm (B := B) (b := b) L M K h rank ε k i J w a side (fun _ => 1) x
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  have hT (w : OriginalRouteWord d) (a : OriginalRouteLetter d) (side : Bool) : Integrable (T w a side) μ :=
    Integrable.of_bound
      (measurable_cappedPhysicalLetterTerm (B := B) L M K h rank p rate ε k i J w a side _ measurable_const x).aestronglyMeasurable
      (2/ε) (Eventually.of_forall fun z =>
        norm_cappedPhysicalLetterTerm_le (B := B) L M K h rank ε hε k i J w a side _ (by simp) x z)
  let F (z : RootedSignedSample b d) :=
    ∑ w ∈ W, ∑ j : Fin w.length, (T w w[j] true z + T w w[j] false z)
  have hF : Integrable F μ := integrable_finsetSum _ fun w _ =>
    integrable_finsetSum (Finset.univ : Finset (Fin w.length)) fun j _ => (hT _ _ true).add (hT _ _ false)
  refine hF.congr ?_
  filter_upwards [ae_exposedCappedAnchorIntegral_reindex (B := B) L M K h rank hr hb p rate hpos
    (midpointFourierPayoff k ε) ε i J] with z hz
  rw [hz q]
  unfold F
  apply Finset.sum_congr rfl
  intro w _
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp [T,cappedPhysicalLetterTerm,hx,cappedLetterSlot,cappedLetterCoefficient,shiftDart]

/-- The full normalized positive anchor difference has an actual
uniform-in-space cap error in mean. The physical window has the same
cardinality at every observation cell. -/
theorem exposedCappedAnchorIntegral_uniform_error_le {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space (n+3)) (ref : Port (n+3)) (q : Site (n+3)) (i : Fin (n+3)) (J : ℕ)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    let q' := q + Port.displacement (i,true)
    let μ := rootedSignedLaw b (n+3) p rate
    let T := ((anchorWindowSites B (0 : Site (n+3)) (2*b^J)).card : ℝ≥0∞)
    let f := midpointFourierPayoff k ε
    let u (z : RootedSignedSample b (n+3)) (a : Site (n+3)) :=
      chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f (.inl (a,ref))
    let Δ (z : RootedSignedSample b (n+3)) :=
      (u z (neighborAnchorSite (B := B) L M K h q' z) -
        u z (neighborAnchorSite (B := B) L M K h q z)) / (ε : ℂ)
    (∫⁻ z, ENNReal.ofReal ‖Δ z - exposedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z‖ ∂μ) ≤
      (∑' j, neighborAnchorHeightBudget (B := B) (b := b) (0 : Site (n+3)) r (J+j)) +
        (2*T*(n+3 : ℕ) + 4*T^2*(n+3 : ℕ)) * ENNReal.ofReal ε := by
  intro q' μ T f u Δ
  have hb' : 1 < b := by omega
  have hrate' : 0 < (rate : ℝ) := by rw [hrate]; exact pow_pos hε _
  let E := exposedCappedAnchorIntegral (B := B) (b := b) L M K h rank f ε q i J
  let H := stoppedCappedAnchorIntegral (B := B) (b := b) L M K h rank f ε q i J
  have hE : Integrable E μ := integrable_exposedCappedAnchorIntegral (B := B) L M K h rank hr hb'
    p rate hrate' ε hε k q i J
  let X := anchorWindowInterruption (b := b) B q (2*b^J)
  have hX : MeasurableSet X := measurableSet_anchorWindowInterruption q _
  have hread : H =ᵐ[μ] Xᶜ.indicator E := by
    filter_upwards [ae_stoppedCappedAnchorIntegral_eq_departureCoefficients (B := B)
      L M K h rank hr hb' p rate hrate' f ε q i J] with z hz
    by_cases hc : z ∈ X
    · simp [H,stoppedCappedAnchorIntegral,show z ∈ anchorWindowInterruption B q (2*b^J) from hc,hc]
    · have hnot : z ∉ anchorWindowInterruption B q (2*b^J) := hc
      rw [Set.indicator_of_mem (Set.mem_compl hc)]
      cases hw : cappedOriginalAnchorWord (B := B) L M K h q i J (forgetRootedCuts z) with
      | none => simp [H,E,stoppedCappedAnchorIntegral,exposedCappedAnchorIntegral,hw,hnot]
      | some word =>
        change stoppedCappedAnchorIntegral (B := B) L M K h rank f ε q i J z = _
        rw [hz word hw hnot]
        simp [E,exposedCappedAnchorIntegral,hw]
  have hH : Integrable H μ := (hE.indicator hX.compl).congr (Filter.EventuallyEq.symm hread)
  have h₁ := stoppedCappedAnchorIntegral_error_le (B := B) hb L K M h p hcap hsize hpos
    rank hr rate ε hε hrate k ref q i J r hrsmall w
  have h₂ := exposedCappedAnchorIntegral_error_le (B := B) L M K h rank hr hb' p rate ε hε hrate
    f (fun t => (norm_midpointFourierPayoff k ε t).le) q i J
  have h₃ : (∫⁻ z, ENNReal.ofReal ‖H z - E z‖ ∂μ) = ∫⁻ z, ENNReal.ofReal ‖E z - H z‖ ∂μ := by
    simp only [norm_sub_rev]
  change (∫⁻ z, ENNReal.ofReal ‖Δ z - E z‖ ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal ‖Δ z - H z‖ + ENNReal.ofReal ‖H z - E z‖) ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal ‖Δ z - E z‖ ≤ ENNReal.ofReal ‖Δ z - H z‖ + ENNReal.ofReal ‖H z - E z‖
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [sub_add_sub_cancel] using norm_add_le (Δ z - H z) (H z - E z)
    _ = (∫⁻ z, ENNReal.ofReal ‖Δ z - H z‖ ∂μ) + ∫⁻ z, ENNReal.ofReal ‖H z - E z‖ ∂μ :=
      lintegral_add_right' _ ((hH.sub hE).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal)
    _ ≤ _ := by
      rw [h₃]
      refine (add_le_add h₁ h₂).trans_eq ?_
      simp only [T,anchorWindowSites_card_eq_at_zero,neighborAnchorHeightBudget_eq_at_zero,add_mul,add_assoc]

end LorentzMirror.Homogenization
