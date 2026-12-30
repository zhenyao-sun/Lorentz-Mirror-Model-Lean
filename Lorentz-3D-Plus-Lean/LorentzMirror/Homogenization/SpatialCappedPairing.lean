import LorentzMirror.Homogenization.SpatialCappedTestedLetter

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

theorem norm_cappedPhysicalLetterTerm_le
    (L M K h : ℝ) (rank : State d → ℕ) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (i : Fin d) (J : ℕ) (word : OriginalRouteWord d)
    (a : OriginalRouteLetter d) (first : Bool) (Z : RootedSignedSample b d → ℂ)
    (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d) (z : RootedSignedSample b d) :
    ‖cappedPhysicalLetterTerm (B := B) L M K h rank ε k i J word a first Z x z‖ ≤ 2/ε := by
  unfold cappedPhysicalLetterTerm
  dsimp only
  rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le]
  refine (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (hZb z) (norm_nonneg _) ?_)).trans ?_
  · apply norm_cappedLetterCoefficient_le
  · exact div_le_div_of_nonneg_right (norm_rootedGroundedWalkGradient_le (B := B) L M K h rank _
      (fun a => (norm_midpointFourierPayoff k ε a).le) _ z) hε.le

theorem measurable_cappedPhysicalLetterTerm
    (L M K h : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ)
    (k : Space d) (i : Fin d) (J : ℕ) (word : OriginalRouteWord d)
    (a : OriginalRouteLetter d) (first : Bool) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (x : Space d) :
    Measurable (cappedPhysicalLetterTerm (B := B) L M K h rank ε k i J word a first Z x) := by
  let q : Site d := fun j => ⌊x j / (ε * B)⌋
  have hc := (measurable_of_finite (cappedLetterCoefficient a first)).comp
    (((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).measurable_positive
      (B := B) L M K h).comp (((shiftPositiveTape_preserves (B := B) (b := b) p rate q).measurable).comp
        (measurable_observePositiveSigns rank)))
  have hg := (measurable_rootedGroundedWalkGradient (B := B) (b := b) L M K h rank
    (midpointFourierPayoff k ε) (shiftDart (cellOffset B q) (cappedLetterSlot B a first))).div_const (ε : ℂ)
  exact (hZ.mul hc).mul hg

/-- Bounded compact-window weights can be integrated before summing
the finite capped letter terms. -/
theorem integrable_cappedPhysicalLetterPairing
    (L M K h : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (i : Fin d) (J : ℕ) (word : OriginalRouteWord d)
    (a : OriginalRouteLetter d) (first : Bool) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) :
    Integrable (fun x => ψ x * star (∫ z, cappedPhysicalLetterTerm (B := B) L M K h rank ε
      k i J word a first Z x z ∂rootedSignedLaw b d p rate)) τ := by
  let D := cappedAnchorLetterPartition (B := B) (b := b) L M K h 0 i J word a
  let μ := rootedSignedLaw b d p rate
  let F (x : Space d) := ∫ z, cappedPhysicalLetterTerm (B := B) L M K h rank ε k i J word a first Z x z ∂μ
  have he (x : Space d) : (∑ s : Bool × Bool, cappedLetterCoefficient a first s *
      spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k (cappedLetterSlot B a first) Z (x,s)) = F x :=
    spatialDepartureAtomExpectation_pairing (B := B) D L M K h rank p rate ε hε k (cappedLetterSlot B a first)
      Z hZ hZb x (cappedLetterCoefficient a first)
  have hA (s : Bool × Bool) : Measurable (fun x =>
      spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k (cappedLetterSlot B a first) Z (x,s)) :=
    (measurable_spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k (cappedLetterSlot B a first)
      Z).comp (measurable_id.prodMk measurable_const)
  have hmeas : Measurable (fun x => ∑ s : Bool × Bool, cappedLetterCoefficient a first s *
      spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k (cappedLetterSlot B a first) Z (x,s)) :=
    Finset.measurable_fun_sum _ fun s _ => measurable_const.mul (hA s)
  have hF : Measurable F := (funext he : (fun x => ∑ s : Bool × Bool, cappedLetterCoefficient a first s *
    spatialDepartureAtomExpectation (B := B) D L M K h rank p rate ε k (cappedLetterSlot B a first) Z (x,s)) = F) ▸ hmeas
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  have hFb (x : Space d) : ‖F x‖ ≤ 2/ε := by
    have hh := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun z =>
      norm_cappedPhysicalLetterTerm_le (B := B) L M K h rank ε hε k i J word a first Z hZb x z)
    simpa only [F,probReal_univ,mul_one] using hh
  apply Integrable.of_bound (hψ.mul (Complex.continuous_conj.measurable.comp hF)).aestronglyMeasurable
    (Mψ * (2/ε))
  exact Eventually.of_forall fun x => by
    change ‖ψ x * star (F x)‖ ≤ _
    rw [norm_mul,norm_star]
    exact mul_le_mul (hψb x) (hFb x) (norm_nonneg _) ((norm_nonneg _).trans (hψb x))

set_option maxHeartbeats 900000 in
/-- The total capped physical comparison tested at a spatial point is
the finite sum over actual possible words, actual relative letters,
and their two endpoint slots. This is an exact original-law identity. -/
theorem cappedAnchorExpectation_eq_finite_letter_pairings
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (i : Fin d) (J : ℕ) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) (x : Space d) :
    let μ := rootedSignedLaw b d p rate
    let W := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
    let q : Site d := fun j => ⌊x j / (ε * B)⌋
    (∫ z, Z z * exposedCappedAnchorIntegral (B := B) L M K h rank (midpointFourierPayoff k ε)
      ε q i J z ∂μ) =
        ∑ w ∈ W, ∑ j : Fin w.length,
          ((∫ z, cappedPhysicalLetterTerm (B := B) L M K h rank ε k i J w w[j] true Z x z ∂μ) +
            ∫ z, cappedPhysicalLetterTerm (B := B) L M K h rank ε k i J w w[j] false Z x z ∂μ) := by
  intro μ W q
  let T (w : OriginalRouteWord d) (a : OriginalRouteLetter d) (t : Bool) :=
    cappedPhysicalLetterTerm (B := B) L M K h rank ε k i J w a t Z x
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  have hT (w : OriginalRouteWord d) (a : OriginalRouteLetter d) (t : Bool) : Integrable (T w a t) μ :=
    Integrable.of_bound
      (measurable_cappedPhysicalLetterTerm (B := B) L M K h rank p rate ε k i J w a t Z hZ x).aestronglyMeasurable
      (2/ε) (Eventually.of_forall fun z =>
        norm_cappedPhysicalLetterTerm_le (B := B) L M K h rank ε hε k i J w a t Z hZb x z)
  let V (w : OriginalRouteWord d) (j : Fin w.length) (z : RootedSignedSample b d) :=
    T w w[j] true z + T w w[j] false z
  have hV (w : OriginalRouteWord d) (j : Fin w.length) : Integrable (V w j) μ :=
    (hT _ _ true).add (hT _ _ false)
  let H (w : OriginalRouteWord d) (z : RootedSignedSample b d) := ∑ j, V w j z
  have hH (w : OriginalRouteWord d) : Integrable (H w) μ :=
    integrable_finsetSum _ fun j _ => hV w j
  have he (w : OriginalRouteWord d) :
      (∑ j : Fin w.length, ((∫ z, T w w[j] true z ∂μ) + ∫ z, T w w[j] false z ∂μ)) =
        ∫ z, H w z ∂μ := by
    rw [show (∫ z, H w z ∂μ) = ∫ z, (∑ j : Fin w.length, V w j z) ∂μ from rfl]
    rw [integral_finsetSum (f := V w) Finset.univ (fun j _ => hV w j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (integral_add (hT w w[j] true) (hT w w[j] false)).symm
  change _ = ∑ w ∈ W, ∑ j : Fin w.length, ((∫ z, T w w[j] true z ∂μ) + ∫ z, T w w[j] false z ∂μ)
  rw [Finset.sum_congr rfl (fun w _ => he w),← integral_finsetSum (f := H) W (fun w _ => hH w)]
  apply integral_congr_ae
  filter_upwards [ae_exposedCappedAnchorIntegral_reindex (B := B) L M K h rank hr hb p rate hpos
    (midpointFourierPayoff k ε) ε i J] with z hz
  rw [hz q,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [H]
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [V,T,cappedPhysicalLetterTerm,cappedLetterSlot,cappedLetterCoefficient,ite_true,ite_false,
    Bool.false_eq_true,shiftDart,Sum.map_inl,mul_add]
  congr 1 <;> exact (mul_assoc _ _ _).symm

end LorentzMirror.Homogenization
