import LorentzMirror.Homogenization.PhysicalFluxCompactHessian

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The fixed-label measurable envelope for the actual compact
head-current Hessian remainder. -/
noncomputable def physicalFluxHessianEnvelope (L M K h : ℝ) (rank : State d → ℕ)
    (J : State d → RootedSignedSample b d → ℝ) (W : Finset (Site d))
    (z : RootedSignedSample b d) : ℝ≥0∞ :=
  let j (t : State d) := J t (observePositiveSigns rank z)
  (∑ a ∈ fluxDartWindow W, ((d : ℝ≥0∞) *
    RootedFluxPairing.departureCurrentSq (B := B) (L := L) (M := M) (K := K) (h := h) (rank := rank) J a z +
    ∑ i, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z))) +
  ∑ a ∈ fluxDartWindow W, a.elim
    (fun t => (d : ℝ≥0∞) * ENNReal.ofReal ((j t)^2) +
      ∑ i, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z))
    (fun _ => 0)

theorem physicalFluxHessianEnvelope_lintegral_le
    (L M K h p : ℝ) (rank : State d → ℕ) (rate : I)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (W : Finset (Site d)) (A C : ℝ≥0∞)
    (hA : ∀ (a : PhysicalDart d) (i : Fin d),
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A)
    (hcore : ∀ t, (∫⁻ z, ENNReal.ofReal ((J t z)^2) ∂positiveObservedLaw b d p rate rank) ≤ C)
    (hterm : ∀ t, (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J t z
      ∂positiveObservedLaw b d p rate rank) ≤ C) :
    (∫⁻ z, physicalFluxHessianEnvelope (B := B) L M K h rank J W z
      ∂rootedSignedLaw b d p rate) ≤
      (2 * (fluxDartWindow W).card : ℝ≥0∞) * ((d : ℝ≥0∞) * C + (d : ℝ≥0∞) * A) := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let obs := observePositiveSigns (b := b) rank
  have ho : MeasurePreserving obs μ ν := observePositiveSigns_preserves p rate rank
  let D := fluxDartWindow W
  let R (a : PhysicalDart d) (z : RootedSignedSample b d) :=
    RootedFluxPairing.departureCurrentSq (B := B) (L := L) (M := M) (K := K) (h := h) (rank := rank) J a z
  let F (a : PhysicalDart d) (z : RootedSignedSample b d) :=
    ∑ i, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
  let G (a : PhysicalDart d) (z : RootedSignedSample b d) :=
    ∑ i, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
  let T (a : PhysicalDart d) (z : RootedSignedSample b d) := (d : ℝ≥0∞) * R a z + F a z
  let H (a : PhysicalDart d) (z : RootedSignedSample b d) :=
    a.elim (fun t => (d : ℝ≥0∞) * ENNReal.ofReal ((J t (obs z))^2) + G a z) (fun _ => 0)
  have hJs (t : State d) : Measurable (fun z => ENNReal.ofReal ((J t z)^2)) :=
    ((hJ t).pow_const 2).ennreal_ofReal
  have hRs (t : State d) : Measurable (positiveObservedTerminalCurrentSq (B := B) L M K h J t) :=
    measurable_positiveObservedTerminalCurrentSq L M K h J hJ t
  have hmR (a : PhysicalDart d) : Measurable (R a) := by
    cases a with
    | inl t => exact (hJs t).comp ho.measurable
    | inr t => exact (hRs t).comp ho.measurable
  have hR (a : PhysicalDart d) : (∫⁻ z, R a z ∂μ) ≤ C := by
    cases a with
    | inl t =>
      change (∫⁻ z, ENNReal.ofReal ((J t (obs z))^2) ∂μ) ≤ C
      rw [← lintegral_map (hJs t) ho.measurable,ho.map_eq]
      exact hcore t
    | inr t =>
      change (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J t (obs z) ∂μ) ≤ C
      rw [← lintegral_map (hRs t) ho.measurable,ho.map_eq]
      exact hterm t
  have hFm (a : PhysicalDart d) (i : Fin d) : Measurable (fun z : RootedSignedSample b d =>
      ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)) :=
    (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal
  have hGm (a : PhysicalDart d) (i : Fin d) : Measurable (fun z : RootedSignedSample b d =>
      ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)) :=
    (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal
  have hmT (a : PhysicalDart d) : Measurable (T a) :=
    (measurable_const.mul (hmR a)).add (Finset.measurable_sum _ fun i _ => hFm a i)
  have hmH (a : PhysicalDart d) : Measurable (H a) := by
    cases a with
    | inl t =>
      exact (measurable_const.mul ((hJs t).comp ho.measurable)).add
        (Finset.measurable_sum _ fun i _ => hGm (.inl t) i)
    | inr _ => exact measurable_const
  let C' := (d : ℝ≥0∞) * C + (d : ℝ≥0∞) * A
  have hT (a : PhysicalDart d) : (∫⁻ z, T a z ∂μ) ≤ C' := by
    change (∫⁻ z, (d : ℝ≥0∞) * R a z + F a z ∂μ) ≤ C'
    have hm : Measurable (fun z => (d : ℝ≥0∞) * R a z) := measurable_const.mul (hmR a)
    rw [lintegral_add_left hm,lintegral_const_mul _ (hmR a)]
    dsimp only [F,C']
    rw [lintegral_finsetSum _ (fun i _ => hFm a i)]
    refine add_le_add (mul_le_mul' le_rfl (hR a)) ?_
    exact (Finset.sum_le_sum fun i _ => (hA a i).1).trans_eq (by simp [nsmul_eq_mul])
  have hH (a : PhysicalDart d) : (∫⁻ z, H a z ∂μ) ≤ C' := by
    cases a with
    | inr t => simp [H]
    | inl t =>
      change (∫⁻ z, (d : ℝ≥0∞) * R (.inl t) z + G (.inl t) z ∂μ) ≤ C'
      have hm : Measurable (fun z => (d : ℝ≥0∞) * R (.inl t) z) := measurable_const.mul (hmR (.inl t))
      rw [lintegral_add_left hm,lintegral_const_mul _ (hmR (.inl t))]
      dsimp only [G,C']
      rw [lintegral_finsetSum _ (fun i _ => hGm (.inl t) i)]
      refine add_le_add (mul_le_mul' le_rfl (hR (.inl t))) ?_
      exact (Finset.sum_le_sum fun i _ => (hA (.inl t) i).2).trans_eq (by simp [nsmul_eq_mul])
  change (∫⁻ z, (∑ a ∈ D, T a z) + ∑ a ∈ D, H a z ∂μ) ≤ (2 * D.card : ℝ≥0∞) * C'
  rw [lintegral_add_left (Finset.measurable_sum D fun a _ => hmT a),
    lintegral_finsetSum _ (fun a _ => hmT a),lintegral_finsetSum _ (fun a _ => hmH a)]
  refine (add_le_add (Finset.sum_le_sum fun a _ => hT a)
    (Finset.sum_le_sum fun a _ => hH a)).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul,two_mul,add_mul]

/-- The actual compact quotient-to-Hessian replacement is controlled
pointwise by the original-law current and jump envelope. -/
theorem RootedFluxPairing.scaledHeadHessianError_le
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z)
    (ψ : Space d → ℝ) (hψ : ContDiff ℝ 2 ψ) (C ε : ℝ) (hε : 0 < ε)
    (hC : ∀ v, ‖iteratedFDeriv ℝ 2 ψ v‖ ≤ C)
    (W : Finset (Site d)) (J : State d → RootedSignedSample b d → ℝ)
    (u : NamedCurrentVertex d → ℂ) (hu : ∀ y, ‖u y‖ ≤ 1)
    (hterm : ∀ a, u (.inr a) = 0)
    (hanti : ∀ a a', rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
        J a (observePositiveSigns rank z) + J a' (observePositiveSigns rank z) = 0) :
    let j e := P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e
    let R (e : RootedFluxArrow (B := B) L M K h rank z) :=
      let x := vertexPosition (P.network.tail e)
      let y := vertexPosition (P.network.head e)
      (j e : ℂ) * u (P.network.head e) * ((((ψ (ε • y) - ψ (ε • x))/ε -
        ∑ i, P.displacement i e * fderiv ℝ ψ (ε • x) (PiLp.single 2 i 1)) : ℝ) : ℂ)
    (ENNReal.ofReal ε)^d * ENNReal.ofReal ‖∑ e ∈ P.network.testedArrows (fluxVertexWindow W), R e‖ ≤
      (ENNReal.ofReal ε)^d * ENNReal.ofReal (C*ε) *
        physicalFluxHessianEnvelope (B := B) L M K h rank J W z := by
  intro j R
  let A := P.network.testedArrows (fluxVertexWindow W)
  let F (e : RootedFluxArrow (B := B) L M K h rank z) :=
    (P.inDart e).elim (fun _ => ENNReal.ofReal (|j e| *
      ‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^2)) (fun _ => 0)
  have hF : (∑ e ∈ A, F e) ≤ physicalFluxHessianEnvelope (B := B) L M K h rank J W z :=
    P.testedArrows_headCurrentFourth_le W J hanti
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hle (e : RootedFluxArrow (B := B) L M K h rank z) :
      ENNReal.ofReal ‖R e‖ ≤ ENNReal.ofReal (C*ε) * F e := by
    cases he : P.inDart e with
    | inr a =>
      have hh : P.network.head e = .inr a := by
        change namedCurrentVertex (P.inDart e) = _
        rw [he]
        rfl
      simp [R,hh,hterm,F,he]
    | inl a =>
      rw [show F e = ENNReal.ofReal (|j e| *
        ‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^2) by simp [F,he],
        ← ENNReal.ofReal_mul (mul_nonneg hC₀ hε.le)]
      exact ENNReal.ofReal_le_ofReal
        (P.smoothFluxHessian_quotient_error ψ hψ C hC ε hε e (j e) _ (hu _))
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc
    _ ≤ ∑ e ∈ A, ENNReal.ofReal ‖R e‖ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ e ∈ A, ENNReal.ofReal (C*ε) * F e := Finset.sum_le_sum fun e _ => hle e
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul' le_rfl hF


/-- The compact Hessian error is of order ε after the physical
volume normalization. The constant uses only the true original
departure/arrival moments and the original current-square bound. -/
theorem physicalFluxHessianEnvelope_scaled_lintegral_le
    (L M K h p : ℝ) (rank : State d → ℕ) (rate : I)
    (J : State d → RootedSignedSample b d → ℝ) (hJ : ∀ t, Measurable (J t))
    (W : Finset (Site d)) (A C V : ℝ≥0∞) (Q ε : ℝ)
    (hW : ((fluxDartWindow W).card : ℝ≥0∞) * (ENNReal.ofReal ε)^d ≤ V)
    (hA : ∀ (a : PhysicalDart d) (i : Fin d),
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A)
    (hcore : ∀ t, (∫⁻ z, ENNReal.ofReal ((J t z)^2) ∂positiveObservedLaw b d p rate rank) ≤ C)
    (hterm : ∀ t, (∫⁻ z, positiveObservedTerminalCurrentSq (B := B) L M K h J t z
      ∂positiveObservedLaw b d p rate rank) ≤ C) :
    (∫⁻ z, ((ENNReal.ofReal ε)^d * ENNReal.ofReal (Q*ε)) *
      physicalFluxHessianEnvelope (B := B) L M K h rank J W z ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal (Q*ε) * (2*V) * ((d : ℝ≥0∞) * C + (d : ℝ≥0∞) * A) := by
  let c := (ENNReal.ofReal ε)^d * ENNReal.ofReal (Q*ε)
  let F := physicalFluxHessianEnvelope (B := B) L M K h rank J W
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  change (∫⁻ z, c * F z ∂rootedSignedLaw b d p rate) ≤ _
  rw [lintegral_const_mul' c F hc]
  refine (mul_le_mul' le_rfl
    (physicalFluxHessianEnvelope_lintegral_le (B := B) L M K h p rank rate J hJ W A C hA hcore hterm)).trans ?_
  calc
    _ = ENNReal.ofReal (Q*ε) * (2 * (((fluxDartWindow W).card : ℝ≥0∞) *
          (ENNReal.ofReal ε)^d)) * ((d : ℝ≥0∞) * C + (d : ℝ≥0∞) * A) := by dsimp only [c]; ac_rfl
    _ ≤ _ := by gcongr


end LorentzMirror.Homogenization
