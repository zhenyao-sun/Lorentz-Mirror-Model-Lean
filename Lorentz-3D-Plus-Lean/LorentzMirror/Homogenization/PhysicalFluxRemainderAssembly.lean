import LorentzMirror.Homogenization.PhysicalFluxSmoothTest
import LorentzMirror.Homogenization.PhysicalFluxGrounding

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

/-- A continuous linear map applied to the actual coordinate
expansion of a Euclidean displacement. -/
theorem fluxContinuousLinearMap_apply_coordinates {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : Space d →L[ℝ] F) (a : Space d) :
    D a = ∑ i, a i • D (PiLp.single 2 i 1) := by
  have h : (∑ i, a i • PiLp.single 2 i (1 : ℝ)) = a := by
    ext i
    simp
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · exact fun h => (h (Finset.mem_univ _)).elim
  calc
    _ = D (∑ i, a i • PiLp.single 2 i (1 : ℝ)) := by rw [h]
    _ = _ := by simp

theorem fluxEuclidean_norm_le_sum_abs {d : ℕ} (a : Space d) : ‖a‖ ≤ ∑ i, |a i| := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg a) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (by decide : (2:ℕ) ≠ 0),EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using h

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

/-- The exact remainder in the tested terminal-current expansion,
bounded by the cubic jump and the actual cut-head displacement. -/
theorem smoothFluxRemainder_bound (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1) (φ : Space d → ℝ) (hφ : ContDiff ℝ 3 φ)
    (M₁ M₃ ε : ℝ) (hε : 0 ≤ ε) (hM₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ M₁)
    (hM₃ : ∀ v, ‖iteratedFDeriv ℝ 3 φ v‖ ≤ M₃)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    let x := P.network.tail e
    let y := P.network.head e
    let q v := ε • vertexPosition v
    let ψ i v := fderiv ℝ φ (q v) (PiLp.single 2 i 1)
    let u := P.harmonicValue f ref
    let u₀ := P.groundedValue f ref
    let a := vertexPosition y - vertexPosition x
    ‖2 * ((φ (q y) : ℂ) - (φ (q x) : ℂ)) * u y -
      ∑ i, (P.displacement i e : ℂ) *
        ((ε : ℂ) * (ψ i x : ℂ) + (ε : ℂ) * (ψ i y : ℂ)) * u₀ y‖ ≤
    M₃ * (ε^3 * ‖a‖^3) / 6 + 2 * M₁ * ε *
      ((P.inDart e).elim (fun _ => 0) (fun _ => ∑ i, |P.displacement i e|)) := by
  intro x y q ψ u u₀ a
  let α := fderiv ℝ φ (q x) (ε • a)
  let β := fderiv ℝ φ (q y) (ε • a)
  have hxy : q x + ε • a = q y := by
    dsimp only [q,a]
    rw [smul_sub,add_sub_cancel]
  have hAnd (v : NamedCurrentVertex d) :
      (fderiv ℝ φ (q v) (ε • a) : ℂ) =
        ∑ i, (P.displacement i e : ℂ) * ((ε : ℂ) * (ψ i v : ℂ)) := by
    rw [map_smul,fluxContinuousLinearMap_apply_coordinates]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change (ε : ℂ) * (((P.displacement i e : ℝ) : ℂ) * (ψ i v : ℂ)) =
        (P.displacement i e : ℂ) * ((ε : ℂ) * (ψ i v : ℂ))
      ring
  have hTr := smoothFlux_headTrapezoid_error φ hφ (q x) (ε • a) M₃ hM₃
    (u y) (u₀ x) (u₀ y) (P.norm_harmonicValue_le f ref hf y)
  dsimp only at hTr
  rw [hxy] at hTr
  change ‖2 * ((φ (q y) : ℂ) - (φ (q x) : ℂ)) * u y -
    ((α : ℂ) * (u₀ y - u₀ x) + ((α : ℂ) * u₀ x + (β : ℂ) * u₀ y))‖ ≤
    M₃ * ‖ε • a‖^3 / 6 + (|α| + |β|) * ‖u y - u₀ y‖ at hTr
  have hsum : ((α : ℂ) * (u₀ y - u₀ x) + ((α : ℂ) * u₀ x + (β : ℂ) * u₀ y)) =
      ∑ i, (P.displacement i e : ℂ) *
        ((ε : ℂ) * (ψ i x : ℂ) + (ε : ℂ) * (ψ i y : ℂ)) * u₀ y := by
    rw [show (α : ℂ) * (u₀ y-u₀ x) + ((α : ℂ)*u₀ x + (β : ℂ)*u₀ y) =
      ((α : ℂ) + (β : ℂ))*u₀ y by ring,show (α : ℂ) = _ from hAnd x,
      show (β : ℂ) = _ from hAnd y,← Finset.sum_add_distrib,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε,mul_pow] at hTr
  refine hTr.trans (add_le_add_right ?_ _)
  have hnorm : ‖a‖ ≤ ∑ i, |P.displacement i e| := fluxEuclidean_norm_le_sum_abs a
  have hop (v : NamedCurrentVertex d) :
      |fderiv ℝ φ (q v) (ε • a)| ≤ M₁ * (ε * ∑ i, |P.displacement i e|) := by
    change ‖fderiv ℝ φ (q v) (ε • a)‖ ≤ _
    refine ((fderiv ℝ φ (q v)).le_opNorm (ε • a)).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hε]
    exact mul_le_mul (hM₁ (q v)) (mul_le_mul_of_nonneg_left hnorm hε) (by positivity) ((norm_nonneg _).trans (hM₁ (q v)))
  have hU := P.head_grounding_le f ref hf e
  change ‖u y-u₀ y‖ ≤ (namedCurrentVertex (P.inDart e)).elim (fun _ => 0)
    (fun t => if sampleCut z.1 (physicalBond t) = true then 1 else 0) at hU
  cases he : P.inDart e with
  | inl v =>
    rw [he] at hU
    have hz : ‖u y-u₀ y‖ = 0 := le_antisymm hU (norm_nonneg _)
    simp [hz]
  | inr t =>
    have hU' : ‖u y-u₀ y‖ ≤ 1 := hU.trans (by simp only [he,namedCurrentVertex,Sum.elim_inr]; split <;> norm_num)
    calc
      _ ≤ |α|+|β| := mul_le_of_le_one_right (by positivity) hU'
      _ ≤ _ := (add_le_add (hop x) (hop y)).trans_eq (by simp only [Sum.elim_inr]; ring)

/-- Apply the cubic and cut-head envelopes to the exact remainder
of the compact physical tested identity. -/
theorem smoothFluxRemainder_sum_le (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1) (φ : Space d → ℝ) (hφ : ContDiff ℝ 3 φ)
    (M₁ M₃ ε : ℝ) (hε : 0 ≤ ε) (hM₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ M₁)
    (hM₃ : ∀ v, ‖iteratedFDeriv ℝ 3 φ v‖ ≤ M₃) (W : Finset (Site d))
    (hcharge : ∀ (e : RootedFluxArrow (B := B) L M K h rank z) (t : State d),
      P.inDart e = .inr t → fluxGroundingDeparture (B := B) L M K h rank e.val.val z) :
    let A := P.network.testedArrows (fluxVertexWindow W)
    let q v := ε • vertexPosition v
    let ψ i v := fderiv ℝ φ (q v) (PiLp.single 2 i 1)
    let u := P.harmonicValue f ref
    let u₀ := P.groundedValue f ref
    let R (e : RootedFluxArrow (B := B) L M K h rank z) :=
      let x := P.network.tail e
      let y := P.network.head e
      2 * ((φ (q y) : ℂ) - (φ (q x) : ℂ)) * u y -
        ∑ i, (P.displacement i e : ℂ) * ((ε : ℂ) * (ψ i x : ℂ) + (ε : ℂ) * (ψ i y : ℂ)) * u₀ y
    ENNReal.ofReal ‖∑ e ∈ A, R e‖ ≤
      ENNReal.ofReal (M₃/6 * ε^3) * (2 * (fluxDartWindow W).card + d * ∑ i,
        testedFluxCoordinateBudget (B := B) L M K h rank (fluxDartWindow W) i 4 z) +
      ENNReal.ofReal (2*M₁*ε) * ∑ i,
        testedFluxGroundingBudget (B := B) L M K h rank (fluxDartWindow W) i z := by
  intro A q ψ u u₀ R
  have hM₁' : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₃' : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0)
  let C (e : RootedFluxArrow (B := B) L M K h rank z) :=
    ‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^3
  let T (e : RootedFluxArrow (B := B) L M K h rank z) :=
    (P.inDart e).elim (fun _ => 0) (fun _ => ∑ i, |P.displacement i e|)
  have hT (e : RootedFluxArrow (B := B) L M K h rank z) : 0 ≤ T e := by
    cases he : P.inDart e
    · simp [T,he]
    · simpa only [T,he,Sum.elim_inr] using (Finset.sum_nonneg fun i _ => abs_nonneg (P.displacement i e))
  have hsplit (e : RootedFluxArrow (B := B) L M K h rank z) :
      ENNReal.ofReal (T e) = ∑ i, (P.inDart e).elim (fun _ => 0)
        (fun _ => ENNReal.ofReal |P.displacement i e|) := by
    cases he : P.inDart e
    · simp [T,he]
    · simp only [T,he,Sum.elim_inr]
      exact ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ ENNReal.ofReal (∑ e ∈ A, ‖R e‖) := ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ENNReal.ofReal (∑ e ∈ A, ((M₃/6 * ε^3) * C e + (2*M₁*ε) * T e)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Finset.sum_le_sum
      intro e _
      have hR := P.smoothFluxRemainder_bound f ref hf φ hφ M₁ M₃ ε hε hM₁ hM₃ e
      change ‖R e‖ ≤ M₃ * (ε^3 * C e) / 6 + 2 * M₁ * ε * T e at hR
      exact hR.trans_eq (by ring)
    _ = ENNReal.ofReal (M₃/6 * ε^3) * (∑ e ∈ A, ENNReal.ofReal (C e)) +
          ENNReal.ofReal (2*M₁*ε) * (∑ i, ∑ e ∈ A, (P.inDart e).elim (fun _ => 0)
            (fun _ => ENNReal.ofReal |P.displacement i e|)) := by
      have hc (e : RootedFluxArrow (B := B) L M K h rank z) : 0 ≤ C e := by unfold C; positivity
      have h₁ : 0 ≤ 2*M₁*ε := by positivity
      have h₃ : 0 ≤ M₃/6 * ε^3 := by positivity
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => add_nonneg
        (mul_nonneg h₃ (hc e)) (mul_nonneg h₁ (hT e)))]
      have hterm (e : RootedFluxArrow (B := B) L M K h rank z) :
          ENNReal.ofReal ((M₃/6 * ε^3) * C e + (2*M₁*ε) * T e) =
          ENNReal.ofReal (M₃/6 * ε^3) * ENNReal.ofReal (C e) +
            ENNReal.ofReal (2*M₁*ε) * ENNReal.ofReal (T e) := by
        rw [ENNReal.ofReal_add (mul_nonneg h₃ (hc e)) (mul_nonneg h₁ (hT e)),
          ENNReal.ofReal_mul h₃,ENNReal.ofReal_mul h₁]
      simp only [hterm,Finset.sum_add_distrib,← Finset.mul_sum,hsplit]
      rw [Finset.sum_comm (s := A) (t := Finset.univ)]
    _ ≤ _ := by
      apply add_le_add
      · gcongr
        exact P.testedFluxCubic_sum_le W
      · gcongr with i _
        exact P.testedArrows_grounding_le W i hcharge

end RootedFluxPairing

/-- A common measurable upper bound for the normalized absolute
Taylor and grounding remainder on the original signed sample. -/
noncomputable def testedFluxRemainderEnvelope (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (M₁ M₃ ε : ℝ) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  ENNReal.ofReal (M₃/6) * ENNReal.ofReal (ε^(d-2)*ε^3) *
    (2 * (fluxDartWindow W).card + d * ∑ i,
      testedFluxCoordinateBudget (B := B) L M K h rank (fluxDartWindow W) i 4 z) +
  ENNReal.ofReal (2*M₁) * ENNReal.ofReal (ε^(d-2)*ε) *
    ∑ i, testedFluxGroundingBudget (B := B) L M K h rank (fluxDartWindow W) i z

/-- The normalized remainder of the exact tested flux identity is
dominated pointwise by its measurable original-law envelope. -/
theorem RootedFluxPairing.scaledSmoothFluxRemainder_le (f : State d → ℂ) (ref : Port d)
    (hf : ∀ a, ‖f a‖ ≤ 1) (φ : Space d → ℝ) (hφ : ContDiff ℝ 3 φ)
    (M₁ M₃ ε : ℝ) (hε : 0 ≤ ε) (hM₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ M₁)
    (hM₃ : ∀ v, ‖iteratedFDeriv ℝ 3 φ v‖ ≤ M₃) (W : Finset (Site d))
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z)
    (hcharge : ∀ (e : RootedFluxArrow (B := B) L M K h rank z) (t : State d),
      P.inDart e = .inr t → fluxGroundingDeparture (B := B) L M K h rank e.val.val z) :
    let A := P.network.testedArrows (fluxVertexWindow W)
    let q v := ε • RootedFluxPairing.vertexPosition v
    let ψ i v := fderiv ℝ φ (q v) (PiLp.single 2 i 1)
    let u := P.harmonicValue f ref
    let u₀ := P.groundedValue f ref
    let R (e : RootedFluxArrow (B := B) L M K h rank z) :=
      let x := P.network.tail e
      let y := P.network.head e
      2 * ((φ (q y) : ℂ) - (φ (q x) : ℂ)) * u y -
        ∑ i, (P.displacement i e : ℂ) * ((ε : ℂ) * (ψ i x : ℂ) + (ε : ℂ) * (ψ i y : ℂ)) * u₀ y
    ENNReal.ofReal (ε^(d-2)) * ENNReal.ofReal ‖∑ e ∈ A, R e‖ ≤
      testedFluxRemainderEnvelope (B := B) L M K h rank W M₁ M₃ ε z := by
  intro A q ψ u u₀ R
  have hM₁' : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₃' : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0)
  refine (mul_le_mul' (le_refl (ENNReal.ofReal (ε^(d-2))))
    (P.smoothFluxRemainder_sum_le f ref hf φ hφ M₁ M₃ ε hε hM₁ hM₃ W hcharge)).trans_eq ?_
  unfold testedFluxRemainderEnvelope
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M₃/6),ENNReal.ofReal_mul (by positivity : 0 ≤ 2*M₁),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ε^(d-2)),ENNReal.ofReal_mul (by positivity : 0 ≤ ε^(d-2)),
    mul_add]
  ac_rfl

/-- On one common compact window, the original-law expectation of
the exact flux Taylor and grounding envelope tends to zero at the
explicit cubic and cut scales. -/
theorem testedFluxRemainderEnvelope_lintegral_le (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (rate : I) {ε : ℝ} (hε : 0 < ε)
    (hrate : (rate : ℝ) = ε^2) (hd : 2 ≤ d)
    (W : Finset (Site d)) (V : ℝ≥0∞)
    (hW : ((fluxDartWindow W).card : ℝ≥0∞) * (ENNReal.ofReal ε)^d ≤ V)
    (M₁ M₃ : ℝ) (A : ℝ≥0∞)
    (hA : ∀ (a : PhysicalDart d) (i : Fin d),
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
    (∫⁻ z, testedFluxRemainderEnvelope (B := B) L M K h rank W M₁ M₃ ε z
      ∂rootedSignedLaw b d p rate) ≤
    ENNReal.ofReal (M₃/6) * (ENNReal.ofReal ε * V * (2 + d * (d * (2 * A)))) +
    ENNReal.ofReal (2*M₁) * d *
      ((ENNReal.ofReal ε) ^ (1/2 : ℝ) * (2 * V * (A ^ (1/4 : ℝ) *
        (1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞) ^ (3/4 : ℝ)))) := by
  classical
  let μ := rootedSignedLaw b d p rate
  let D := fluxDartWindow W
  let C (z : RootedSignedSample b d) := 2 * D.card + d * ∑ i,
    testedFluxCoordinateBudget (B := B) L M K h rank D i 4 z
  let G i := testedFluxGroundingBudget (B := B) (b := b) L M K h rank D i
  have hc (i : Fin d) : Measurable (testedFluxCoordinateBudget (B := B) (b := b) L M K h rank D i 4) :=
    (Finset.measurable_sum D fun a _ =>
      (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal).add
      (Finset.measurable_sum D fun a _ =>
        (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal)
  have hm : Measurable C := measurable_const.add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => hc i))
  have hg (i : Fin d) : Measurable (G i) :=
    (Finset.measurable_sum D fun a _ =>
      (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 1).ennreal_ofReal.indicator
        (measurableSet_fluxGroundingDeparture L M K h rank a)).add
      (Finset.measurable_sum D fun a _ =>
        (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 1).ennreal_ofReal.indicator
          (measurableSet_fluxGroundingArrival a))
  let s₃ := ENNReal.ofReal (ε^(d-2)*ε^3)
  let s₁ := ENNReal.ofReal (ε^(d-2)*ε)
  change (∫⁻ z, ENNReal.ofReal (M₃/6) * s₃ * C z + ENNReal.ofReal (2*M₁) * s₁ *
      (∑ i, G i z) ∂μ) ≤ _
  have hfirst : Measurable (fun z => ENNReal.ofReal (M₃/6) * s₃ * C z) := measurable_const.mul hm
  rw [lintegral_add_left hfirst,lintegral_const_mul _ hm,
    lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hg i),lintegral_finsetSum _ (fun i _ => hg i)]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul' le_rfl (scaledFluxCompactCubicBudget L M K h rank p rate hε hd W V hW A hA)
  · let K₀ := (ENNReal.ofReal ε) ^ (1/2 : ℝ) * (2 * V * (A ^ (1/4 : ℝ) *
        (1 + Fintype.card (WalkCellPort d B) : ℝ≥0∞) ^ (3/4 : ℝ)))
    have hG (i : Fin d) : s₁ * (∫⁻ z, G i z ∂μ) ≤ K₀ :=
      scaledFluxCompactGroundingBudget L M K h p rank hr hb rate hε hrate hd W V hW i A (fun a => hA a i)
    change ENNReal.ofReal (2*M₁) * s₁ * (∑ i, ∫⁻ z, G i z ∂μ) ≤ ENNReal.ofReal (2*M₁) * d * K₀
    rw [mul_assoc,mul_assoc,Finset.mul_sum]
    gcongr
    calc
      _ ≤ ∑ _i : Fin d, K₀ := Finset.sum_le_sum fun i _ => hG i
      _ = _ := by simp [nsmul_eq_mul]

end LorentzMirror.Homogenization
