import LorentzMirror.Homogenization.PhysicalFluxProductApproximation
import LorentzMirror.Homogenization.PhysicalFluxProductObservation

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The zero-law cancellation turns the actual current–displacement
cell approximation into an approximately centered single cylinder,
as required by the original signed block-average limit. -/
theorem exists_centeredCellProductDepartureCylinder {Q : Type*} [Fintype Q]
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I)
    (D₀ J₀ : Q → RootedZeroSignedSample b d → ℝ)
    (D J : ℕ → Q → RootedSignedSample b d → ℝ)
    (hD₀ : ∀ q, Measurable (D₀ q)) (hJ₀ : ∀ q, Measurable (J₀ q))
    (hD : ∀ n q, Measurable (D n q)) (hJ : ∀ n q, Measurable (J n q))
    (A U : ℝ≥0∞) (hA : A ≠ ∞) (hU : U ≠ ∞)
    (hDA₀ : ∀ q, eLpNorm (D₀ q) 2 (zeroObservedLaw b d p rank) ≤ A)
    (hJU₀ : ∀ q, eLpNorm (J₀ q) 2 (zeroObservedLaw b d p rank) ≤ U)
    (hDA : ∀ n q, eLpNorm (D n q) 2 (positiveObservedLaw b d p (rates n) rank) ≤ A)
    (hJU : ∀ n q, eLpNorm (J n q) 2 (positiveObservedLaw b d p (rates n) rank) ≤ U)
    (hApprox : ∀ (ρ : ℝ), 0 < ρ → ∀ q,
      ∃ F G : RealDepartureCylinder b d,
        eLpNorm (D₀ q - F.zeroObserved (B := B) L M K h) 2
          (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (2*ρ) ∧
        eLpNorm (J₀ q - G.zeroObserved (B := B) L M K h) 2
          (zeroObservedLaw b d p rank) ≤ ENNReal.ofReal (2*ρ) ∧
        ∀ᶠ n in atTop,
          eLpNorm (D n q - F.positiveObserved (B := B) L M K h) 2
            (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2*ρ) ∧
          eLpNorm (J n q - G.positiveObserved (B := B) L M K h) 2
            (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2*ρ))
    (hm : (∫ z, ∑ q, D₀ q z * J₀ q z ∂zeroObservedLaw b d p rank) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : RealDepartureCylinder b d, 0 ≤ C.bound ∧
      |(∫ z, C.zeroObserved (B := B) L M K h z ∂zeroObservedLaw b d p rank)| ≤ η ∧
      ∀ᶠ n in atTop,
        (∫ z, |(∑ q, D n q z * J n q z) - C.positiveObserved (B := B) L M K h z|
          ∂positiveObservedLaw b d p (rates n) rank) ≤ η := by
  obtain ⟨C,hC,h₀,hp⟩ := exists_cellProductDepartureCylinder (B := B) L M K h p rank rates
    D₀ J₀ D J hD₀ hJ₀ hD hJ A U hA hU hDA₀ hJU₀ hDA hJU (fun e he q => by
      let ρ := if e = ∞ then (1 : ℝ) else e.toReal / 2
      have hρ : 0 < ρ := by
        unfold ρ
        split
        · norm_num
        · exact div_pos (ENNReal.toReal_pos he.ne' ‹e ≠ ∞›) (by norm_num)
      have heρ : ENNReal.ofReal (2*ρ) ≤ e := by
        unfold ρ
        split
        · exact le_top.trans_eq ‹e = ∞›.symm
        · rw [show 2 * (e.toReal / 2) = e.toReal by ring, ENNReal.ofReal_toReal ‹e ≠ ∞›]
      obtain ⟨F,G,hF,hG,hR⟩ := hApprox ρ hρ q
      exact ⟨F,G,hF.trans heρ,hG.trans heρ,hR.mono fun _ hz => ⟨hz.1.trans heρ,hz.2.trans heρ⟩⟩)
    η hη
  refine ⟨C,hC,?_,hp⟩
  let μ := zeroObservedLaw b d p rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ zeroObservedLaw rootedZeroSignedLaw; infer_instance
  let F (z : RootedZeroSignedSample b d) := ∑ q, D₀ q z * J₀ q z
  let G := C.zeroObserved (B := B) L M K h
  have hi (q : Q) : Integrable (fun z => D₀ q z * J₀ q z) μ := by
    have h₁ : MemLp (D₀ q) 2 μ := by
      exact (hDA₀ q).trans_lt (lt_top_iff_ne_top.mpr hA)
    have h₂ : MemLp (J₀ q) 2 μ := by
      exact (hJU₀ q).trans_lt (lt_top_iff_ne_top.mpr hU)
    exact memLp_one_iff_integrable.mp (h₁.fun_mul h₂)
  have hiF : Integrable F μ := integrable_finsetSum _ fun q _ => hi q
  have hiG : Integrable G μ := Integrable.of_bound
    (C.measurable_zeroObserved (B := B) L M K h).aestronglyMeasurable C.bound
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact C.bounded (z.1, fun a => zeroObservedOutgoing (B := B) L M K h a.val z))
  change |∫ z, G z ∂μ| ≤ η
  have hd := norm_integral_le_integral_norm (μ := μ) (fun z => F z-G z)
  rw [integral_sub hiF hiG,show (∫ z, F z ∂μ) = 0 from hm,zero_sub,norm_neg] at hd
  exact hd.trans h₀

end LorentzMirror.Homogenization
