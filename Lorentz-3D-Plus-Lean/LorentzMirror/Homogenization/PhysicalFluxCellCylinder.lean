import LorentzMirror.Homogenization.PhysicalFluxProductCylinder
import LorentzMirror.Homogenization.PhysicalFluxObservedCylinder

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

namespace RealDepartureCylinder

/-- Combine the finitely many physical port rules in a cell into
one rule using their single union of actual departure labels. -/
noncomputable def cellSum {Q : Type*} [Fintype Q] (F : Q → RealDepartureCylinder b d) :
    RealDepartureCylinder b d where
  labels := Finset.univ.biUnion fun q => (F q).labels
  eval z := ∑ q, (F q).eval (z.1,fun a =>
    z.2 ⟨a.val,Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,a.property⟩⟩)
  measurable_eval := Finset.measurable_sum _ fun q _ => (F q).measurable_eval.comp
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun a =>
      (measurable_pi_apply (⟨a.val,Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,a.property⟩⟩ :
        ↥(Finset.univ.biUnion (fun q => (F q).labels)))).comp measurable_snd))
  bound := ∑ q, |(F q).bound|
  bounded z := by
    apply le_trans
      (show |∑ q, (F q).eval (z.1,fun a => z.2 ⟨a.val,Finset.mem_biUnion.mpr
        ⟨q,Finset.mem_univ _,a.property⟩⟩)| ≤ _ by
          simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ
            (fun q => (F q).eval (z.1,fun a => z.2 ⟨a.val,Finset.mem_biUnion.mpr
              ⟨q,Finset.mem_univ _,a.property⟩⟩)))
    exact Finset.sum_le_sum fun q _ => ((F q).bounded _).trans (le_abs_self _)

theorem positiveObserved_cellSum {Q : Type*} [Fintype Q] (F : Q → RealDepartureCylinder b d)
    (L M K h : ℝ) (z : RootedSignedSample b d) :
    (cellSum F).positiveObserved (B := B) L M K h z =
      ∑ q, (F q).positiveObserved (B := B) L M K h z := rfl

theorem zeroObserved_cellSum {Q : Type*} [Fintype Q] (F : Q → RealDepartureCylinder b d)
    (L M K h : ℝ) (z : RootedZeroSignedSample b d) :
    (cellSum F).zeroObserved (B := B) L M K h z =
      ∑ q, (F q).zeroObserved (B := B) L M K h z := rfl

theorem positiveObserved_mul (F G : RealDepartureCylinder b d) (L M K h : ℝ)
    (z : RootedSignedSample b d) :
    (F.mul G).positiveObserved (B := B) L M K h z =
      F.positiveObserved (B := B) L M K h z * G.positiveObserved (B := B) L M K h z := rfl

theorem zeroObserved_mul (F G : RealDepartureCylinder b d) (L M K h : ℝ)
    (z : RootedZeroSignedSample b d) :
    (F.mul G).zeroObserved (B := B) L M K h z =
      F.zeroObserved (B := B) L M K h z * G.zeroObserved (B := B) L M K h z := rfl

/-- Explicit L¹ error of the complete cell product observation.
The displacement approximation norm is bounded by the true norm
and the same L² approximation error. -/
theorem cellProduct_error_eLpNorm_le {Q Ω : Type*} [Fintype Q] [MeasurableSpace Ω] (μ : Measure Ω)
    (D J F G : Q → Ω → ℝ) (hD : ∀ q, AEStronglyMeasurable (D q) μ)
    (hJ : ∀ q, AEStronglyMeasurable (J q) μ) (hF : ∀ q, AEStronglyMeasurable (F q) μ)
    (hG : ∀ q, AEStronglyMeasurable (G q) μ)
    (A K e : ℝ≥0∞)
    (hA : ∀ q, eLpNorm (D q) 2 μ ≤ A) (hK : ∀ q, eLpNorm (J q) 2 μ ≤ K)
    (hFD : ∀ q, eLpNorm (D q - F q) 2 μ ≤ e) (hGJ : ∀ q, eLpNorm (J q - G q) 2 μ ≤ e) :
    eLpNorm (fun z => (∑ q, D q z * J q z) - ∑ q, F q z * G q z) 1 μ ≤
      (Fintype.card Q : ℝ≥0∞) * (e * K + (A+e)*e) := by
  let H (q : Q) := D q * J q - F q * G q
  have hf (q : Q) : eLpNorm (F q) 2 μ ≤ A+e := by
    rw [show F q = D q + -(D q-F q) by abel]
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add (hA q) (by rw [eLpNorm_neg]; exact hFD q))
  have he : (fun z => (∑ q, D q z * J q z) - ∑ q, F q z * G q z) = ∑ q, H q := by
    funext z
    rw [Finset.sum_apply,← Finset.sum_sub_distrib]
    rfl
  rw [he]
  refine (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞) ≤ 1)).trans ?_
  calc
    _ ≤ ∑ _q : Q, (e*K + (A+e)*e) := Finset.sum_le_sum fun q _ =>
      (currentDisplacement_cylinderL1_le μ (D q) (J q) (F q) (G q) (hD q) (hJ q) (hF q) (hG q)).trans
        (add_le_add (mul_le_mul' (hFD q) (hK q)) (mul_le_mul' (hf q) (hGJ q)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]


end RealDepartureCylinder
end LorentzMirror.Homogenization
