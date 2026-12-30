import LorentzMirror.Homogenization.SignedErgodicity.FairWindowIndependence

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- A pair of physical observation windows collides if it reads one
common frozen trajectory. -/
def ZeroWindowCollision (ω : Environment d) (S T : Finset (State d)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, trajectoryBonds ω a = trajectoryBonds ω b

/-- The conditional sign-centred sum over actual physical observation
windows has second moment bounded by the number of colliding pairs.
The estimate is pointwise in the original matching field. -/
theorem integral_zeroWindows_centered_sum_sq_le {ι : Type*}
    (I : Finset ι) (rank : State d → ℕ) (hr : Function.Injective rank) (ω : Environment d)
    (S : ι → Finset (State d)) (f : ∀ i, (S i → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i v, |f i v| ≤ C) :
    let g (i : ι) (bits : State d → Bool) := f i ((S i).restrict (zeroPathForward rank bits ω))
    let m (i : ι) := ∫ bits, g i bits ∂commonSignLaw d
    (∫ bits, (∑ i ∈ I, (g i bits-m i))^2 ∂commonSignLaw d) ≤
      4*C^2*((I ×ˢ I).filter (fun ij => ZeroWindowCollision ω (S ij.1) (S ij.2))).card := by
  intro g m
  let μ := commonSignLaw d
  let : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  let v (i : ι) (bits : State d → Bool) := g i bits-m i
  have hbits : Measurable (fun bits => zeroPathForward rank bits ω) :=
    measurable_pi_iff.mpr fun a => (measurable_zeroPathForward rank hr a).comp (measurable_const.prodMk measurable_id)
  have hg (i : ι) : Measurable (g i) :=
    (measurable_of_countable (f i)).comp ((S i).measurable_restrict.comp hbits)
  have hgi (i : ι) : Integrable (g i) μ :=
    (integrable_const C).mono' (hg i).aestronglyMeasurable (Eventually.of_forall (fun bits => by simpa only [Real.norm_eq_abs] using hf i _))
  have hm (i : ι) : |m i| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _bits : State d → Bool, C ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const C)
          (Eventually.of_forall fun _ => by simpa only [Real.norm_eq_abs] using hf i _)
      _ = C := by simp
  have hvm (i : ι) : Measurable (v i) := (hg i).sub measurable_const
  have hv (i : ι) (bits : State d → Bool) : |v i bits| ≤ 2*C :=
    (abs_sub _ _).trans (by linarith only [hf i ((S i).restrict (zeroPathForward rank bits ω)),hm i])
  have hvi (i j : ι) : Integrable (fun bits => v i bits*v j bits) μ := by
    apply (integrable_const ((2*C)^2)).mono' (((hvm i).mul (hvm j)).aestronglyMeasurable)
    filter_upwards [] with bits
    change ‖v i bits*v j bits‖ ≤ (2*C)^2
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hv i bits) (hv j bits) (abs_nonneg _) (by positivity)
  have hmean (i : ι) : (∫ bits, v i bits ∂μ) = 0 := by
    unfold v
    rw [integral_sub (hgi i) (integrable_const (m i))]
    simp [m,μ]
  have hpair (i j : ι) :
      (∫ bits, v i bits*v j bits ∂μ) ≤ (if ZeroWindowCollision ω (S i) (S j) then (4*C^2) else 0) := by
    split
    · calc
        _ ≤ ∫ _bits : State d → Bool, 4*C^2 ∂μ := by
          apply integral_mono (hvi i j) (integrable_const (4*C^2))
          intro bits
          have hp := mul_le_mul (hv i bits) (hv j bits) (abs_nonneg _) (by positivity : 0 ≤ 2*C)
          rw [← abs_mul] at hp
          exact (le_abs_self _).trans (by nlinarith only [hp])
        _ = _ := by simp
    · rename_i hn
      have hsep (a) (ha : a ∈ S i) (b) (hb : b ∈ S j) :
          trajectoryBonds ω a ≠ trajectoryBonds ω b := fun h => hn ⟨a,ha,b,hb,h⟩
      have hi := integral_zeroDirectionWindows_mul rank hr ω (S i) (S j) hsep
        (fun z => f i z-m i) (fun z => f j z-m j)
      change (∫ bits, v i bits*v j bits ∂μ) = (∫ bits, v i bits ∂μ)*(∫ bits, v j bits ∂μ) at hi
      rw [hi,hmean,zero_mul]
  have hsum (bits : State d → Bool) :
      (∑ i ∈ I, v i bits)^2 = ∑ ij ∈ I ×ˢ I, v ij.1 bits*v ij.2 bits := by
    rw [pow_two,Finset.sum_product,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  change (∫ bits, (∑ i ∈ I, v i bits)^2 ∂μ) ≤ _
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun ij _ => hvi ij.1 ij.2)]
  refine (Finset.sum_le_sum (fun ij _ => hpair ij.1 ij.2)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

end LorentzMirror.Homogenization
