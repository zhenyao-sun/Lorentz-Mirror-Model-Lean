import LorentzMirror.Affine.AdaptiveQueries
import LorentzMirror.Escape.Retention.MarkedLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Affine

private theorem markedSiteLaw_map_flag (d : ℕ) (p : I) :
    (Retention.markedSiteLaw d (p : ℝ)).map Prod.fst = Ber(true, false, p) := by
  have hm : Measurable (fun m : Matching d => (true, m)) :=
    measurable_const.prodMk measurable_id
  have hp : density (p : ℝ) = (p : ℝ) := density_of_mem p.property
  rw [Retention.markedSiteLaw, hp, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_map measurable_fst hm]
  have hconst : (Prod.fst ∘ fun m : Matching d => (true, m)) = fun _ => true := rfl
  rw [hconst, Measure.map_const, measure_univ, one_smul, bernoulliMeasure_def, add_comm]
  congr 1
  · rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
    rfl
  · have he : ((unitInterval.symm p : I) : ℝ) = 1 - (p : ℝ) := rfl
    rw [← he, ← unitInterval.coe_toNNReal (unitInterval.symm p), ENNReal.ofReal_coe_nnreal]
    rfl

/-- The real site flags in the raw exploration are precisely the flag
marginal of the pinned marked Lorentz law. -/
theorem markedEnvironmentLaw_map_flags (d : ℕ) (p : I) :
    (Retention.markedEnvironmentLaw d (p : ℝ)).map (fun η x => (η x).1) =
      Measure.infinitePi fun _ : Site d => Ber(true, false, p) := by
  unfold Retention.markedEnvironmentLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_fst)]
  simp only [markedSiteLaw_map_flag]

/-- The real-site coordinates of the adaptive coupling have the physical
mark law. The fictitious coins sit in the complementary coordinates. -/
theorem adaptive_real_flags_law (d : ℕ) (p : I) :
    (Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))).map
      (fun f x => f (.inl x)) =
      (Retention.markedEnvironmentLaw d (p : ℝ)).map (fun η x => (η x).1) := by
  rw [markedEnvironmentLaw_map_flags]
  let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true, false, p))
  have hi : iIndepFun (fun x : Site d ⊕ ℕ => fun f : Site d ⊕ ℕ → Bool => f x) μ :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have hj := hi.precomp (g := Sum.inl) Sum.inl_injective
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun x => measurable_pi_apply (Sum.inl x))).1 hj]
  simp [μ, Measure.infinitePi_map_eval]

end LorentzMirror.Affine
