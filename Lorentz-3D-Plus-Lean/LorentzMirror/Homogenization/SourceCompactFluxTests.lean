import LorentzMirror.Homogenization.SourceConstitutiveIdentity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Filter MeasureTheory Set
open scoped Classical NNReal ContDiff BigOperators

namespace LorentzMirror.Homogenization

/-- First and second derivatives of a real physical compact test in
literal Euclidean coordinates. -/
noncomputable def sourceFluxTestGradient {d : ℕ} (φ : Space d → ℝ) (i : Fin d) (x : Space d) : ℝ :=
  fderiv ℝ φ x (PiLp.single 2 i 1)

noncomputable def sourceFluxTestHessian {d : ℕ} (φ : Space d → ℝ) (i j : Fin d) (x : Space d) : ℝ :=
  fderiv ℝ (sourceFluxTestGradient φ i) x (PiLp.single 2 j 1)

theorem contDiff_sourceFluxTestGradient {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (sourceFluxTestGradient φ i) := by
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_sourceFluxTestHessian {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i j : Fin d) :
    ContDiff ℝ ∞ (sourceFluxTestHessian φ i j) :=
  contDiff_sourceFluxTestGradient _ (contDiff_sourceFluxTestGradient φ hφ i) j

theorem sourceFluxTestGradient_tsupport_subset {d : ℕ} (φ : Space d → ℝ) (i : Fin d) :
    tsupport (sourceFluxTestGradient φ i) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _

theorem sourceFluxTestHessian_tsupport_subset {d : ℕ} (φ : Space d → ℝ) (i j : Fin d) :
    tsupport (sourceFluxTestHessian φ i j) ⊆ tsupport φ :=
  (sourceFluxTestGradient_tsupport_subset (sourceFluxTestGradient φ i) j).trans
    (sourceFluxTestGradient_tsupport_subset φ i)

/-- In (31) the translated test uses the negative coordinate direction.
This sign converts the tested flux to the massive weak equation. -/
theorem hasDerivAt_sourceFluxTest_translate {d : ℕ} (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i j : Fin d) (x : Space d) :
    HasDerivAt (fun r : ℝ => (sourceFluxTestGradient φ i
      (x - r • realSite (Port.displacement (j,true))) : ℂ)) (-(sourceFluxTestHessian φ i j x : ℂ)) 0 := by
  let e : Space d := PiLp.single 2 j 1
  have he : realSite (Port.displacement (j,true)) = e := by
    ext l
    by_cases hl : l = j <;> simp [e,realSite,Port.displacement,Pi.single_apply,PiLp.single_apply,hl]
  rw [he]
  have hv : HasDerivAt (fun r : ℝ => x - r • e) (-e) 0 := by
    convert (hasDerivAt_const (0:ℝ) x).sub ((hasDerivAt_id (0:ℝ)).smul_const e) using 1
    · rfl
    · simp
  have hd := ((contDiff_sourceFluxTestGradient φ hφ i).differentiable (by simp) x).hasFDerivAt
  have hm := Complex.ofRealCLM.hasFDerivAt.comp x hd
  rw [← show x - (0:ℝ) • e = x by simp] at hm
  have ht := hm.comp_hasDerivAt (0:ℝ) hv
  convert ht using 1
  · rfl
  · simp [sourceFluxTestHessian,e]

/-- A compact smooth real test has the exact uniform bounds required
by the tested physical flux on every microscopic lattice. -/
structure SourceCompactFluxBounds {d : ℕ} (φ : Space d → ℝ) where
  M₁ : ℝ
  M₃ : ℝ
  Q : ℝ
  B₁ : ℝ
  B₂ : ℝ
  R : ℝ
  C₁ : ℝ≥0
  C₂ : ℝ≥0
  hM₁ : ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁
  hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M₃
  hQ : ∀ i x, ‖iteratedFDeriv ℝ 2 (sourceFluxTestGradient φ i) x‖ ≤ Q
  hB₁ : 0 ≤ B₁
  hB₂ : 0 ≤ B₂
  hR : 0 ≤ R
  hψLip : ∀ i, LipschitzWith C₁ (fun x => (sourceFluxTestGradient φ i x : ℂ))
  hessianLip : ∀ i j, LipschitzWith C₂ (fun x => (sourceFluxTestHessian φ i j x : ℂ))
  hψBound : ∀ i x, ‖(sourceFluxTestGradient φ i x : ℂ)‖ ≤ B₁
  hessianBound : ∀ i j x, ‖(sourceFluxTestHessian φ i j x : ℂ)‖ ≤ B₂
  hSupport : tsupport φ ⊆ Metric.closedBall (0 : Space d) R

set_option maxHeartbeats 800000 in
theorem exists_sourceCompactFluxBounds {d : ℕ} (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : Nonempty (SourceCompactFluxBounds φ) := by
  have hGc i : HasCompactSupport (sourceFluxTestGradient φ i) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (sourceFluxTestGradient_tsupport_subset φ i)
  have hHc i j : HasCompactSupport (sourceFluxTestHessian φ i j) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (sourceFluxTestHessian_tsupport_subset φ i j)
  let g (i : Fin d) (x : Space d) : ℂ := sourceFluxTestGradient φ i x
  let H (ij : Fin d × Fin d) (x : Space d) : ℂ := sourceFluxTestHessian φ ij.1 ij.2 x
  have hg i : ContDiff ℝ ∞ (g i) := Complex.ofRealCLM.contDiff.comp (contDiff_sourceFluxTestGradient φ hφ i)
  have hH ij : ContDiff ℝ ∞ (H ij) := Complex.ofRealCLM.contDiff.comp (contDiff_sourceFluxTestHessian φ hφ ij.1 ij.2)
  have hgc i : HasCompactSupport (g i) := by
    change HasCompactSupport (Complex.ofReal ∘ sourceFluxTestGradient φ i)
    exact (hGc i).comp_left Complex.ofReal_zero
  have hHC ij : HasCompactSupport (H ij) := by
    change HasCompactSupport (Complex.ofReal ∘ sourceFluxTestHessian φ ij.1 ij.2)
    exact (hHc ij.1 ij.2).comp_left Complex.ofReal_zero
  have hL₁ (i : Fin d) : ∃ C : ℝ≥0, LipschitzWith C (g i) :=
    ContDiff.lipschitzWith_of_hasCompactSupport (hgc i) (hg i) (by simp)
  have hL₂ (ij : Fin d × Fin d) : ∃ C : ℝ≥0, LipschitzWith C (H ij) :=
    ContDiff.lipschitzWith_of_hasCompactSupport (hHC ij) (hH ij) (by simp)
  choose C₁ hC₁ using hL₁
  choose C₂ hC₂ using hL₂
  obtain ⟨M₁,hM₁⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  obtain ⟨M₃,_,hM₃⟩ := hφc.exists_bound_iteratedFDeriv hφ 3
  have hQ (i : Fin d) :=  (hGc i).exists_bound_iteratedFDeriv (contDiff_sourceFluxTestGradient φ hφ i) 2
  choose Q hQ₀ hQ using hQ
  have hB₁ (i : Fin d) :=  (hgc i).exists_bound_of_continuous (hg i).continuous
  have hB₂ (ij : Fin d × Fin d) :=  (hHC ij).exists_bound_of_continuous (hH ij).continuous
  choose B₁ hB₁ using hB₁
  choose B₂ hB₂ using hB₂
  obtain ⟨r,hr⟩ := hφc.isBounded.subset_closedBall (0 : Space d)
  refine ⟨⟨M₁,M₃,∑ i,Q i,∑ i,max (B₁ i) 0,∑ ij,max (B₂ ij) 0,max r 0,∑ i,C₁ i,∑ ij,C₂ ij,
    hM₁,hM₃ 3 le_rfl,?_,Finset.sum_nonneg (fun _ _ => le_max_right _ _),
    Finset.sum_nonneg (fun _ _ => le_max_right _ _),le_max_right _ _,?_,?_,?_,?_,
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩⟩
  · intro i x
    exact (hQ i 2 le_rfl x).trans (Finset.single_le_sum (fun j _ => hQ₀ j) (Finset.mem_univ i))
  · intro i
    exact (hC₁ i).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  · intro i j
    exact (hC₂ (i,j)).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (i,j)))
  · intro i x
    exact ((hB₁ i x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  · intro i j x
    exact ((hB₂ (i,j) x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ (i,j)))

end LorentzMirror.Homogenization
