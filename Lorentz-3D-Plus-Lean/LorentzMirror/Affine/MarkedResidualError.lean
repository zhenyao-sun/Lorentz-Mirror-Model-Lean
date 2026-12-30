import LorentzMirror.Affine.MarkedSignedResidual
import LorentzMirror.Affine.MarkedBulkError

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)} [Nonempty sites]

/-- The original-law residual term of (39) is at most the ideal
overlap term plus the cost of failed tagged couplings, with the
actual physical fourth payoff and exact denominator pV. -/
theorem actualMarkedResidual_error (hd : 2 ≤ d) (p rate : I) (hp : 0 < (p : ℝ))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ v ∈ cells, x ∈ CutVolume.cellSites v B)
    (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (m : ℕ) (hm : m+1 ≤ K) (k : ℕ) (hk : k ≤ m+1)
    (rank : ∀ a : sites, StagePort (initialMarked a.val K) ↪ ℕ)
    (fallback : ∀ a : sites, StageScans (initialMarked a.val K)) :
    let X := actualMarkedResidual corners inside embed axis (p : ℝ) k
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let μ := markedFiniteLaw sites p rate
    let V : ℝ := (p : ℝ)*sites.card
    let η := (markedExperimentLaw sites p rate).real (markedReplayFailure corners inside cells cutoff K)
    let ρ : ℝ := 1/(2*(d : ℝ)-1)
    let C := (d : ℝ)^2 * ((2+1/(1-(d : ℝ)*ρ^2))/(d : ℝ)^k)
    (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins ∂μ) / V ≤
      C + √η * √((∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^4 ∂coins ∂μ) / V) := by
  intro X coins μ V η ρ C
  let ν (a : sites) := markedSignedSectionLaw sites a.val K p rate
  let S := markedReplayFailure corners inside cells cutoff K
  let A (a : sites) := {z : MarkedSignedSection sites a.val K | (markedSignedBase z,a) ∈ S}
  let F (a : sites) (z : MarkedSignedSection sites a.val K) :=
    X (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j))
  let T (a : sites) := markedSignedTree cutoff n (rank a) embed
  let ideal (t : IdealDecoratedTree d (K+1)) :=
    (d : ℝ)*idealRootScore p axis k (IdealDecoratedTree.level (K+1) k (by omega) t)
  let G (a : sites) (z : MarkedSignedSection sites a.val K) := ideal (T a z)
  let M (a : sites) := (ν a).real (A a)
  let J (a : sites) := ∫ z, (F a z)^4 ∂ν a
  have hj (a : sites) : 0 ≤ J a := integral_nonneg fun _ => by positivity
  have hM (a : sites) : 0 ≤ M a := ENNReal.toReal_nonneg
  have hp₀ : p ≠ 0 := fun hw => hp.ne' (congrArg Subtype.val hw)
  have hT (a : sites) := markedSignedTree_measurePreserving a.val K cutoff n p rate hp₀ (rank a) embed
  have hLp : MemLp ideal 2 (idealDecoratedLaw d p (K+1)) := by
    have h := (idealRootScore_memLp hp axis k).comp_measurePreserving
      (IdealDecoratedTree.level_measurePreserving p (K+1) k (by omega))
    exact h.const_mul (d : ℝ)
  have hG₂ (a : sites) : (∫ z, (G a z)^2 ∂ν a) ≤ C := by
    calc
      _ = ∫ t, (ideal t)^2 ∂idealDecoratedLaw d p (K+1) := by
        dsimp only [G]
        rw [← (hT a).map_eq,integral_map (hT a).measurable.aemeasurable
          (measurable_of_countable (fun t => (ideal t)^2)).aestronglyMeasurable]
      _ ≤ C := by
        simp only [ideal,mul_pow,integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (idealDecorated_root_sq_decay hd hp axis (K+1) k (by omega)) (by positivity)
  have hsection (a : sites) : (∫ z, (F a z)^2 ∂ν a) ≤ C + √(M a)*√(J a) := by
    have hA : MeasurableSet (A a) :=
      (((markedSignedBase_measurePreserving (sites := sites) a.val K p rate).measurable).prodMk
        measurable_const) (markedReplayFailure_measurable corners inside cells cutoff K)
    have hF₂ := actualMarkedResidual_signed_payoff_integrable corners inside embed axis p rate K k 2 a
    have hF₄ := actualMarkedResidual_signed_payoff_integrable corners inside embed axis p rate K k 4 a
    have hGp : MemLp (G a) 2 (ν a) := hLp.comp_measurePreserving (hT a)
    let bad := (A a).indicator (fun z => (F a z)^2)
    have hb : Integrable bad (ν a) := hF₂.indicator hA
    have hl : MemLp (fun z => (F a z)^2) 2 (ν a) := by
      apply (memLp_two_iff_integrable_sq hF₂.aestronglyMeasurable).2
      simpa only [← pow_mul] using hF₄
    have hb₂ : MemLp (fun z => bad z - 0) 2 (ν a) := by
      simpa only [sub_zero] using hl.indicator hA.nullMeasurableSet
    have hc' := affine_score_coupling_error bad (fun _ => 0) (A a) hA hb (integrable_const 0) hb₂
      (ae_of_all _ fun z hz => indicator_of_notMem hz _)
    rw [integral_zero,sub_zero] at hc'
    have hBad : (∫ z, (bad z)^2 ∂ν a) ≤ J a := by
      have hi := hb₂.integrable_sq
      simp only [sub_zero] at hi
      apply integral_mono hi hF₄
      intro z
      change (bad z)^2 ≤ (F a z)^4
      by_cases hz : z ∈ A a
      · simp [bad,hz,← pow_mul]
      · simp [bad,hz]
        positivity
    have hBad' : (∫ z, bad z ∂ν a) ≤ √(M a)*√(J a) :=
      (le_abs_self _).trans (hc'.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by simpa only [sub_zero] using hBad)) (Real.sqrt_nonneg _)))
    have hpw (z : MarkedSignedSection sites a.val K) : (F a z)^2 ≤ (G a z)^2 + bad z := by
      by_cases hz : z ∈ A a
      · simp only [bad,indicator_of_mem hz]; linarith only [sq_nonneg (G a z)]
      · have he : F a z = G a z := actualMarkedResidual_signed_match corners inside embed cells hcover
          a cutoff n K hc hn z hz axis p m hm k hk (rank a) (fallback a)
        simp [bad,hz,he]
    calc
      _ ≤ (∫ z, (G a z)^2 + bad z ∂ν a) := integral_mono hF₂ (hGp.integrable_sq.add hb) hpw
      _ ≤ _ := by rw [integral_add hGp.integrable_sq hb]; exact add_le_add (hG₂ a) hBad'
  have he₂ := actualMarkedResidual_from_signedSections corners inside embed axis p rate hp K k 2 (by decide)
  have he₄ := actualMarkedResidual_from_signedSections corners inside embed axis p rate hp K k 4 (by decide)
  change (∑ a : sites, ∫ z, (F a z)^2 ∂ν a) / (sites.card : ℝ) =
    (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins ∂μ) / V at he₂
  change (∑ a : sites, J a) / (sites.card : ℝ) =
    (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^4 ∂coins ∂μ) / V at he₄
  have hmass := markedSignedReplayFailure_average p rate corners inside cells cutoff K
  change (∑ a : sites, M a) / (sites.card : ℝ) = η at hmass
  have hn' : 0 < (sites.card : ℝ) := by
    rw [← Fintype.card_coe]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card sites)
  rw [← he₂,← he₄,← hmass]
  have hh := finite_mean_cauchy M J hM hj
  rw [Fintype.card_coe] at hh
  calc
    _ ≤ (∑ a : sites, (C+√(M a)*√(J a))) / (sites.card : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hsection a) hn'.le
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,add_div,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        mul_div_cancel_left₀ C hn'.ne']
      exact add_le_add le_rfl hh

end
end LorentzMirror.Affine.Raw
