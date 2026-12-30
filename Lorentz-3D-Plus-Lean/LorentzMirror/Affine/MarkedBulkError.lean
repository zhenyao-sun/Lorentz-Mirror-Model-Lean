import LorentzMirror.Affine.MarkedSignedBulk
import LorentzMirror.Affine.IdealScoreMoments
import LorentzMirror.Affine.PhysicalScoreError

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

theorem finite_mean_cauchy {J : Type*} [Fintype J] [Nonempty J] (f g : J → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) :
    (∑ j, √(f j) * √(g j)) / (Fintype.card J : ℝ) ≤
    √((∑ j, f j) / (Fintype.card J : ℝ)) * √((∑ j, g j) / (Fintype.card J : ℝ)) := by
  let N : ℝ := Fintype.card J
  have hs : (∑ j, √(f j) * √(g j))^2 ≤ (∑ j, f j)*(∑ j, g j) := by
    simpa only [Real.sq_sqrt (hf _),Real.sq_sqrt (hg _)] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(f j)) (fun j => √(g j))
  have hs₀ : 0 ≤ ∑ j, √(f j) * √(g j) := Finset.sum_nonneg fun _ _ => by positivity
  have hn : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq hs₀,Real.sqrt_mul (Finset.sum_nonneg (fun j _ => hf j))] at hh
  refine (div_le_div_of_nonneg_right hh hn.le).trans_eq ?_
  change _ / N = _
  simp only [Real.sqrt_div (Finset.sum_nonneg (fun j _ => hf j)),
    Real.sqrt_div (Finset.sum_nonneg (fun j _ => hg j)),div_mul_div_comm]
  rw [Real.mul_self_sqrt (show (0 : ℝ) ≤ Fintype.card J from hn.le)]

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)} [Nonempty sites]

/-- Finite-volume bulk comparison in (39), using the literal original
law for the physical first and second payoffs. The marked five-gate
probability is read before adding padding and signs, with the same
mass as on the full signed experiment. -/
theorem actualMarkedBulk_error (hd : 0 < d) (p rate : I) (hp : 0 < (p : ℝ))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ v ∈ cells, x ∈ CutVolume.cellSites v B)
    (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (m : ℕ) (hm : m+1 ≤ K) (k : ℕ) (hk : k ≤ m+1)
    (rank : ∀ a : sites, StagePort (initialMarked a.val K) ↪ ℕ)
    (fallback : ∀ a : sites, StageScans (initialMarked a.val K)) :
    let X := actualMarkedBulk corners inside embed axis (p : ℝ) k
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let μ := markedFiniteLaw sites p rate
    let V : ℝ := (p : ℝ)*sites.card
    let ideal := idealDecoratedEnergy p axis K k (by omega)
    let η := (markedExperimentLaw sites p rate).real (markedReplayFailure corners inside cells cutoff K)
    let C := (Fintype.card (Port d) : ℝ)^2 * (3 : ℝ)^4 * ((k : ℝ)^4+1) * 5^5
    |(∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂μ) / V -
        ∫ t, ideal t ∂idealDecoratedLaw d p (K+1)| ≤
      √η * √(2*((∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins ∂μ) / V + C)) := by
  intro X coins μ V ideal η C
  let ν (a : sites) := markedSignedSectionLaw sites a.val K p rate
  let S := markedReplayFailure corners inside cells cutoff K
  let A (a : sites) := {z : MarkedSignedSection sites a.val K | (markedSignedBase z,a) ∈ S}
  let F (a : sites) (z : MarkedSignedSection sites a.val K) :=
    X (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j))
  let T (a : sites) := markedSignedTree cutoff n (rank a) embed
  let G (a : sites) (z : MarkedSignedSection sites a.val K) := ideal (T a z)
  let M (a : sites) := (ν a).real (A a)
  let J (a : sites) := ∫ z, (F a z)^2 ∂ν a
  let E := ∫ t, ideal t ∂idealDecoratedLaw d p (K+1)
  have hI := idealDecoratedEnergy_second_bound hd hp axis K k (show k ≤ K+1 by omega)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hj (a : sites) : 0 ≤ J a := integral_nonneg fun _ => sq_nonneg _
  have hM (a : sites) : 0 ≤ M a := ENNReal.toReal_nonneg
  have hIp : MemLp ideal 2 (idealDecoratedLaw d p (K+1)) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable ideal).aestronglyMeasurable).2 hI.1
  have hp₀ : p ≠ 0 := fun hw => hp.ne' (congrArg Subtype.val hw)
  have hT (a : sites) := markedSignedTree_measurePreserving a.val K cutoff n p rate hp₀ (rank a) embed
  have hGE (a : sites) : (∫ z, G a z ∂ν a) = E := by
    dsimp only [G,E]
    rw [← (hT a).map_eq,integral_map (hT a).measurable.aemeasurable
      (measurable_of_countable ideal).aestronglyMeasurable]
  have hG₂ (a : sites) : (∫ z, (G a z)^2 ∂ν a) ≤ C := by
    calc
      _ = ∫ t, (ideal t)^2 ∂idealDecoratedLaw d p (K+1) := by
        dsimp only [G]
        rw [← (hT a).map_eq,integral_map (hT a).measurable.aemeasurable
          (measurable_of_countable (fun t => (ideal t)^2)).aestronglyMeasurable]
      _ ≤ C := hI.2
  have herr (a : sites) : |(∫ z, F a z ∂ν a)-E| ≤ √(M a)*√(2*(J a+C)) := by
    have hA : MeasurableSet (A a) :=
      (((markedSignedBase_measurePreserving (sites := sites) a.val K p rate).measurable).prodMk
        measurable_const) (markedReplayFailure_measurable corners inside cells cutoff K)
    have hFint := actualMarkedBulk_signed_payoff_integrable corners inside embed axis p rate K k a id
    have hF₂ := actualMarkedBulk_signed_payoff_integrable corners inside embed axis p rate K k a (fun u => u^2)
    have hFp : MemLp (F a) 2 (ν a) := (memLp_two_iff_integrable_sq hFint.aestronglyMeasurable).2 hF₂
    have hGp : MemLp (G a) 2 (ν a) := hIp.comp_measurePreserving (hT a)
    have hh := affine_score_coupling_error (F a) (G a) (A a) hA hFint
      (hGp.integrable (by norm_num)) (hFp.sub hGp)
      (ae_of_all _ (fun z hz => actualMarkedBulk_signed_match corners inside embed cells hcover
        a cutoff n K hc hn z hz axis p m hm k hk (rank a) (fallback a)))
    rw [hGE a] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    calc
      _ ≤ ∫ z, (2*(F a z ^ 2 + G a z ^ 2)) ∂ν a := by
        apply integral_mono (hFp.sub hGp).integrable_sq ((hF₂.add hGp.integrable_sq).const_mul 2)
        intro z
        dsimp
        nlinarith only [sq_nonneg (F a z + G a z)]
      _ ≤ _ := by
        rw [integral_const_mul,integral_add hF₂ hGp.integrable_sq]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hG₂ a)) (by norm_num)
  have he₁ := actualMarkedBulk_from_signedSections corners inside embed axis p rate hp K k
  have he₂ := actualMarkedBulk_payoff_from_signedSections corners inside embed axis p rate hp K k
    (fun u => u^2) (by norm_num)
  change (∑ a : sites, J a) / (sites.card : ℝ) =
    (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins ∂μ) / V at he₂
  have hmass := markedSignedReplayFailure_average p rate corners inside cells cutoff K
  change (∑ a : sites, M a) / (sites.card : ℝ) = η at hmass
  have hn' : 0 < (sites.card : ℝ) := by
    rw [← Fintype.card_coe]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card sites)
  rw [← he₁,← he₂,← hmass]
  change |(∑ a : sites, ∫ z, F a z ∂ν a) / (sites.card : ℝ)-E| ≤
    √((∑ a : sites, M a) / sites.card)*√(2*((∑ a : sites, J a) / sites.card+C))
  rw [show (∑ a : sites, ∫ z, F a z ∂ν a) / (sites.card : ℝ)-E =
    (∑ a : sites, ((∫ z, F a z ∂ν a)-E)) / sites.card by
      rw [Finset.sum_sub_distrib,sub_div,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        mul_div_cancel_left₀ E hn'.ne']]
  rw [abs_div,abs_of_pos hn']
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun a _ => herr a))) hn'.le).trans ?_
  have hs := finite_mean_cauchy M (fun a => 2*(J a+C)) hM (fun a => by positivity)
  rw [Fintype.card_coe] at hs
  have hrewrite : (∑ a : sites, 2*(J a+C)) / (sites.card : ℝ) =
      2*((∑ a : sites, J a) / sites.card+C) := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
      mul_div_assoc,add_div,mul_div_cancel_left₀ C hn'.ne']
  rwa [hrewrite] at hs

end
end LorentzMirror.Affine.Raw
