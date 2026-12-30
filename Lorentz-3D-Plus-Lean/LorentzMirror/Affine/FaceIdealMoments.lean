import LorentzMirror.Affine.FaceIdealScore
import LorentzMirror.Affine.IdealScoreMoments
import Mathlib.Analysis.Convex.Integral

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

noncomputable section
variable {d : ℕ}

abbrev IdealFaceHalf (d N : ℕ) := ℕ × IdealDecoratedTree d N

def idealFaceHalfLaw (d : ℕ) (p : I) (N : ℕ) : Measure (IdealFaceHalf d N) :=
  (geometricMeasure p).prod (idealDecoratedLaw d p N)

instance (d : ℕ) (p : I) (N : ℕ) : IsProbabilityMeasure (idealFaceHalfLaw d p N) := by
  unfold idealFaceHalfLaw
  infer_instance

def idealFaceMean (p : I) (axis normal : Fin d) (k : ℕ) : ℝ :=
  if axis = normal then 1-(p : ℝ)/2 +
    ∑ j ∈ Finset.range k, (1/(2*(d : ℝ)-1))^(j+1) else 0

private def directedScore (p : I) (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1)
    (b : Bool) (z : IdealFaceHalf d N × IdealFaceHalf d N) : ℝ :=
  if b then idealDecoratedMidpointScore p axis normal true N k hk z.1.1 z.2.1 z.2.2
  else idealDecoratedMidpointScore p axis normal false N k hk z.2.1 z.1.1 z.1.2

private theorem directedScore_mean {p : I} (hp : 0 < (p : ℝ))
    (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1) (b : Bool) :
    let μ := (idealFaceHalfLaw d p N).prod (idealFaceHalfLaw d p N)
    Integrable (directedScore p axis normal N k hk b) μ ∧
    (∫ z, directedScore p axis normal N k hk b z ∂μ) = idealFaceMean p axis normal k := by
  intro μ
  let L (z : IdealFaceHalf d N × IdealFaceHalf d N) := kineticLength p z.1.1
  let R (z : IdealFaceHalf d N × IdealFaceHalf d N) := kineticLength p z.2.1
  let correct (z : IdealFaceHalf d N × IdealFaceHalf d N) :=
    idealDecoratedCorrector p axis N k hk (some (normal,b)) (if b then z.2.2 else z.1.2)
  let sig : ℝ := if b then 1 else -1
  let coord := portCoordinate axis (normal,b)
  have hL : MeasurePreserving (fun z : IdealFaceHalf d N × IdealFaceHalf d N => z.1.1) μ (geometricMeasure p) :=
    measurePreserving_fst.comp measurePreserving_fst
  have hR : MeasurePreserving (fun z : IdealFaceHalf d N × IdealFaceHalf d N => z.2.1) μ (geometricMeasure p) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hT : MeasurePreserving (fun z : IdealFaceHalf d N × IdealFaceHalf d N => if b then z.2.2 else z.1.2)
      μ (idealDecoratedLaw d p N) := by
    cases b
    · exact measurePreserving_snd.comp measurePreserving_fst
    · exact measurePreserving_snd.comp measurePreserving_snd
  have hi0 := kineticLength_integrable hp
  have hW (X : IdealFaceHalf d N × IdealFaceHalf d N → ℕ)
      (hX : MeasurePreserving X μ (geometricMeasure p)) :
      Integrable (fun z => kineticLength p (X z)) μ ∧ (∫ z, kineticLength p (X z) ∂μ) = 1 := by
    refine ⟨(hX.integrable_comp hi0.aestronglyMeasurable).2 hi0,?_⟩
    rw [← integral_map hX.measurable.aemeasurable
      (measurable_of_countable (kineticLength p)).aestronglyMeasurable,hX.map_eq,kineticLength_mean hp]
  obtain ⟨hiL,hmL⟩ := hW _ hL
  obtain ⟨hiR,hmR⟩ := hW _ hR
  let U := idealDecoratedCorrector p axis N k hk (some (normal,b))
  have hiU := (idealDecoratedCorrector_memLp hp axis N k hk (some (normal,b))).integrable (by norm_num)
  have hiT : Integrable correct μ :=
    (hT.integrable_comp hiU.aestronglyMeasurable).2 hiU
  have hmT : (∫ z, correct z ∂μ) = idealMeanTrial axis (normal,b) k := by
    exact Eq.trans (by
      change (∫ z, U (if b then z.2.2 else z.1.2) ∂μ) = ∫ t, U t ∂idealDecoratedLaw d p N
      rw [← integral_map hT.measurable.aemeasurable (measurable_of_countable U).aestronglyMeasurable,hT.map_eq])
      (idealDecoratedCorrector_mean hp axis N k hk (normal,b))
  have he (z) : directedScore p axis normal N k hk b z = sig*((L z+R z-(p : ℝ))*coord/2+correct z) := by
    cases b <;>
      simp only [directedScore,idealDecoratedMidpointScore,idealMidpointLength,sig,L,R,correct,coord,
        Bool.false_eq_true,ite_false,ite_true] <;> ring
  change Integrable L μ at hiL
  change Integrable R μ at hiR
  change (∫ z, L z ∂μ) = 1 at hmL
  change (∫ z, R z ∂μ) = 1 at hmR
  have hiW : Integrable (fun z => (L z+R z-(p : ℝ))) μ := (hiL.add hiR).sub (integrable_const _)
  have hmW : (∫ z, L z+R z-(p : ℝ) ∂μ) = 1+1-(p : ℝ) := by
    change (∫ z, (L+R) z-(fun _ => (p : ℝ)) z ∂μ) = _
    rw [integral_sub (hiL.add hiR) (integrable_const _),integral_add' hiL hiR,hmL,hmR,integral_const]
    simp [measureReal_def]
  have hiQ := (hiW.mul_const coord).div_const 2
  refine ⟨?_,?_⟩
  · change Integrable (fun z => directedScore p axis normal N k hk b z) μ
    simp_rw [he]
    exact (hiQ.add hiT).const_mul sig
  · simp_rw [he]
    rw [integral_const_mul,integral_add hiQ hiT,integral_div,integral_mul_const,hmW,hmT]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,idealFaceMean,idealMeanTrial_eq,sig,coord]
    by_cases h : axis = normal <;> cases b <;> simp [portCoordinate,Port.displacement,h] <;> ring

/-- A fixed-direction payoff is invariant under reversing the lower
central pair, even though the observed direction itself flips. -/
private theorem directedScore_flip {p : I} (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1)
    (b : Bool) (z : IdealFaceHalf d N × IdealFaceHalf d N) :
    directedScore p axis normal N k hk b
      ((z.1.1,IdealDecoratedTree.flip (normal,true) N z.1.2),z.2) =
        directedScore p axis normal N k hk b z := by
  cases b
  · simp only [directedScore,ite_false,idealDecoratedMidpointScore]
    rw [show (normal,true) = Port.opposite (normal,false) from rfl,
      idealDecoratedCorrector_flip]
  · rfl

/-- The score read from the actual independent half-tree pair has the
same mean in either direction. The shared lower-side central coin is
kept in the score and the flip proof accounts for its dependence. -/
theorem idealFaceMidpointScore_mean {p : I} (hp : 0 < (p : ℝ))
    (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1) :
    let μ := (idealFaceHalfLaw d p N).prod (idealFaceHalfLaw d p N)
    let F (z : IdealFaceHalf d N × IdealFaceHalf d N) := idealFaceMidpointScore p axis normal N k hk z.1 z.2
    Integrable F μ ∧ (∫ z, F z ∂μ) = idealFaceMean p axis normal k := by
  intro μ F
  let δ (z : IdealFaceHalf d N × IdealFaceHalf d N) := centralTreeDirection N (normal,true) z.1.2
  let D := directedScore p axis normal N k hk
  let H (b : Bool) (z : IdealFaceHalf d N × IdealFaceHalf d N) := if δ z = b then D b z else 0
  let flip (z : IdealFaceHalf d N × IdealFaceHalf d N) :=
    ((z.1.1,IdealDecoratedTree.flip (normal,true) N z.1.2),z.2)
  have hf : MeasurePreserving flip μ μ :=
    ((MeasurePreserving.id (geometricMeasure p)).prod
      (IdealDecoratedTree.flip_measurePreserving p (normal,true) N)).prod
        (MeasurePreserving.id (idealFaceHalfLaw d p N))
  have he (z) : F z = H false z + H true z := by
    have hz₀ : centralTreeDirection N (normal,true) z.1.2 = δ z := rfl
    cases hz : δ z <;> simp [F,H,D,directedScore,idealFaceMidpointScore,hz₀,hz]
  have hH (b : Bool) : Integrable (H b) μ := by
    have hi := (directedScore_mean hp axis normal N k hk b).1
    have he' : H b = {z | δ z = b}.indicator (D b) := by
      funext z
      simp [H,Set.indicator_apply]
    rw [he']
    exact hi.indicator (Set.to_countable _).measurableSet
  have hhalf (b : Bool) : (∫ z, H b z ∂μ) = idealFaceMean p axis normal k / 2 := by
    let other (z : IdealFaceHalf d N × IdealFaceHalf d N) := if δ z ≠ b then D b z else 0
    have ho (z) : H b (flip z) = other z := by
      have hδ : δ (flip z) = !δ z := centralTreeDirection_flip N (normal,true) z.1.2
      unfold H other
      rw [hδ,show D b (flip z) = D b z from directedScore_flip axis normal N k hk b z]
      cases b <;> cases δ z <;> simp
    have hoInt : Integrable other μ := by
      have he' : other = H b ∘ flip := funext fun z => (ho z).symm
      rw [he']
      exact ((hf.integrable_comp (measurable_of_countable (H b)).aestronglyMeasurable).2 (hH b))
    have hswap : (∫ z, other z ∂μ) = ∫ z, H b z ∂μ := by
      simp_rw [← ho]
      rw [← integral_map hf.measurable.aemeasurable
        (measurable_of_countable (H b)).aestronglyMeasurable,hf.map_eq]
    have hun : (fun z => H b z + other z) = D b := by
      funext z
      by_cases hz : δ z = b <;> simp [H,other,hz]
    have h : (∫ z, D b z ∂μ) = idealFaceMean p axis normal k :=
      (directedScore_mean hp axis normal N k hk b).2
    rw [← hun,integral_add (hH b) hoInt,hswap] at h
    linarith
  have hF : F = fun z => H false z + H true z := funext he
  rw [hF,integral_add (hH false) (hH true),hhalf false,hhalf true,add_halves]
  exact ⟨(hH false).add (hH true),rfl⟩

private theorem directedScore_fourth {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1) (b : Bool) :
    let μ := (idealFaceHalfLaw d p N).prod (idealFaceHalfLaw d p N)
    let F := directedScore p axis normal N k hk b
    Integrable (fun z => (F z)^4) μ ∧
      (∫ z, (F z)^4 ∂μ) ≤ (4 : ℝ)^4 * ((k : ℝ)^4+1)*5^5 := by
  intro μ F
  let c := portCoordinate axis (normal,b)/2
  let V (t : IdealDecoratedTree d N) := idealDecoratedCorrector p axis N k hk (some (normal,b)) t
  let T (z : IdealFaceHalf d N × IdealFaceHalf d N) := if b then z.2.2 else z.1.2
  let Q : ℝ := ((k : ℝ)^4+1)*5^5
  let f (j : Fin 4) (z : IdealFaceHalf d N × IdealFaceHalf d N) :=
    ![c*kineticLength p z.1.1,c*kineticLength p z.2.1,-c*(p : ℝ),V (T z)] j
  have hL : MeasurePreserving (fun z : IdealFaceHalf d N × IdealFaceHalf d N => z.1.1) μ (geometricMeasure p) :=
    measurePreserving_fst.comp measurePreserving_fst
  have hR : MeasurePreserving (fun z : IdealFaceHalf d N × IdealFaceHalf d N => z.2.1) μ (geometricMeasure p) :=
    measurePreserving_fst.comp measurePreserving_snd
  have hT : MeasurePreserving T μ (idealDecoratedLaw d p N) := by
    cases b
    · exact measurePreserving_snd.comp measurePreserving_fst
    · exact measurePreserving_snd.comp measurePreserving_snd
  have hc : c^4 ≤ 1 := by
    have he : portCoordinate axis (normal,b) = 0 ∨ portCoordinate axis (normal,b) = 1 ∨
        portCoordinate axis (normal,b) = -1 := by
      by_cases hh : axis = normal <;> cases b <;> simp [portCoordinate,Port.displacement,hh]
    rcases he with h | h | h <;> norm_num [c,h]
  have hW := kineticLength_power_bound hp 4
  have hcW : Integrable (fun z => (c*kineticLength p z)^4) (geometricMeasure p) ∧
      (∫ z, (c*kineticLength p z)^4 ∂geometricMeasure p) ≤ Q := by
    refine ⟨by simpa only [mul_pow] using hW.1.const_mul (c^4),?_⟩
    simp only [mul_pow,integral_const_mul]
    refine (mul_le_of_le_one_left (integral_nonneg fun _ => by positivity) hc).trans ?_
    have hh := hW.2
    norm_num at hh
    exact hh.trans (by dsimp [Q]; linarith [show 0 ≤ (k : ℝ)^4 by positivity])
  have hterm (j : Fin 4) : Integrable (fun z => (f j z)^4) μ ∧
      (∫ z, (f j z)^4 ∂μ) ≤ Q := by
    fin_cases j
    · let u (n : ℕ) := (c*kineticLength p n)^4
      refine ⟨(hL.integrable_comp hcW.1.aestronglyMeasurable).2 hcW.1,?_⟩
      change (∫ z : IdealFaceHalf d N × IdealFaceHalf d N, u z.1.1 ∂μ) ≤ Q
      have he := integral_map (μ := μ) hL.measurable.aemeasurable (measurable_of_countable u).aestronglyMeasurable
      rw [← he,hL.map_eq]
      exact hcW.2
    · let u (n : ℕ) := (c*kineticLength p n)^4
      refine ⟨(hR.integrable_comp hcW.1.aestronglyMeasurable).2 hcW.1,?_⟩
      change (∫ z : IdealFaceHalf d N × IdealFaceHalf d N, u z.2.1 ∂μ) ≤ Q
      have he := integral_map (μ := μ) hR.measurable.aemeasurable (measurable_of_countable u).aestronglyMeasurable
      rw [← he,hR.map_eq]
      exact hcW.2
    · change Integrable (fun _ => (-c*(p : ℝ))^4) μ ∧ (∫ _, (-c*(p : ℝ))^4 ∂μ) ≤ Q
      refine ⟨integrable_const _,?_⟩
      rw [integral_const]
      simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_pow,(show Even (4 : ℕ) by decide).neg_pow]
      exact ((mul_le_mul hc (pow_le_one₀ p.property.1 p.property.2) (by positivity)
        (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)).trans
        (by dsimp [Q]; linarith [show 0 ≤ (k : ℝ)^4 by positivity])
    · have hV := idealDecoratedCorrector_even_power hd hp axis N k hk (some (normal,b)) 4 (by decide) (by decide)
      let u (t : IdealDecoratedTree d N) := (V t)^4
      refine ⟨(hT.integrable_comp hV.1.aestronglyMeasurable).2 hV.1,?_⟩
      change (∫ z, u (T z) ∂μ) ≤ Q
      rw [← integral_map hT.measurable.aemeasurable (measurable_of_countable u).aestronglyMeasurable,hT.map_eq]
      have hh := hV.2
      norm_num at hh
      exact hh.trans (by dsimp [Q]; linarith)
  have he (z : IdealFaceHalf d N × IdealFaceHalf d N) : (F z)^4 = (∑ j : Fin 4, f j z)^4 := by
    cases b <;>
      simp only [F,directedScore,idealDecoratedMidpointScore,idealMidpointLength,f,Fin.sum_univ_succ,
        Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Bool.false_eq_true,ite_false,ite_true,V,T,c] <;> ring
  simp_rw [he]
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,Q,mul_assoc] using
    finset_even_power_bound (Finset.univ : Finset (Fin 4)) f 4 (by decide) (by decide) Q
      (fun j _ => hterm j) (fun j _ => measurable_of_countable (f j))

/-- Centered ideal face trials have a density-uniform fourth moment
on the same signed half-tree law used in the centered product. -/
theorem idealFaceMidpointScore_centered_fourth {d : ℕ} (hd : 0 < d) {p : I} (hp : 0 < (p : ℝ))
    (axis normal : Fin d) (N k : ℕ) (hk : k ≤ N+1) :
    let μ := (idealFaceHalfLaw d p N).prod (idealFaceHalfLaw d p N)
    let F (z : IdealFaceHalf d N × IdealFaceHalf d N) := idealFaceMidpointScore p axis normal N k hk z.1 z.2
    let C := 32 * (4 : ℝ)^4 * ((k : ℝ)^4+1)*5^5
    Integrable (fun z => (F z - idealFaceMean p axis normal k)^4) μ ∧
      (∫ z, (F z - idealFaceMean p axis normal k)^4 ∂μ) ≤ C := by
  intro μ F C
  let D := directedScore p axis normal N k hk
  let A := (4 : ℝ)^4 * ((k : ℝ)^4+1)*5^5
  have hD (b : Bool) :
      Integrable (fun z => (D b z)^4) μ ∧ (∫ z, (D b z)^4 ∂μ) ≤ A :=
    directedScore_fourth hd hp axis normal N k hk b
  have hLt (z) : (F z)^4 ≤ (D false z)^4+(D true z)^4 := by
    by_cases H : centralTreeDirection N (normal,true) z.1.2 = true
    · simp only [F,idealFaceMidpointScore,H,ite_true]
      exact le_add_of_nonneg_left (by positivity : 0 ≤ (D false z)^4)
    · simp only [F,idealFaceMidpointScore,H,ite_false]
      exact le_add_of_nonneg_right (by positivity : 0 ≤ (D true z)^4)
  have hi : Integrable (fun z => (F z)^4) μ :=
    ((hD false).1.add (hD true).1).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact hLt z)
  have hiA : (∫ z, (F z)^4 ∂μ) ≤ 2*A := by
    refine (integral_mono hi ((hD false).1.add (hD true).1) hLt).trans ?_
    rw [integral_add' (hD false).1 (hD true).1, two_mul]
    exact add_le_add (hD false).2 (hD true).2
  have hM := idealFaceMidpointScore_mean hp axis normal N k hk
  let m := idealFaceMean p axis normal k
  have he : (∫ z, F z ∂μ) = m := hM.2
  have hconv := (show Even (4 : ℕ) by decide).convexOn_pow (𝕜 := ℝ)
  have hj : m^4 ≤ ∫ z, (F z)^4 ∂μ := by
    rw [← he]
    exact hconv.map_integral_le (continuous_pow _).continuousOn isClosed_univ (ae_of_all _ (fun _ => trivial)) hM.1 hi
  have hdif (z) : (F z-m)^4 ≤ 8*((F z)^4+m^4) := by
    have h : (F z-m)^2 ≤ 2*((F z)^2+m^2) := by nlinarith only [sq_nonneg (F z+m)]
    have h₁ := pow_le_pow_left₀ (sq_nonneg _) h 2
    have h₂ : ((F z)^2+m^2)^2 ≤ 2*((F z)^4+m^4) := by nlinarith only [sq_nonneg ((F z)^2-m^2)]
    nlinarith only [h₁,h₂]
  have hi' := (hi.add (integrable_const (m^4))).const_mul (8 : ℝ)
  have hc : Integrable (fun z => (F z-m)^4) μ :=
    hi'.mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact hdif z)
  refine ⟨hc,(integral_mono hc hi' hdif).trans ?_⟩
  rw [integral_const_mul,integral_add' hi (integrable_const _),integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [show C = 32*A by dsimp [C,A]; ring]
  linarith [hj,hiA]

end
end LorentzMirror.Affine.Raw
