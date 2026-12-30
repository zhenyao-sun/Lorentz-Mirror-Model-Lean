module

public import Lorentz.UniqueRay.Approximation

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped Topology Classical

/-- A measurable two-valued sign that alternates on surviving particles
gives a local test and a positive-measure event with eventual positivity
on every confined interval of quadratic length. -/
theorem exists_positive_confined_sign_event_ae {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) {sign : ParticleState → ℝ} (hm : Measurable sign)
    (hsign : ∀ s, sign s = 1 ∨ sign s = -1)
    (hflip : ∀ᵐ s ∂(particleLaw q hq).restrict rootSurvival,
      sign (particleShift s) = -sign s)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ (B : Set ParticleState) (c : ℝ) (G : Set ParticleState),
      LocalEvent B ∧ (c = 1 ∨ c = -1) ∧ MeasurableSet G ∧
      G ⊆ rootSurvival ∧ 0 < (particleLaw q hq).real G ∧
      ∀ s ∈ G, ∀ W ≥ (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ start length : ℕ,
        ((start + length : ℕ) : ℝ) ≤ C * (r : ℝ) ^ 2 →
        δ * (r : ℝ) ^ 2 ≤ (length : ℝ) →
        W * (r : ℝ) < ∑ j ∈ Finset.range length,
          (-1 : ℝ) ^ (start + j) * (c * (if particleShift^[start + j] s ∈ B then 1 else -1)) := by
  let μ := particleLaw q hq
  let ν := μ.restrict rootSurvival
  let η := δ / (2 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  have hmargin : η * C < δ := by
    have he : η * C = δ / 2 := by
      dsimp [η]
      field_simp
    rw [he]
    linarith
  obtain ⟨B, hB, c, hc, hpositive⟩ := exists_local_sign_uniform_prefix_error ν
    h.positive_restricted_particleLaw (particleShift_measurePreserving_on_survival q hq)
    hm hsign hη
  let raw (s : ParticleState) := if s ∈ B then (1 : ℝ) else -1
  let err (s : ParticleState) := |raw s - sign s|
  let E := {s | sign s = c ∧ ∀ n : ℕ, prefixSum particleShift err n s ≤ η * (n : ℝ)}
  let F := {s : ParticleState | ∀ j : ℕ,
    sign (particleShift (particleShift^[j] s)) = -sign (particleShift^[j] s)}
  let G := rootSurvival ∩ (E ∩ F)
  have haF : ∀ᵐ s ∂ν, s ∈ F :=
    ae_all_iff.mpr fun j ↦
      ((particleShift_measurePreserving_on_survival q hq).iterate j).quasiMeasurePreserving.ae hflip
  have hmF : MeasurableSet F := by
    have hEq : F = ⋂ j : ℕ,
        {s | sign (particleShift (particleShift^[j] s)) = -sign (particleShift^[j] s)} := by
      ext s
      simp [F]
    rw [hEq]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hj := measurable_particleShift.iterate j
    exact measurableSet_eq_fun (hm.comp (measurable_particleShift.comp hj)) (hm.comp hj).neg
  have hraw : Measurable raw := Measurable.ite hB.measurable measurable_const measurable_const
  have herr : Measurable err := continuous_abs.measurable.comp (hraw.sub hm)
  have hE : MeasurableSet E := by
    have he : E = {s | sign s = c} ∩ ⋂ n : ℕ,
        {s | prefixSum particleShift err n s ≤ η * (n : ℝ)} := by
      ext s
      simp [E]
    rw [he]
    exact (measurableSet_eq_fun hm measurable_const).inter
      (MeasurableSet.iInter fun n ↦ measurableSet_le
        (measurable_prefixSum measurable_particleShift herr n) measurable_const)
  have hG : MeasurableSet G := measurableSet_rootSurvival.inter (hE.inter hmF)
  have hGpos : 0 < μ.real G := by
    have he : ν.real E = μ.real G := by
      rw [Measure.real_def, Measure.real_def]
      congr 1
      calc
        ν E = ν (E ∩ F) := (measure_inter_conull (ae_iff.mp haF)).symm
        _ = μ G := by rw [Measure.restrict_apply (hE.inter hmF), Set.inter_comm]
    exact he ▸ hpositive
  refine ⟨B, c, G, hB, hc, hG, Set.inter_subset_left, hGpos, ?_⟩
  intro s hs W hW
  let sign' (t : ParticleState) := c * sign t
  let obs (t : ParticleState) := c * raw t
  have hsignVal (j : ℕ) : sign' (particleShift^[j] s) = (-1 : ℝ) ^ j := by
    induction j with
    | zero =>
      have h := hs.2.1.1
      change sign s = c at h
      simp only [Function.iterate_zero_apply, pow_zero, sign', h]
      rcases hc with rfl | rfl <;> norm_num
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change c * sign (particleShift (particleShift^[j] s)) = _
      rw [hs.2.2 j, mul_neg, pow_succ]
      change -sign' (particleShift^[j] s) = _
      rw [ih]
      ring
  have herr' (n : ℕ) :
      prefixSum particleShift (fun t ↦ |obs t - sign' t|) n s ≤ η * (n : ℝ) := by
    have he (t : ParticleState) : |obs t - sign' t| = err t := by
      dsimp [obs, sign', err]
      rw [← mul_sub, abs_mul]
      rcases hc with rfl | rfl <;> norm_num
    simpa only [he] using hs.2.1.2 n
  exact eventually_alternating_confined_segment_pos_of_values particleShift sign' obs s
    hsignVal hη.le hW hmargin herr'

theorem exists_positive_confined_sign_event {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) {sign : ParticleState → ℝ} (hm : Measurable sign)
    (hsign : ∀ s, sign s = 1 ∨ sign s = -1)
    (hflip : ∀ s ∈ rootSurvival, sign (particleShift s) = -sign s)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ (B : Set ParticleState) (c : ℝ) (G : Set ParticleState),
      LocalEvent B ∧ (c = 1 ∨ c = -1) ∧ MeasurableSet G ∧
      G ⊆ rootSurvival ∧ 0 < (particleLaw q hq).real G ∧
      ∀ s ∈ G, ∀ W ≥ (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ start length : ℕ,
        ((start + length : ℕ) : ℝ) ≤ C * (r : ℝ) ^ 2 →
        δ * (r : ℝ) ^ 2 ≤ (length : ℝ) →
        W * (r : ℝ) < ∑ j ∈ Finset.range length,
          (-1 : ℝ) ^ (start + j) * (c * (if particleShift^[start + j] s ∈ B then 1 else -1)) :=
  exists_positive_confined_sign_event_ae h hm hsign
    ((ae_restrict_mem measurableSet_rootSurvival).mono hflip) hC hδ

end Lorentz.UniqueRay
