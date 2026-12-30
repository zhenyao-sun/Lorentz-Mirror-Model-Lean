import LorentzMirror.Homogenization.DyadicCutCap

open Filter MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Set the chosen physical flag to true, retaining all other flags. -/
def forceRootCut (root : PhysicalBond d) (c : PhysicalBond d → Bool) :
    PhysicalBond d → Bool :=
  fun b => if b = root then true else c b

theorem measurable_forceRootCut (root : PhysicalBond d) : Measurable (forceRootCut root) := by
  apply measurable_pi_iff.mpr
  intro b
  by_cases h : b = root
  · simpa [forceRootCut, h] using (measurable_const : Measurable
      (fun _ : PhysicalBond d → Bool => true))
  · simpa [forceRootCut, h] using measurable_pi_apply b

theorem forceRootCut_eq_of_cut {root : PhysicalBond d} {c : PhysicalBond d → Bool}
    (h : c root = true) : forceRootCut root c = c := by
  funext b
  by_cases hb : b = root <;> simp [forceRootCut, hb, h]

theorem forceRootCut_indep (root : PhysicalBond d) (rate : I) :
    IndepFun (forceRootCut root) (fun c => c root) (latticeCutLaw d rate) := by
  let S : Set (PhysicalBond d) := {root}ᶜ
  let U : Set (PhysicalBond d) := {root}
  have hi : iIndepFun (fun b (c : PhysicalBond d → Bool) => c b) (latticeCutLaw d rate) :=
    iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (fun _ => measurable_id)
  have hSU : Disjoint S U := disjoint_compl_left
  have h := hi.indepFun_set S U hSU (fun b => measurable_pi_apply b)
  let restore (r : S → Bool) (b : PhysicalBond d) : Bool :=
    if hb : b = root then true else r ⟨b, hb⟩
  have hm : Measurable restore := by
    apply measurable_pi_iff.mpr
    intro b
    by_cases h : b = root
    · simpa [restore, h] using (measurable_const : Measurable (fun _ : S → Bool => true))
    · simpa [restore, h] using (measurable_pi_apply (⟨b, h⟩ : S))
  exact h.comp hm (measurable_pi_apply (⟨root, rfl⟩ : U))

/-- Conditioning on the root flag being cut is exactly the same as
forcing it to be cut on the common sample. -/
theorem latticeCutLaw_cond_root (root : PhysicalBond d) (rate : I)
    (hr : 0 < (rate : ℝ)) {A : Set (PhysicalBond d → Bool)} (hA : MeasurableSet A) :
    (latticeCutLaw d rate)[A | {c | c root = true}] =
      latticeCutLaw d rate (forceRootCut root ⁻¹' A) := by
  let ν := latticeCutLaw d rate
  let B : Set (PhysicalBond d → Bool) := {c | c root = true}
  have hB : MeasurableSet B :=
    (measurable_pi_apply root : Measurable (fun c : PhysicalBond d → Bool => c root))
      (measurableSet_singleton true)
  have hI := (forceRootCut_indep root rate).measure_inter_preimage_eq_mul A {true} hA
    (measurableSet_singleton true)
  change ν ((forceRootCut root ⁻¹' A) ∩ B) = ν (forceRootCut root ⁻¹' A) * ν B at hI
  have hEq : A ∩ B = (forceRootCut root ⁻¹' A) ∩ B := by
    ext c
    change (c ∈ A ∧ c root = true) ↔ (forceRootCut root c ∈ A ∧ c root = true)
    by_cases h : c root = true
    · rw [forceRootCut_eq_of_cut h]
    · simp [h]
  have hn : ν B ≠ 0 := by
    have hm : ν B = ENNReal.ofReal (rate : ℝ) := by
      rw [show ν B = ν ((fun c : PhysicalBond d → Bool => c root) ⁻¹' {true}) by rfl,
        ← Measure.map_apply (measurable_pi_apply root) (measurableSet_singleton true)]
      dsimp only [ν]
      rw [latticeCutLaw, Measure.infinitePi_map_eval,
        bernoulliMeasure_apply_of_mem_of_notMem rate (measurableSet_singleton true)
          (by simp) (by decide)]
      exact ENNReal.ofReal_coe_nnreal.symm
    rw [hm]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  change ν[A | B] = ν (forceRootCut root ⁻¹' A)
  rw [cond_apply hB, inter_comm, hEq, hI, mul_comm (ν (forceRootCut root ⁻¹' A)),
    ← mul_assoc, ENNReal.inv_mul_cancel hn (measure_ne_top _ _), one_mul]

/-- The frozen escape event does not bias any non-root cut. This is the
exact common-field law used in the rooted dyadic cut-count estimate. -/
theorem cutSampleLaw_cond_escapingCutRoot_cuts (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    {A : Set (PhysicalBond d → Bool)} (hA : MeasurableSet A) :
    (cutSampleLaw d p rate)[Prod.snd ⁻¹' A | escapingCutRoot a] =
      latticeCutLaw d rate (forceRootCut (physicalBond a) ⁻¹' A) := by
  let ν := latticeCutLaw d rate
  let S : Set (Environment d) := {ω | Nonreturning ω a}
  let B : Set (PhysicalBond d → Bool) := {c | c (physicalBond a) = true}
  have hB : MeasurableSet B :=
    (measurable_pi_apply (physicalBond a) : Measurable
      (fun c : PhysicalBond d → Bool => c (physicalBond a)))
      (measurableSet_singleton true)
  have hEq : escapingCutRoot a ∩ Prod.snd ⁻¹' A = S ×ˢ (B ∩ A) := by
    ext z
    change ((z.1 ∈ S ∧ z.2 ∈ B) ∧ z.2 ∈ A) ↔ (z.1 ∈ S ∧ z.2 ∈ B ∧ z.2 ∈ A)
    tauto
  rw [cond_apply (measurableSet_escapingCutRoot a), hEq, escapingCutRoot_weight,
    cutSampleLaw, Measure.prod_prod, ← latticeCutLaw_root a rate]
  have hc : ν B ≠ 0 := by
    rw [show ν B = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root a rate]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  have he : (((environmentLaw d p) S * ν B)⁻¹ * ((environmentLaw d p) S * ν (B ∩ A))) =
      (ν B)⁻¹ * ν (B ∩ A) := by
    rw [ENNReal.mul_inv (Or.inr (measure_ne_top _ _) : (environmentLaw d p) S ≠ 0 ∨ ν B ≠ ∞)
      (Or.inl (measure_ne_top _ _) : (environmentLaw d p) S ≠ ∞ ∨ ν B ≠ 0)]
    calc
      _ = (((environmentLaw d p) S)⁻¹ * (environmentLaw d p) S) *
          ((ν B)⁻¹ * ν (B ∩ A)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hp (measure_ne_top _ _), one_mul]
  rw [he, ← cond_apply hB]
  exact latticeCutLaw_cond_root (physicalBond a) rate hr hA

theorem unforcedCutCount_forceRootCut (root : PhysicalBond d) (W : Finset (PhysicalBond d))
    (c : PhysicalBond d → Bool) :
    unforcedCutCount W (forceRootCut root c) = rootedCutCount root W c := by
  have hsum : unforcedCutCount (W.erase root) (forceRootCut root c) =
      unforcedCutCount (W.erase root) c := by
    apply Finset.sum_congr rfl
    intro b hb
    simp [cutBit, forceRootCut, Finset.ne_of_mem_erase hb]
  by_cases h : root ∈ W
  · rw [rootedCutCount, if_pos h]
    have hmain := Finset.add_sum_erase W (fun b => cutBit b (forceRootCut root c)) h
    change cutBit root (forceRootCut root c) +
      unforcedCutCount (W.erase root) (forceRootCut root c) =
      unforcedCutCount W (forceRootCut root c) at hmain
    rw [hsum, cutBit, forceRootCut, ite_eq_left rfl, ite_eq_left (show true = true from rfl)] at hmain
    exact hmain.symm
  · simpa [rootedCutCount, h, Finset.erase_eq_of_notMem h] using hsum

theorem rooted_dyadic_cube_cut_cap_on_escape (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (R N : ℕ) (hR : 0 < R) (hd : 0 < d) {K : ℝ}
    (hK : 2 ≤ K) (hKC : 2 * ((2 * d : ℝ) * 21 ^ d) ≤ K) :
    let C := (2 * d : ℝ) * 21 ^ d
    ((cutSampleLaw d p rate)[{z | ∃ j < N,
      K * (1 + ((rate : ℝ) * (R : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ j) ≤
        unforcedCutCount (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)) z.2} |
      escapingCutRoot a]).toReal ≤ 4 * C / K + 8 * C / K ^ 2 := by
  let A : Set (PhysicalBond d → Bool) := {c | ∃ j < N,
    K * (1 + ((rate : ℝ) * (R : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ j) ≤
      unforcedCutCount (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)) c}
  have hA : MeasurableSet A := by
    dsimp only [A]
    simp only [Set.setOf_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : j < N
    · simp only [hj, true_and]
      exact measurableSet_le measurable_const (Finset.measurable_sum _ fun b _ => measurable_cutBit b)
    · simp [hj]
  change ((cutSampleLaw d p rate)[Prod.snd ⁻¹' A | escapingCutRoot a]).toReal ≤ _
  rw [cutSampleLaw_cond_escapingCutRoot_cuts p a rate hr hp hA]
  have he : forceRootCut (physicalBond a) ⁻¹' A =
      {c | ∃ j < N, K * (1 + ((rate : ℝ) * (R : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ j) ≤
        rootedCutCount (physicalBond a) (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)) c} := by
    ext c
    simp [A, unforcedCutCount_forceRootCut]
  rw [he]
  exact rooted_dyadic_cube_cut_cap (physicalBond a) rate R N hR hd hK hKC

end LorentzMirror.Homogenization
