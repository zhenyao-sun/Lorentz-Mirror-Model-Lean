import LorentzMirror.Moments.Sampling
import LorentzMirror.Moments.GeometricMoment
import LorentzMirror.Escape.Retention.Trail
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval

namespace LorentzMirror.Moments

noncomputable section

variable {d : ℕ}

def latticeCutLaw (d : ℕ) (rate : I) : Measure (PhysicalBond d → Bool) :=
  Measure.infinitePi fun _ => bernoulliMeasure true false rate

instance (d : ℕ) (rate : I) : IsProbabilityMeasure (latticeCutLaw d rate) := by
  unfold latticeCutLaw
  infer_instance

/-- Reading independent cut flags along distinct specified bonds preserves
their product law, regardless of the physical order of those bonds. -/
theorem latticeCutLaw_map_injective {J : Type*} [Fintype J] (rate : I)
    (b : J → PhysicalBond d) (hb : Function.Injective b) :
    (latticeCutLaw d rate).map (fun c j => c (b j)) =
      Measure.pi fun _ => bernoulliMeasure true false rate := by
  have h := iIndepFun_infinitePi
    (P := fun _ : PhysicalBond d => bernoulliMeasure true false rate)
    (X := fun _ u => u) (fun _ => measurable_id)
  have h' := iIndepFun.precomp hb h
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply (b j)).aemeasurable)] at h'
  change (latticeCutLaw d rate).map (fun c j => c (b j)) = _ at h'
  simpa only [latticeCutLaw, Measure.infinitePi_map_eval] using h'

theorem frozen_ray_cut_pattern (ω : Environment d) (s : State d) (hnr : Nonreturning ω s)
    (rate : I) (N : ℕ) (flags : Fin N → Bool) :
    latticeCutLaw d rate {c | ∀ k : Fin N, c (physicalBond (stateAt ω s k.val)) = flags k} =
      ∏ k, bernoulliMeasure true false rate {flags k} := by
  let b (k : Fin N) := physicalBond (stateAt ω s k.val)
  have hb : Function.Injective b :=
    (Retention.nonreturning_bond_injective ω hnr).comp Fin.val_injective
  let u : Set (Fin N → Bool) := Set.univ.pi (fun k => {flags k})
  have hm : Measurable (fun (c : PhysicalBond d → Bool) (k : Fin N) => c (b k)) :=
    Measurable.of_eval fun k => measurable_pi_apply (b k)
  have hu : MeasurableSet u := MeasurableSet.univ_pi fun k => measurableSet_singleton (flags k)
  have he :
      {c : PhysicalBond d → Bool | ∀ k : Fin N, c (physicalBond (stateAt ω s k.val)) = flags k} =
        (fun (c : PhysicalBond d → Bool) (k : Fin N) => c (b k)) ⁻¹' u := by
    ext c
    simp [u, b]
  rw [he, ← Measure.map_apply hm hu, latticeCutLaw_map_injective rate b hb, Measure.pi_pi]

/-- For a fixed nonreturning frozen ray, the initial cut followed by exactly
`n` uncut bonds and then a second cut has the geometric cylinder weight.
Both terminal labels are counted separately elsewhere in the finite network. -/
theorem two_cut_clock_weight (ω : Environment d) (s : State d) (hnr : Nonreturning ω s)
    (rate : I) (n : ℕ) :
    latticeCutLaw d rate {c |
      c (physicalBond (stateAt ω s 0)) = true ∧
      (∀ j : ℕ, 0 < j → j ≤ n → c (physicalBond (stateAt ω s j)) = false) ∧
      c (physicalBond (stateAt ω s (n + 1))) = true} =
      (bernoulliMeasure true false rate {true}) ^ 2 *
        (bernoulliMeasure true false rate {false}) ^ n := by
  let flags (k : Fin (n + 2)) : Bool := decide (k.val = 0 ∨ k.val = n + 1)
  have he :
      {c : PhysicalBond d → Bool |
        c (physicalBond (stateAt ω s 0)) = true ∧
        (∀ j : ℕ, 0 < j → j ≤ n → c (physicalBond (stateAt ω s j)) = false) ∧
        c (physicalBond (stateAt ω s (n + 1))) = true} =
      {c | ∀ k : Fin (n + 2), c (physicalBond (stateAt ω s k.val)) = flags k} := by
    ext c
    constructor
    · rintro ⟨h0, hm, h1⟩ k
      have hk := k.isLt
      by_cases h : k.val = 0 ∨ k.val = n + 1
      · rw [show flags k = true from decide_eq_true h]
        rcases h with h | h
        · rwa [h]
        · rwa [h]
      · rw [show flags k = false from decide_eq_false_iff_not.mpr h]
        exact hm k.val (by omega) (by omega)
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [flags] using h ⟨0, by omega⟩
      · intro j hj hjn
        have hne : j ≠ n + 1 := by omega
        have ht := h ⟨j, by omega⟩
        change c (physicalBond (stateAt ω s j)) = decide (j = 0 ∨ j = n + 1) at ht
        rwa [decide_eq_false_iff_not.mpr (show ¬(j = 0 ∨ j = n + 1) by omega)] at ht
      · simpa [flags] using h ⟨n + 1, by omega⟩
  rw [he, frozen_ray_cut_pattern ω s hnr, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hmiddle (k : Fin n) : flags (Fin.castSucc (Fin.succ k)) = false := by
    have hk := k.isLt
    simp only [flags, Fin.val_castSucc, Fin.val_succ, decide_eq_false_iff_not]
    omega
  simp only [hmiddle, Fin.prod_const]
  have hzero : flags (Fin.castSucc (0 : Fin (n + 1))) = true := by simp [flags]
  have hlast : flags (Fin.last (n + 1)) = true := by simp [flags]
  rw [hzero, hlast, pow_two]
  ac_rfl

/-- The two-cut geometric cylinder evaluated as a real probability. -/
theorem two_cut_clock_real (ω : Environment d) (s : State d) (hnr : Nonreturning ω s)
    (rate : I) (n : ℕ) :
    (latticeCutLaw d rate).real {c |
      c (physicalBond (stateAt ω s 0)) = true ∧
      (∀ j : ℕ, 0 < j → j ≤ n → c (physicalBond (stateAt ω s j)) = false) ∧
      c (physicalBond (stateAt ω s (n + 1))) = true} =
      (rate : ℝ)^2 * (1 - (rate : ℝ))^n := by
  rw [measureReal_def, two_cut_clock_weight ω s hnr rate n,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
  change (bernoulliMeasure true false rate).real {true} ^ 2 *
    (bernoulliMeasure true false rate).real {false} ^ n = _
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]

/-- From the two-cut bound at admissible rates to the exact diffusive
power. This version cancels the two physical terminal cut factors. -/
theorem pointwise_41_20_of_two_cut_moment {M : ℕ → ℝ} {C T δ : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hM : ∀ n, 0 ≤ M n)
    (htriangle : ∀ N j : ℕ, 0 < j → j < N → M N ≤ T * (M j + M (N-j)))
    (hcut : ∀ (l : ℝ), 0 < l → l ≤ δ → ∀ n : ℕ,
      l^2 * (∑ j ∈ Finset.range (n+1), (1-l)^j * M (j+1)) ≤ C * l^(-(1/40) : ℝ))
    (n : ℕ) (hn : 1 / (2 * (n+2 : ℕ) : ℝ) ≤ δ) :
    M (n+2) ≤ (8 * T * C * (2 : ℝ)^(81/40 : ℝ)) * ((n+2 : ℕ) : ℝ)^(41/40 : ℝ) := by
  let Q := (2 * (n+2 : ℕ) : ℝ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hrate : 0 < 1/Q := by positivity
  have h := hcut (1/Q) hrate hn n
  have hh : (∑ j ∈ Finset.range (n+1), (1-1/Q)^j * M (j+1)) ≤
      (C * (1/Q)^(-(1/40) : ℝ)) / (1/Q)^2 := by
    apply (le_div_iff₀ (pow_pos hrate 2)).2
    rw [mul_comm]
    exact h
  have hscale : (1/Q)^(-(1/40) : ℝ) / (1/Q)^2 = Q^(81/40 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hrate]
    rw [one_div, Real.inv_rpow hQ.le, ← Real.rpow_neg hQ.le]
    norm_num
  rw [mul_div_assoc, hscale] at hh
  have hbound := pointwise_moment_of_geometric (r := 41/20) hC hT hM htriangle n
    (by simpa only [Q, show (1 + (41/20 : ℝ) / 2) = 81/40 by norm_num] using hh)
  simpa only [show (1 + (41/20 : ℝ) / 2) = 81/40 by norm_num,
    show ((41/20 : ℝ) / 2) = 41/40 by norm_num, show (1 + 41/40 : ℝ) = 81/40 by norm_num] using hbound

end

end LorentzMirror.Moments
