module

public import Lorentz.UniqueRay

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem flagWeight_pair (q rate : ℝ) (b : Pairing) (hrate : 0 ≤ rate)
    (hsmall : rate / 3 ≤ (pairingWeight q b).toReal) :
    ENNReal.ofReal (flagMass q rate b true) + ENNReal.ofReal (flagMass q rate b false) =
      pairingWeight q b := by
  rw [← ENNReal.ofReal_add (flagMass_nonneg q rate b hrate hsmall true)
    (flagMass_nonneg q rate b hrate hsmall false), add_comm, flagMass_marginal,
    ENNReal.ofReal_toReal]
  cases b <;> simp [pairingWeight]

theorem flagWeight_sum (q rate : ℝ) (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    ∑ z : Pairing × Bool, ENNReal.ofReal (flagMass q rate z.1 z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, flagWeight_pair q rate _ hrate (hsmall _)]
  exact pairing_sum q hq

noncomputable def flagSiteLaw (q rate : ℝ) (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    Measure (Pairing × Bool) :=
  (PMF.ofFintype _ (flagWeight_sum q rate hq hrate hsmall)).toMeasure

instance flagSiteLaw_probability (q rate : ℝ) (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    IsProbabilityMeasure (flagSiteLaw q rate hq hrate hsmall) := by
  unfold flagSiteLaw
  infer_instance

@[simp] theorem flagSiteLaw_singleton (q rate : ℝ) (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) (z : Pairing × Bool) :
    flagSiteLaw q rate hq hrate hsmall {z} = ENNReal.ofReal (flagMass q rate z.1 z.2) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)

theorem flagSiteLaw_map_fst (q rate : ℝ) (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    (flagSiteLaw q rate hq hrate hsmall).map Prod.fst = pairingLaw q hq := by
  apply Measure.ext_of_singleton
  intro b
  have heq : Prod.fst ⁻¹' ({b} : Set Pairing) =
      ({(b, true)} : Set (Pairing × Bool)) ∪ {(b, false)} := by
    ext z
    rcases z with ⟨b', f⟩
    cases f <;> simp
  rw [Measure.map_apply measurable_fst (measurableSet_singleton b), heq,
    measure_union (by simp) (measurableSet_singleton _), pairingLaw_singleton]
  simp only [flagSiteLaw_singleton]
  exact flagWeight_pair q rate b hrate (hsmall b)

abbrev FlaggedConfig := Vertex → Pairing × Bool

theorem rateAt_nonneg (rate : ℝ) (sites : Finset Vertex) (x : Vertex)
    (hrate : 0 ≤ rate) : 0 ≤ (if x ∈ sites then rate else 0) := by
  split <;> simp [hrate]

theorem rateAt_small (q rate : ℝ) (sites : Finset Vertex) (x : Vertex)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) (b : Pairing) :
    (if x ∈ sites then rate else 0) / 3 ≤ (pairingWeight q b).toReal := by
  split
  · exact hsmall b
  · simp

/-- The extended iid field uses flags only in the prescribed window. -/
noncomputable def flaggedLaw (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) : Measure FlaggedConfig :=
  Measure.infinitePi fun x ↦ flagSiteLaw q (if x ∈ sites then rate else 0) hq
    (rateAt_nonneg rate sites x hrate) (rateAt_small q rate sites x hsmall)

theorem flaggedLaw_physical_marginal (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    (flaggedLaw q rate sites hq hrate hsmall).map (fun ω x ↦ (ω x).1) = iidLaw q hq := by
  rw [flaggedLaw, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_fst), iidLaw]
  simp_rw [flagSiteLaw_map_fst]

theorem flaggedLaw_flag_off (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    ∀ᵐ ω ∂flaggedLaw q rate sites hq hrate hsmall, ∀ x ∉ sites, (ω x).2 = false := by
  rw [ae_all_iff]
  intro x
  by_cases hx : x ∈ sites
  · exact ae_of_all _ fun _ h ↦ (h hx).elim
  · simp only [hx, not_false_eq_true, true_implies]
    let μx := flagSiteLaw q (if x ∈ sites then rate else 0) hq
      (rateAt_nonneg rate sites x hrate) (rateAt_small q rate sites x hsmall)
    have hmap :
        (flaggedLaw q rate sites hq hrate hsmall).map (fun ω ↦ ω x) = μx :=
      Measure.infinitePi_map_eval _ _
    have hnull : μx {z | ¬ z.2 = false} = 0 := by
      have he : {z : Pairing × Bool | ¬ z.2 = false} = ⋃ b : Pairing, {(b, true)} := by
        ext z
        rcases z with ⟨b, f⟩
        cases f <;> simp
      rw [he]
      apply measure_iUnion_null
      intro b
      simp [μx, hx, flagMass]
    apply ae_iff.mpr
    rw [← hmap, Measure.map_apply (measurable_pi_apply x)
      ((measurableSet_eq_fun measurable_snd measurable_const).compl)] at hnull
    exact hnull

theorem flaggedLaw_cylinder (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (read : Finset Vertex) (pattern : FlaggedConfig) :
    flaggedLaw q rate sites hq hrate hsmall
      (Set.pi (↑read : Set Vertex) (fun x ↦ {pattern x})) =
      ∏ x ∈ read,
        ENNReal.ofReal (flagMass q (if x ∈ sites then rate else 0) (pattern x).1 (pattern x).2) := by
  rw [flaggedLaw, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  simp

theorem flaggedLaw_indep_inside_outside (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) (region : Set Vertex) :
    (fun ω : FlaggedConfig ↦ region.domRestrict ω) ⟂ᵢ[flaggedLaw q rate sites hq hrate hsmall]
      (fun ω : FlaggedConfig ↦ regionᶜ.domRestrict ω) := by
  unfold flaggedLaw
  exact (iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)).indepFun_set
    region regionᶜ disjoint_compl_right (fun x ↦ measurable_pi_apply x)

theorem flag_probability_given_pairing_ge (q rate : ℝ) (hq : 0 < q ∧ q < 1)
    (hrate : 0 ≤ rate) (b : Pairing) :
    rate / 3 ≤ (rate / 3) / (pairingWeight q b).toReal := by
  have hwtop := ne_top_of_le_ne_top ENNReal.one_ne_top (pairingWeight_le_one q hq b)
  have hwpos := ENNReal.toReal_pos (pairingWeight_pos q hq b).ne' hwtop
  have hwle : (pairingWeight q b).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pairingWeight_le_one q hq b)
  exact (le_div_iff₀ hwpos).mpr
    (mul_le_of_le_one_right (div_nonneg hrate (by norm_num)) hwle)

theorem flaggedLaw_all_off_given_pattern (q rate : ℝ) (sites read : Finset Vertex)
    (hread : read ⊆ sites) (pattern : Config)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    (flaggedLaw q rate sites hq hrate hsmall).real
      (Set.pi (↑read : Set Vertex) (fun x ↦ {(pattern x, false)})) /
      (iidLaw q hq).real (patternCylinder read pattern) =
      ∏ x ∈ read, (1 - (rate / 3) / (pairingWeight q (pattern x)).toReal) := by
  rw [Measure.real_def, Measure.real_def, flaggedLaw_cylinder q rate sites hq hrate hsmall
      read (fun x ↦ (pattern x, false)), iidLaw_patternCylinder,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  have hwtop := ne_top_of_le_ne_top ENNReal.one_ne_top (pairingWeight_le_one q hq (pattern x))
  have hwpos := ENNReal.toReal_pos (pairingWeight_pos q hq (pattern x)).ne' hwtop
  simp only [ite_eq_left (hread hx), flagMass, Bool.false_eq_true, ite_false]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hsmall (pattern x))), sub_div, div_self hwpos.ne']

theorem flaggedLaw_all_off_given_pattern_le (q rate : ℝ) (sites read : Finset Vertex)
    (hread : read ⊆ sites) (pattern : Config)
    (hq : 0 < q ∧ q < 1) (hrate : 0 ≤ rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal) :
    (flaggedLaw q rate sites hq hrate hsmall).real
      (Set.pi (↑read : Set Vertex) (fun x ↦ {(pattern x, false)})) /
      (iidLaw q hq).real (patternCylinder read pattern) ≤ (1 - rate / 3) ^ read.card := by
  rw [flaggedLaw_all_off_given_pattern q rate sites read hread pattern hq hrate hsmall,
    ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro x _
    have hwtop := ne_top_of_le_ne_top ENNReal.one_ne_top (pairingWeight_le_one q hq (pattern x))
    have hwpos := ENNReal.toReal_pos (pairingWeight_pos q hq (pattern x)).ne' hwtop
    exact sub_nonneg.mpr ((div_le_iff₀ hwpos).mpr (by simpa using hsmall (pattern x)))
  · intro x _
    exact sub_le_sub_left (flag_probability_given_pairing_ge q rate hq hrate (pattern x)) 1

end Lorentz.UniqueRay
