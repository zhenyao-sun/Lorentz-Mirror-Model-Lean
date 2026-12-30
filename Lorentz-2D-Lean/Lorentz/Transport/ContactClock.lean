module

public import Lorentz.ExposureLocalLaw
public import Lorentz.ExposurePotentialCount

@[expose] public section

namespace Lorentz.Transport

open Exposure MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Count physical contacts lost to potential tiles. Many contacts may
have the same controlling tile and then use the same lifetime. -/
noncomputable def potentialContacts {I ι : Type*} (contacts : Finset I) (owner : I → ι)
    (S : ℝ) (v : ι ⊕ ι → ℝ) : ℕ :=
  open Classical in (contacts.filter fun i ↦ S < v (.inl (owner i))).card

private theorem potentialContacts_cast_eq {I ι : Type*} (contacts : Finset I) (owner : I → ι)
    (S : ℝ) (v : ι ⊕ ι → ℝ) :
    (potentialContacts contacts owner S v : ℝ≥0∞) =
      ∑ i ∈ contacts, (if S < v (.inl (owner i)) then 1 else 0) := by
  classical
  simp [potentialContacts]

private theorem clockLaw_one_survival {ι : Type*} [Fintype ι] (i : ι) {S : ℝ} (hS : 0 ≤ S) :
    clockLaw ι {v | S < v (.inl i)} = ENNReal.ofReal (Real.exp (-S)) := by
  let _ : ∀ j : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : (clockLaw ι).map (Function.eval (.inl i)) = expMeasure 1 :=
    (measurePreserving_eval (fun j : ι ⊕ ι ↦ expMeasure (exposureClockRate j))
      (Sum.inl i : ι ⊕ ι)).map_eq
  change clockLaw ι ((Function.eval (.inl i)) ⁻¹' Set.Ioi S) = _
  rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hm]
  have ht := expMeasure_tail (by norm_num : (0 : ℝ) < 1) hS
  rw [one_mul] at ht
  rw [← ht, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- A fixed return family loses at least half its contact sites with
probability at most twice the startup survival probability. -/
theorem potentialContacts_half_tail {I ι : Type*} [Fintype ι]
    (contacts : Finset I) (owner : I → ι) (hne : contacts.Nonempty) {S : ℝ} (hS : 0 ≤ S) :
    clockLaw ι {v | contacts.card ≤ 2 * potentialContacts contacts owner S v} ≤
      2 * ENNReal.ofReal (Real.exp (-S)) := by
  classical
  let p := ENNReal.ofReal (Real.exp (-S))
  let X (i : I) (v : ι ⊕ ι → ℝ) : ℝ≥0∞ := if S < v (.inl (owner i)) then 1 else 0
  have hX (i : I) : Measurable (X i) := Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const
  have hmm : Measurable (fun v ↦ ∑ i ∈ contacts, X i v) :=
    contacts.measurable_sum fun i _ ↦ hX i
  have hint (i : I) : ∫⁻ v, X i v ∂clockLaw ι = p := by
    let E : Set (ι ⊕ ι → ℝ) := {v | S < v (.inl (owner i))}
    have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_pi_apply _)
    have he : X i = E.indicator (fun _ ↦ 1) := rfl
    rw [he, lintegral_indicator_const hE, one_mul]
    exact clockLaw_one_survival (owner i) hS
  have hcard : (contacts.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  let threshold : ℝ≥0∞ := contacts.card / 2
  have hth : threshold ≠ 0 :=
    (ENNReal.div_pos_iff.mpr ⟨hcard, ENNReal.ofNat_ne_top⟩).ne'
  have htop : threshold ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num)
  have hdom : {v | contacts.card ≤ 2 * potentialContacts contacts owner S v} ⊆
      {v | threshold ≤ ∑ i ∈ contacts, X i v} := by
    intro v hv
    change threshold ≤ ∑ i ∈ contacts, X i v
    rw [← potentialContacts_cast_eq contacts owner S v]
    have hn : contacts.card ≤ 2 * potentialContacts contacts owner S v := hv
    exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
      (by exact_mod_cast (by simpa [mul_comm] using hn : contacts.card ≤ potentialContacts contacts owner S v * 2))
  refine (measure_mono hdom).trans ((meas_ge_le_lintegral_div hmm.aemeasurable hth htop).trans_eq ?_)
  rw [lintegral_finsetSum _ (fun i _ ↦ hX i)]
  simp only [hint, Finset.sum_const, nsmul_eq_mul]
  change (contacts.card : ℝ≥0∞) * p / ((contacts.card : ℝ≥0∞) / 2) = _
  have hcancel : threshold * 2 = contacts.card := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  change (contacts.card : ℝ≥0∞) * p / threshold = 2 * p
  rw [← hcancel, mul_assoc, mul_comm threshold, ENNReal.mul_div_cancel_right hth htop]

/-- Candidate contacts from different route units read disjoint lifetime
blocks. Their failures multiply under the original clock law. Within one
unit all correlations between contacts are retained. -/
theorem potentialContacts_all_units_tail {ι U I : Type*} [Fintype ι] [Fintype U] [DecidableEq ι]
    (contacts : U → Finset I) (owner : U → I → ι) (hne : ∀ u, (contacts u).Nonempty)
    (hsep : Pairwise fun u v ↦ Disjoint ((contacts u).image (owner u)) ((contacts v).image (owner v)))
    {S : ℝ} (hS : 0 ≤ S) :
    clockLaw ι {v | ∀ u, (contacts u).card ≤ 2 * potentialContacts (contacts u) (owner u) S v} ≤
      (2 * ENNReal.ofReal (Real.exp (-S))) ^ Fintype.card U := by
  classical
  let μ (i : ι ⊕ ι) := expMeasure (exposureClockRate i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_expMeasure (by cases i <;> norm_num [μ, exposureClockRate])
  let block (u : U) := (contacts u).image (fun i ↦ Sum.inl (owner u i) : I → ι ⊕ ι)
  have hdis : Pairwise fun u v ↦ Disjoint (block u) (block v) := by
    intro u v huv
    apply Finset.disjoint_left.2
    intro k hk hl
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hk
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hl
    have he := Sum.inl.inj (hei.trans hej.symm)
    exact Finset.disjoint_left.mp (hsep huv) (Finset.mem_image_of_mem _ hi)
      (Finset.mem_image.mpr ⟨j,hj,he.symm⟩)
  let project (x : ι ⊕ ι → ℝ) (u : U) (i : block u) := x i.val
  have hp : Measurable project :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hprod : (clockLaw ι).map project = Measure.pi (fun u ↦ Measure.pi (fun i : block u ↦ μ i)) :=
    pi_map_blockRestrictions μ block hdis
  let count (u : U) (x : block u → ℝ) : ℕ :=
    ((contacts u).attach.filter fun i ↦ S < x ⟨.inl (owner u i.val),
      Finset.mem_image_of_mem _ i.property⟩).card
  let fail (u : U) : Set (block u → ℝ) := {x | (contacts u).card ≤ 2 * count u x}
  have hf (u : U) : MeasurableSet (fail u) := by
    apply measurableSet_le measurable_const
    apply Measurable.const_mul
    unfold count
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact (contacts u).attach.measurable_sum fun i _ ↦ Measurable.ite
      (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const
  have hcount (v : ι ⊕ ι → ℝ) (u : U) :
      count u (project v u) = potentialContacts (contacts u) (owner u) S v := by
    simp only [count, project, potentialContacts, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_attach (contacts u) (fun i ↦ if S < v (.inl (owner u i)) then (1 : ℕ) else 0)
  have hmap (u : U) : (clockLaw ι).map (fun v ↦ project v u) = Measure.pi (fun i : block u ↦ μ i) := by
    rw [show (fun v ↦ project v u) = (Function.eval u) ∘ project from rfl,
      ← Measure.map_map (measurable_pi_apply _) hp, hprod]
    exact (measurePreserving_eval (fun u ↦ Measure.pi (fun i : block u ↦ μ i)) u).map_eq
  have hu (u : U) : (Measure.pi (fun i : block u ↦ μ i)) (fail u) ≤ 2 * ENNReal.ofReal (Real.exp (-S)) := by
    rw [← hmap u, Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.val) (hf u)]
    simpa only [fail, Set.preimage_ofPred_eq, hcount] using potentialContacts_half_tail (contacts u) (owner u) (hne u) hS
  have hall : {v | ∀ u, (contacts u).card ≤ 2 * potentialContacts (contacts u) (owner u) S v} =
      project ⁻¹' (Set.univ.pi fail) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, fail, hcount]
  rw [hall, ← Measure.map_apply hp (MeasurableSet.pi Set.countable_univ (fun u _ ↦ hf u)),
    hprod, Measure.pi_pi]
  exact (Finset.prod_le_prod (fun u _ ↦ hu u)).trans_eq (by simp)

end Lorentz.Transport
