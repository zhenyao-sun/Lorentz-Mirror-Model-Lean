import LorentzMirror.Affine.LocalSigns

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal BigOperators

namespace LorentzMirror.Affine

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Keep fresh flags and replace previously inspected blank locations
by their known answers. The original flags at those locations are fictitious
coins for the ideal search. -/
def overwriteBlanks (blank : Finset L) (flags : L → Bool) (l : L) : Bool :=
  if l ∈ blank then false else flags l

/-- Both marginals of the single-search coupling: ideal flags are iid and
the actual flags have deterministic answers at known blank sites and the
same Bernoulli field on fresh sites. -/
theorem map_overwriteBlanks (blank : Finset L) (p : I) :
    (Measure.pi (fun _ : L => Ber(true, false, p))).map (overwriteBlanks blank) =
      Measure.pi fun l : L => if l ∈ blank then Measure.dirac false else Ber(true, false, p) := by
  let f (l : L) (b : Bool) := if l ∈ blank then false else b
  have hf (l : L) : Measurable (f l) := measurable_of_countable _
  change (Measure.pi _).map (fun x l => f l (x l)) = _
  rw [Measure.pi_map_pi (fun l => (hf l).aemeasurable)]
  apply congrArg Measure.pi
  funext l
  by_cases h : l ∈ blank
  · simp [f, h, Measure.map_const, measure_univ]
  · simp [f, h, Measure.map_id]

/-- One discrepancy costs at most the sum of the mark probabilities at
previously inspected blank sites. Independence between discrepancy events
is not needed for the estimate. -/
theorem overwriteBlanks_failure_le (blank : Finset L) (p : I) :
    (Measure.pi (fun _ : L => Ber(true, false, p))) {flags | overwriteBlanks blank flags ≠ flags}
      ≤ (blank.card : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  classical
  let μ := Measure.pi (fun _ : L => Ber(true, false, p))
  let hit (l : L) : Set (L → Bool) := {flags | flags l = true}
  have hm (l : L) : μ (hit l) = ENNReal.ofReal (p : ℝ) := by
    change μ ((fun flags : L → Bool => flags l) ⁻¹' ({true} : Set Bool)) = _
    rw [← Measure.map_apply (measurable_pi_apply l) (measurableSet_singleton _)]
    unfold μ
    rw [Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (Set.mem_singleton true)
      (show false ∉ ({true} : Set Bool) from by decide)]
    rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  calc
    _ ≤ μ (⋃ l ∈ blank, hit l) := by
      apply measure_mono
      intro flags h
      by_contra! hn
      apply h
      funext l
      by_cases hb : l ∈ blank
      · have hh : flags l ≠ true := fun htrue => hn (mem_iUnion₂.2 ⟨l, hb, htrue⟩)
        have hf : flags l = false := Bool.eq_false_iff.mpr hh
        simp [overwriteBlanks, hb, hf]
      · simp [overwriteBlanks, hb]
    _ ≤ ∑ l ∈ blank, μ (hit l) := measure_biUnion_finset_le blank hit
    _ = _ := by simp [hm]

end LorentzMirror.Affine
