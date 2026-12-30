import LorentzMirror.Escape.Retention.MarkedLaw
import LorentzMirror.Escape.Retention.MatchingPartition

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

variable {ι : Type*} [Fintype ι]

/-- A finite profile of marked or straight site matchings. -/
abbrev MarkedProfile (ι : Type*) (d : ℕ) := ι → Bool × Matching d

def RespectsMarks (flags : ι → Bool) (w : MarkedProfile ι d) : Prop :=
  ∀ i, (w i).1 = flags i ∧ (flags i = false → (w i).2 = Matching.straight d)

noncomputable def markedProfileLaw (ι : Type*) [Fintype ι] (d : ℕ) (p : ℝ) :
    Measure (MarkedProfile ι d) := Measure.pi (fun _ : ι => markedSiteLaw d p)

instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (markedProfileLaw ι d p) := by
  unfold markedProfileLaw
  infer_instance

theorem markedEnvironmentLaw_map_profile (p : ℝ) (sites : Finset (Site d)) :
    (markedEnvironmentLaw d p).map (fun f => sites.restrict f) =
      markedProfileLaw sites d p :=
  Measure.infinitePi_map_restrict _

noncomputable def flagProfileWeight (d : ℕ) (p : ℝ) (flags : ι → Bool) : ℝ≥0∞ :=
  ∏ i, if flags i then ENNReal.ofReal (density p) * (Fintype.card (Matching d) : ℝ≥0∞)⁻¹
    else ENNReal.ofReal (1 - density p)

private theorem unmarked_atom (p : ℝ) (d : ℕ) :
    markedSiteLaw d p {(false, Matching.straight d)} = ENNReal.ofReal (1 - density p) := by
  have hf : Measurable (fun m : Matching d => (true, m)) := measurable_const.prodMk measurable_id
  rw [markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply hf (measurableSet_singleton _)]
  have hempty : (fun m : Matching d => (true, m)) ⁻¹' {(false, Matching.straight d)} = ∅ := by
    ext a
    simp
  simp [hempty]

/-- In the original marked product field every compatible finite profile with
the same flags has exactly the same probability. -/
theorem markedProfileLaw_atom (p : ℝ) {flags : ι → Bool} {w : MarkedProfile ι d}
    (hw : RespectsMarks flags w) :
    markedProfileLaw ι d p {w} = flagProfileWeight d p flags := by
  rw [markedProfileLaw, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hflag : flags i
  · have hwi : w i = (false, Matching.straight d) :=
      Prod.ext ((hw i).1.trans hflag) ((hw i).2 hflag)
    rw [hwi, unmarked_atom]
    simp [hflag]
  · have hwi : w i = (true, (w i).2) := Prod.ext ((hw i).1.trans hflag) rfl
    conv_lhs => rw [hwi]
    rw [markedSiteLaw_apply_mark_matching]
    simp [hflag]

private theorem markedProfileLaw_finset (p : ℝ) {flags : ι → Bool} (F : Finset (MarkedProfile ι d))
    (hF : ∀ w ∈ F, RespectsMarks flags w) :
    markedProfileLaw ι d p F = (F.card : ℝ≥0∞) * flagProfileWeight d p flags := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hat' : a ∉ (t : Set (MarkedProfile ι d)) := hat
    rw [Finset.coe_insert, Set.insert_eq, measure_union
      (Set.disjoint_singleton_left.mpr hat') t.finite_toSet.measurableSet,
      markedProfileLaw_atom p (hF a (Finset.mem_insert_self _ _)),
      ih (fun w hw => hF w (Finset.mem_insert_of_mem hw)), Finset.card_insert_of_notMem hat]
    simp [Nat.cast_add, add_mul, add_comm]

/-- Conditioning the actual marked field on a positive-probability finite
exposure with prescribed flags is uniform over its compatible profiles.
Further finite statistics can therefore be counted in this exposure. -/
theorem markedProfileLaw_cond_of_exposure (p : ℝ) {flags : ι → Bool}
    (F D : Finset (MarkedProfile ι d)) (hD : D ⊆ F)
    (hF : ∀ w ∈ F, RespectsMarks flags w) (hpos : markedProfileLaw ι d p F ≠ 0) :
    (markedProfileLaw ι d p)[(D : Set (MarkedProfile ι d)) | (F : Set (MarkedProfile ι d))] =
      (D.card : ℝ≥0∞) / (F.card : ℝ≥0∞) := by
  have hDF : (D : Set (MarkedProfile ι d)) ⊆ (F : Set (MarkedProfile ι d)) := hD
  have hfi : markedProfileLaw ι d p F ≠ ∞ := measure_ne_top _ _
  rw [cond_apply F.finite_toSet.measurableSet, Set.inter_eq_right.mpr hDF,
    markedProfileLaw_finset p F hF, markedProfileLaw_finset p D (fun w hw => hF w (hD hw))]
  rw [markedProfileLaw_finset p F hF] at hpos hfi
  have hw0 : flagProfileWeight d p flags ≠ 0 := right_ne_zero_of_mul hpos
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := left_ne_zero_of_mul hpos
  have hwtop : flagProfileWeight d p flags ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top hcard0] at hfi
    exact hfi rfl
  rw [ENNReal.mul_inv (Or.inl hcard0) (Or.inr hw0), div_eq_mul_inv]
  calc
    (↑F.card)⁻¹ * (flagProfileWeight d p flags)⁻¹ * (↑D.card * flagProfileWeight d p flags)
        = (↑D.card * (↑F.card)⁻¹) * ((flagProfileWeight d p flags)⁻¹ * flagProfileWeight d p flags) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hw0 hwtop, mul_one]

end LorentzMirror.Retention
