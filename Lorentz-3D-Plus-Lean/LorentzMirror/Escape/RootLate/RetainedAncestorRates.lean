import LorentzMirror.Escape.RootLate.OriginalRetainedReports
import LorentzMirror.Escape.Retention.WitnessRetentionTail

namespace LorentzMirror.Retention

open MeasureTheory
open scoped Classical ENNReal BigOperators

/-- Keep the bottom-level decay in the highest-bad-ancestor sum.
The bound therefore vanishes as the observed level grows. -/
theorem measure_not_retained_le_two_mul_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (good : Ω → ℕ → Prop) {bottom top : ℕ} {r : ℝ≥0∞} (hr : r ≤ 1/2)
    (hbound : ∀ j ∈ Finset.Icc bottom top,
      μ {ω | ¬good ω j ∧ ∀ k ∈ Finset.Icc bottom top, j < k → good ω k} ≤ r^(2^j)) :
    μ {ω | ¬∀ j ∈ Finset.Icc bottom top, good ω j} ≤ 2*r^(bottom+1) := by
  have hi : (1-r)⁻¹ ≤ 2 := by
    have he : (1/2:ℝ≥0∞) ≤ 1-r := by
      have h := tsub_le_tsub_left hr (1:ℝ≥0∞)
      norm_num at h
      simpa [one_div] using h
    have he' := ENNReal.inv_le_inv.mpr he
    norm_num at he'
    exact he'
  refine (measure_not_retained_le μ good (fun j => r^(2^j)) hbound).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Icc bottom top, r^(j+1) := by
      exact Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one zero_le
        (hr.trans (by norm_num)) Nat.lt_two_pow_self
    _ = ∑ j ∈ Finset.range (top+1-bottom), r^(bottom+1)*r^j := by
      rw [show Finset.Icc bottom top = Finset.Ico bottom (top+1) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_add]
      congr 1
      omega
    _ ≤ ∑' j : ℕ, r^(bottom+1)*r^j := ENNReal.sum_le_tsum _
    _ = r^(bottom+1)*(1-r)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ _ := by rw [mul_comm (2:ℝ≥0∞)]; exact mul_le_mul' le_rfl hi

end LorentzMirror.Retention

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open LorentzMirror.Escape.Coefficient
open MeasureTheory
open scoped Classical ENNReal BigOperators

/-- The retained central observation test agrees with retaining every
ancestor from its level j through the enclosing root. -/
theorem retainedCentreAtLevel_iff_ancestors {d width : ℕ} [NeZero width]
    (outer : Finset (Site d)) (origin : Site d) (b j above M loss : ℕ)
    (hb : 3 ≤ b) (ha : 0 < above) (hd : 0 < d) (h : ℝ) (η : MarkedEnvironment d) :
    let V : CutVolume d := ⟨outer, fun _ => false⟩
    let base := rootCellGood (width := width) V origin η M loss h
    let center : Site d := fun _ => (b : ℤ)^above/2
    retainedCentreAtLevel (width := width) outer origin b j above M loss h η ↔
      ∀ t ∈ Finset.Icc j (j+above), physicalTileGood b base t ((tileParent b)^[t-j] center) := by
  intro V base center
  have hb' : 0 < b := by omega
  have htop : (tileParent b)^[above] center = 0 :=
    (centreTile_neighbor_ancestor hb ha (Port.first hd)).1
  constructor
  · rintro ⟨hroot,hcenter⟩ t ht
    obtain ⟨htj,htH⟩ := Finset.mem_Icc.mp ht
    have hz : center ∈ physicalTileFrontier b (j+above) base {0} ((j+above-t)+(t-j)) := by
      rw [show j+above-t+(t-j) = above by omega]
      exact hcenter
    have hx := frontier_ancestor hb' base {0} (j+above-t) (t-j) hz
    have he := physicalTileFrontier_good hb' base {0}
      (fun z hz => Finset.mem_singleton.mp hz ▸ hroot) (j+above-t) (Nat.sub_le _ _) _ hx
    rwa [Nat.sub_sub_self htH] at he
  · intro hall
    have hroot := hall (j+above) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    rw [show j+above-j = above by omega, htop] at hroot
    refine ⟨hroot,?_⟩
    have hx : ∀ k ≤ above, (tileParent b)^[above-k] center ∈
        physicalTileFrontier b (j+above) base {0} k := by
      intro k
      induction k with
      | zero => simpa [physicalTileFrontier] using htop
      | succ k ih =>
        intro hk
        rw [physicalTileFrontier, mem_retainedTileChildren hb']
        have he : tileParent b ((tileParent b)^[above-(k+1)] center) =
            (tileParent b)^[above-k] center := by
          calc
            _ = (tileParent b)^[above-(k+1)+1] center :=
              (Function.iterate_succ_apply' _ _ _).symm
            _ = _ := congrArg (fun t => (tileParent b)^[t] center) (by omega)
        refine ⟨he.symm ▸ ih (by omega),fun _ => ?_⟩
        have hgood := hall (j+above-(k+1)) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
        rwa [show j+above-(k+1)-j = above-(k+1) by omega] at hgood
    simpa using hx above le_rfl

/-- Translate the highest-bad physical witness hypothesis into the
precise original-report nonretention term required by the release. -/
theorem retainedCentre_nonretention_le {d width : ℕ} [NeZero width]
    (outer : Finset (Site d)) (origin : Site d) (b j above M loss : ℕ)
    (hb : 3 ≤ b) (ha : 0 < above) (hd : 0 < d) (h p : ℝ) (r : ℝ≥0∞) (hr : r ≤ 1/2) :
    let V : CutVolume d := ⟨outer, fun _ => false⟩
    let good (η : MarkedEnvironment d) (t : ℕ) :=
      physicalTileGood b (rootCellGood (width := width) V origin η M loss h) t
        ((tileParent b)^[t-j] (fun _ : Fin d => (b : ℤ)^above/2))
    (∀ t ∈ Finset.Icc j (j+above), Coefficient.markedEnvironmentLaw d p
      {η | ¬ good η t ∧ ∀ k ∈ Finset.Icc j (j+above), t < k → good η k} ≤ r^(2^t)) →
    Coefficient.markedEnvironmentLaw d p
      {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above M loss h η} ≤ 2*r^(j+1) := by
  intro V good hw
  have he : {η | ¬ retainedCentreAtLevel (width := width) outer origin b j above M loss h η} =
      {η | ¬∀ t ∈ Finset.Icc j (j+above), good η t} := by
    ext η
    exact not_congr (retainedCentreAtLevel_iff_ancestors outer origin b j above M loss hb ha hd h η)
  rw [he]
  exact measure_not_retained_le_two_mul_tail _ good hr hw

end LorentzMirror.Escape.RootLate
