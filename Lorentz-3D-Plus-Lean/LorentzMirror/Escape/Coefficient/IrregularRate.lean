import LorentzMirror.Escape.Coefficient.RunCounts

open Filter MeasureTheory
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

theorem irregularReturnEvent_measure_le (hd : 0 < d) (p : ℝ) :
    environmentLaw d p (irregularReturnEvent hd (cutoff p)) ≤
      markedEnvironmentLaw d p (badShortExploration (root hd) p) := by
  have hm : Measurable (matchingField (d := d)) :=
    measurable_pi_iff.mpr (fun x => measurable_snd.comp (measurable_pi_apply x))
  have hE : MeasurableSet (irregularReturnEvent hd (cutoff p)) :=
    (measurableSet_shortReturnEvent hd _).diff
      (MeasurableSet.iUnion (measurableSet_regularReturnEvent hd _))
  rw [← markedEnvironmentLaw_matching, Measure.map_apply hm hE]
  apply measure_mono_ae
  filter_upwards [validMarks_ae d p] with η hη
  intro hirr
  obtain ⟨hret,hirreg⟩ := hirr
  obtain ⟨j,hj,hr⟩ := hret
  have hx : ∃ T, (0 < T ∧ walk (root hd) η T = root hd) ∧ T ≤ cutoff p :=
    ⟨j,hr,hj⟩
  obtain ⟨⟨hpos,hclose⟩,hcut⟩ := Nat.find_spec hx
  have hfirst (j : ℕ) (hj₀ : 0 < j) (hj : j < Nat.find hx) :
      walk (root hd) η j ≠ root hd := by
    intro hr
    exact Nat.find_min hx hj ⟨⟨hj₀,hr⟩,hj.le.trans hcut⟩
  by_contra hgood
  obtain ⟨n,hn⟩ := goodShortReturn_regularShape hη hpos hcut hclose hfirst hd hgood
  apply hirreg
  exact Set.mem_iUnion.mpr ⟨n, Nat.find hx,hpos,hcut,⟨hclose,hfirst⟩,hn⟩

/-- For the exact frozen matching law, the short returns outside the regular
classes contribute little-o of p. -/
theorem irregularProbability_rate (hd : 0 < d) :
    Tendsto (fun p : ℝ => irregularProbability hd p / p) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (badShortExploration_rate (root hd))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with p hp
    exact div_nonneg ENNReal.toReal_nonneg (show 0 < p from hp).le
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with p hp
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top _ _) (irregularReturnEvent_measure_le hd p))
      (show 0 < p from hp).le

end LorentzMirror.Escape.Coefficient
