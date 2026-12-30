import LorentzMirror.Escape.Retention.ClippedProbeTrailScale
import LorentzMirror.Escape.Retention.MarkedLaw
import LorentzMirror.Escape.Retention.PhysicalLineMarkCap

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators

/-- The two parts of the first local test fail with original mass
exponentially small in pB. The row and initial-bond counts are uniform
over any actual triple cell, including clipping. -/
theorem measure_firstLocalTest_failure_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (rows : Finset (Finset (Site d))) (starts : Finset (State d)),
      (∀ row ∈ rows, row.card ≤ box p) → rows.card ≤ 2*d*(3*box p)^d →
      starts.card ≤ 2*d*(3*box p)^d →
      markedEnvironmentLaw d p {η |
        (∃ row ∈ rows, 2*p*(box p:ℝ) < ((row.filter fun x => (η x).1).card:ℝ)) ∨
        (∃ m ≤ box p+1, ∃ trail : LinkedBondTrail d m,
          trail.state 0 ∈ starts ∧ trailEncounterConstant d*p*(box p:ℝ) <
            ((trail.markedTimes η m).card:ℝ) ∧
          ∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
            (trail.state t.succ).2 = (trail.state t.castSucc).2)} ≤
      ENNReal.ofReal (Real.exp (-p*(box p:ℝ)/24)) := by
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (24*(((10*d:ℕ):ℝ)+1))),
    measure_excessTrailEncounters_eventually d hd]
    with p hp hp1 hH ht rows starts hrows hrowCount hstartCount
  change 0 < p at hp
  let B := box p
  let m := p*(B:ℝ)
  let H := logDensity p
  have hH2 : 2 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) (10*d)]
  obtain ⟨_,_,hm,hm'⟩ := room hp hp1.2.le hH2
  have hm0 : 0 ≤ m := by positivity
  have hH4 : H*H ≤ H^4 := by
    have he : 1 ≤ H^2 := by nlinarith [sq_nonneg (H-2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg H)]
  have hHge : H ≤ m := by nlinarith only [hm,hH2,hH4,sq_nonneg (H-1)]
  have hR : (rows.card:ℝ) ≤ Real.exp (m/12) := by
    have hc := tripleCellCapacity_le_exp_log d B rows.card hp hH2 rfl
      (hm'.trans (by nlinarith [sq_nonneg (H^2)])) hrowCount
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    have hh : 12*((10*d:ℕ):ℝ) ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) (10*d)]
    have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ H by positivity)
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<12)).mpr (by nlinarith only [he,hm,hH4])
  let rowEvent (r : rows) : Set (Site d → Bool × Matching d) := {η | 2*p*(B:ℝ) < ((r.val.filter fun x => (η x).1).card:ℝ)}
  have hr : markedEnvironmentLaw d p (⋃ r : rows, rowEvent r) ≤ ENNReal.ofReal (Real.exp (-m/12)) := by
    calc
      _ ≤ ∑ r : rows, markedEnvironmentLaw d p (rowEvent r) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : rows, ENNReal.ofReal (Real.exp (-m/6)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hlaw : markedEnvironmentLaw d p = Escape.Coefficient.markedEnvironmentLaw d p := rfl
        rw [hlaw]
        rw [show -m = -p*(B:ℝ) by dsimp [m]; ring]
        exact measure_physicalLineMarkCap_failure_le ⟨hp.le,hp1.2.le⟩ r.val B (hrows r.val r.property)
      _ = (rows.card:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-m/6)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast rows.card,← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (m/12)*Real.exp (-m/6) := mul_le_mul_of_nonneg_right hR (by positivity)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let trailEvent : Set (Site d → Bool × Matching d) := {η | ∃ n ≤ B+1, ∃ trail : LinkedBondTrail d n,
    trail.state 0 ∈ starts ∧ trailEncounterConstant d*p*(B:ℝ) <
      ((trail.markedTimes η n).card:ℝ) ∧
    ∀ t : Fin n, (η (trail.state t.succ).1).1 = false →
      (trail.state t.succ).2 = (trail.state t.castSucc).2}
  refine (measure_mono (t := (⋃ r : rows, rowEvent r) ∪ trailEvent) ?_).trans ?_
  · rintro η (⟨r,hr,he⟩ | he)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨r,hr⟩,he⟩)
    · exact Or.inr he
  refine (measure_union_le _ _).trans ((add_le_add hr (ht starts hstartCount)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsmall : Real.exp (-m) ≤ Real.exp (-m/12) := Real.exp_le_exp.mpr (by linarith only [hm0])
  have hlarge : 2 ≤ Real.exp (m/24) := by
    have hh : 24 ≤ m := by
      change 24*(((10*d:ℕ):ℝ)+1) ≤ H at hH
      linarith only [hH,hHge,Nat.cast_nonneg (α := ℝ) (10*d)]
    linarith [Real.add_one_le_exp (m/24)]
  calc
    _ ≤ 2*Real.exp (-m/12) := by
      have h : Real.exp (-p*(box p:ℝ)) ≤ Real.exp (-m/12) := by simpa [m,B,neg_mul] using hsmall
      linarith only [h]
    _ ≤ Real.exp (m/24)*Real.exp (-m/12) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [m,B]; ring

end LorentzMirror.Retention.ClippedProbeScale
