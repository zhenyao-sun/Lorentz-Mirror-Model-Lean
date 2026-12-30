import LorentzMirror.Escape.Retention.PlaneProbeActualClockTail

namespace LorentzMirror.Retention

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {d k N R : ℕ}

private theorem transverseWordWeight_sum_snoc (hd : 2 ≤ d) (depart : List (Port d)) (a : Port d) :
    (∑ next : Port d, transverseWordWeight a (depart ++ [next])) =
      transverseWordWeight a depart := by
  induction depart generalizing a with
  | nil => simpa [transverseWordWeight] using transverseDirection_sum hd a
  | cons b depart ih =>
      simp only [List.cons_append,transverseWordWeight,← Finset.mul_sum,ih]

private theorem directionTailWeight_sum_final (hd : 2 ≤ d) (p : ℝ) (a : Port d)
    (depart : Fin N → Port d) :
    (∑ next : Port d, ∑ pad : ProbeWords d R, directionTailWeight p a depart next pad) =
      transverseWordWeight a (List.ofFn depart) := by
  simp only [directionTailWeight,← Finset.mul_sum,freeWordWeight_sum,mul_one]
  exact transverseWordWeight_sum_snoc hd _ _

private def wordDirections (w : ProbeWords d N) (i : Fin N) : Port d :=
  w.ports[i.val]'(by simpa only [ProbeWords.ports_length] using i.isLt)

private theorem ofFn_wordDirections (w : ProbeWords d N) : List.ofFn (wordDirections w) = w.ports := by
  apply List.ext_getElem
  · simp
  · intro n hl hr
    simp [wordDirections]

noncomputable def probeWordDirectionsEquiv (d N : ℕ) : ProbeWords d N ≃ (Fin N → Port d) :=
  Equiv.ofBijective wordDirections
    ⟨fun w₁ w₂ h => ProbeWords.ports_injective (by rw [← ofFn_wordDirections w₁,h,ofFn_wordDirections]),
      fun depart => by
        let w := ProbeWords.ofPorts (List.ofFn depart)
        let v := cast (congrArg (ProbeWords d) (List.length_ofFn (f := depart))) w
        refine ⟨v,List.ofFn_injective ?_⟩
        rw [ofFn_wordDirections,ProbeWords.ports_cast,ProbeWords.ports_ofPorts]
        exact List.length_ofFn⟩

private theorem directionMissing_equiv (desired : Fin (k+1) ↪ Fin d) (w : ProbeWords d N) :
    (¬ ∀ i, ∃ j, (wordDirections w j).1 = desired i) ↔
      ∃ z ∈ Finset.univ.map desired, ∀ b ∈ w.ports, b.1 ≠ z := by
  rw [not_forall]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨desired i,Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩,?_⟩
    intro b hb he
    have hb' : b ∈ List.ofFn (wordDirections w) := ofFn_wordDirections w ▸ hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb'
    exact hi ⟨j,he⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    refine ⟨i,?_⟩
    rintro ⟨j,hj⟩
    exact h _ (List.getElem_mem (by simpa only [ProbeWords.ports_length] using j.isLt)) hj

/-- The padded schedule removes all length and suffix coordinates
with total factor at most one, even for a direction-dependent test. -/
theorem schedule_direction_test_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (a : Port d) (pass : (Fin N → Port d) → Prop) :
    (∑ s : PlaneProbeSchedule d N R, if pass s.2.1 then s.weight p a else 0) ≤
      ∑ depart : Fin N → Port d, if pass depart then transverseWordWeight a (List.ofFn depart) else 0 := by
  let t := freshTransverseProb d p
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := transverseProb_mem hd hp
  let factor (first : Fin (R+1)) (depart : Fin N → Port d)
      (len : Fin N → Fin (R+1)) (next : Port d) (pad : ProbeWords d R) :=
    if pass depart then directionTailWeight p a depart next pad *
      (geometricWeight t first.val * ∏ i, geometricWeight t (len i).val) else 0
  have he :
      (∑ s : PlaneProbeSchedule d N R, if pass s.2.1 then s.weight p a else 0) =
      ∑ first, ∑ depart, ∑ len, ∑ next, ∑ pad, factor first depart len next pad := by
    have he' (s : PlaneProbeSchedule d N R) : (if pass s.2.1 then s.weight p a else 0) =
        factor s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
      rw [weight_eq_product,mul_assoc]
    simp_rw [he']
    simp only [PlaneProbeSchedule,Fintype.sum_prod_type]
  rw [he,Finset.sum_comm]
  refine Finset.sum_le_sum fun depart _ => ?_
  by_cases h : pass depart
  · unfold factor
    simp only [h,ite_true]
    have hf (first : Fin (R+1)) (len : Fin N → Fin (R+1)) :
        (∑ next : Port d, ∑ pad : ProbeWords d R, directionTailWeight p a depart next pad *
          (geometricWeight t first.val * ∏ i, geometricWeight t (len i).val)) =
        transverseWordWeight a (List.ofFn depart) *
          (geometricWeight t first.val * ∏ i, geometricWeight t (len i).val) := by
      simp only [← Finset.sum_mul,directionTailWeight_sum_final hd]
    simp_rw [hf]
    have hnonneg := transverseWordWeight_nonneg hd a (List.ofFn depart)
    calc
      _ ≤ ∑ first : Fin (R+1), transverseWordWeight a (List.ofFn depart) *
          geometricWeight t first.val := by
        refine Finset.sum_le_sum fun first _ => ?_
        rw [← Finset.mul_sum,← Finset.mul_sum]
        have hg := geometricWeight_product_sum_le (J := Fin N) (R+1) ht
        have hf0 : 0 ≤ geometricWeight t first.val := mul_nonneg ht.1 (pow_nonneg (sub_nonneg.mpr ht.2) _)
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hg hf0).trans_eq (mul_one _)) hnonneg
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (geometricWeight_sum_le (R+1) ht) hnonneg).trans_eq (mul_one _)
  · simp [factor,h]

/-- The selection failure of the actual observed fresh word includes
both the missing completed clock and the simultaneous missing-axis
test read from its completed history. -/
theorem selectedProbeWord_failure_mass_le {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1) (desired : Fin (k+1) ↪ Fin d)
    (n R : ℕ) (a : Port d) :
    (∑ w : ProbeWords d R, if ¬ selectedProbeWord a w.ports (n+1) desired
      then freeWordWeight p w.ports a else 0) ≤
      (2 : ℝ)^(n+1) * Real.exp (-(freshTransverseProb d p*(R : ℝ))/2) +
        ((k+1 : ℕ) : ℝ)*(1-1/((d : ℝ)-1))^n := by
  let keep := fun h : ProbeTurnPrefix d (n+1) => ¬ h.hasAllAxes desired
  have hsplit (w : ProbeWords d R) :
      (if ¬ selectedProbeWord a w.ports (n+1) desired then freeWordWeight p w.ports a else 0) =
      (if decodeCompleteTurnPrefix a w.ports (n+1) = none then freeWordWeight p w.ports a else 0) +
      (if ∃ h, decodeCompleteTurnPrefix a w.ports (n+1) = some h ∧ keep h
        then freeWordWeight p w.ports a else 0) := by
    cases he : decodeCompleteTurnPrefix a w.ports (n+1) with
    | none => simp [selectedProbeWord,he]
    | some h => simp [selectedProbeWord,he,keep]
  simp_rw [hsplit,Finset.sum_add_distrib]
  apply add_le_add (decodeCompleteTurnPrefix_failure_mass_le hd hp (n+1) R a)
  have h := completed_free_sum_le_schedule_sum (R := R) hd hp a keep (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at h
  refine h.trans ?_
  let missing := fun depart : Fin (n+1) → Port d => ¬∀ i, ∃ j, (depart j).1 = desired i
  refine (Finset.sum_le_sum
    (g := fun s : PlaneProbeSchedule d (n+1) R =>
      @ite ℝ (missing s.2.1) (Classical.propDecidable _) (s.weight p a) 0)
    fun s _ => ?_).trans ((schedule_direction_test_le (R := R) hd hp a missing).trans ?_)
  · by_cases h : missing s.2.1
    · rw [ite_eq_left h]
      split <;> first | exact le_rfl | exact weight_nonneg hd hp a s
    · have hn : ¬(s.history.timeThroughFollowingTurn ≤ R ∧ keep s.history) := fun hh => h hh.2
      simp only [ite_eq_right h,ite_eq_right hn,le_refl]
  · rw [← Equiv.sum_comp (probeWordDirectionsEquiv d (n+1))]
    have he (w : ProbeWords d (n+1)) :
        (@ite ℝ (missing (probeWordDirectionsEquiv d (n+1) w)) (Classical.propDecidable _)
          (transverseWordWeight a (List.ofFn (probeWordDirectionsEquiv d (n+1) w))) 0) =
        (if ∃ z ∈ Finset.univ.map desired, ∀ b ∈ w.ports, b.1 ≠ z
          then transverseWordWeight a w.ports else 0) := by
      have he' : (probeWordDirectionsEquiv d (n+1) w) = wordDirections w := rfl
      have hiff : missing (probeWordDirectionsEquiv d (n+1) w) ↔
          ∃ z ∈ Finset.univ.map desired, ∀ b ∈ w.ports, b.1 ≠ z := by
        rw [he']
        exact directionMissing_equiv desired w
      by_cases hh : missing (probeWordDirectionsEquiv d (n+1) w)
      · rw [ite_eq_left hh,ite_eq_left (hiff.mp hh),he',ofFn_wordDirections]
      · rw [ite_eq_right hh,ite_eq_right (fun hn => hh (hiff.mpr hn))]
    simp_rw [he]
    simpa using planeProbe_direction_selection_failure_le hd (Finset.univ.map desired) a n

end LorentzMirror.Retention
