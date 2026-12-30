import LorentzMirror.Escape.Coefficient.RecoverWord
import LorentzMirror.Escape.Coefficient.ScheduleUniqueness
import LorentzMirror.Escape.Coefficient.PhysicalWordWeight

open MeasureTheory Filter Set
open scoped ENNReal

namespace LorentzMirror.Escape.Coefficient

namespace PhysicalWord

variable {d n : ℕ} {hd : 0 < d} (b : PhysicalWord hd n)

private theorem signedAbs_recombine (x : ℤ) :
    (if 0 < x then (x.natAbs : ℤ) else -(x.natAbs : ℤ)) = x := by
  split
  · exact Int.natAbs_of_nonneg (by omega)
  · have h := Int.natAbs_of_nonneg (a := -x) (by omega)
    rw [Int.natAbs_neg] at h
    omega

private theorem first_signedRun (j : Fin (n+2)) : signedLength b.schedule (2*j.val) = b.first j := by
  have he : 2*j.val % 2 = 0 := by omega
  have h' : 2*j.val / 2 = j.val := by omega
  simp only [signedLength,schedule,alternatingSchedule,he,ite_true,h',signedEntry_at]
  simpa only [decide_eq_true_eq] using signedAbs_recombine (b.first j)

private theorem second_signedRun (j : Fin (n+2)) : signedLength b.schedule (2*j.val+1) = b.second j := by
  have he : (2*j.val+1) % 2 ≠ 0 := by omega
  have h' : (2*j.val+1) / 2 = j.val := by omega
  simp only [signedLength,schedule,alternatingSchedule,he,ite_false,h',signedEntry_at]
  simpa only [decide_eq_true_eq] using signedAbs_recombine (b.second j)

theorem data_injective : Function.Injective
    (fun b : PhysicalWord hd n => (b.transverse,b.first,b.second,b.offset)) := by
  rintro ⟨i,hi,u,v,hu,hv,hcu,hcv,hpos,hu',hv',o,ho⟩
    ⟨i',hi',u',v',hu₁,hv₁,hcu₁,hcv₁,hpos',hu₂,hv₂,o',ho'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  rfl

instance : Countable (PhysicalWord hd n) :=
  data_injective.countable

theorem eq_of_schedule_agrees {b c : PhysicalWord hd n}
    (ha : b.schedule.Agrees c.schedule) (ho : b.offset = c.offset) : b = c := by
  have hsgn (j : ℕ) (hj : j < b.schedule.count) :
      signedLength b.schedule j = signedLength c.schedule j := by
    unfold signedLength
    rw [ha.port j hj,ha.length j hj]
  apply data_injective
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ho))
  · have h := congrArg Prod.fst (ha.port 1 (by change 1 < 2*(n+2); omega))
    exact h
  · change b.first = c.first
    funext j
    rw [← b.first_signedRun,← c.first_signedRun]
    exact hsgn _ (by change 2*j.val < 2*(n+2); have := j.isLt; omega)
  · change b.second = c.second
    funext j
    rw [← b.second_signedRun,← c.second_signedRun]
    exact hsgn _ (by change 2*j.val+1 < 2*(n+2); have := j.isLt; omega)

theorem traceWord_eq (t : ℕ) (ht : t ≤ b.schedule.period) :
    wordTrace b.ports t = b.schedule.rooted b.offset t := by
  have hpos := Nat.zero_lt_of_lt b.offset_lt_period
  induction t with
  | zero =>
    apply Prod.ext
    · simp [wordTrace,b.schedule.rooted_zero b.offset_lt_period]
    · change wordVelocity b.ports 0 = _
      rw [wordVelocity_eq _ ht]
      rfl
  | succ t ih =>
    apply Prod.ext
    · rw [wordTrace_step,ih (by omega),b.schedule.rooted_step hpos b.closes]
    · change wordVelocity b.ports (t+1) = _
      rw [wordVelocity_eq _ ht]
      rfl

theorem exactReturn_mem {ω : Environment d}
    (h : ω ∈ traceEvent (b.schedule.rooted b.offset) b.schedule.period) :
    ω ∈ ExactReturnEvent hd b.schedule.period := by
  have h0 := b.firstReturnWord.1
  rw [b.traceWord_eq 0 (Nat.zero_le _)] at h0
  refine ⟨?_,fun j hj hj' hEq => ?_⟩
  · rw [← h0,h _ le_rfl,← b.traceWord_eq _ le_rfl]
    exact b.firstReturnWord.2.1.trans h0.symm
  · have hw := b.firstReturnWord.2.2 j hj hj'
    rw [b.traceWord_eq j hj'.le,← h j hj'.le,h0] at hw
    exact hw hEq

theorem traceEvent_disjoint {b c : PhysicalWord hd n} (hbc : b ≠ c) :
    Disjoint (traceEvent (b.schedule.rooted b.offset) b.schedule.period)
      (traceEvent (c.schedule.rooted c.offset) c.schedule.period) := by
  rw [Set.disjoint_left]
  intro ω hb hc
  have hp := exactReturnEvent_time_unique (Nat.zero_lt_of_lt b.offset_lt_period)
    (Nat.zero_lt_of_lt c.offset_lt_period) (b.exactReturn_mem hb) (c.exactReturn_mem hc)
  have hr₀ := b.firstReturnWord.1
  rw [b.traceWord_eq 0 (Nat.zero_le _)] at hr₀
  have hs₀ := c.firstReturnWord.1
  rw [c.traceWord_eq 0 (Nat.zero_le _)] at hs₀
  have htrack (t : ℕ) (ht : t < b.schedule.period) :
      b.schedule.rooted b.offset t = c.schedule.rooted c.offset t := by
    have h₂ := hc t (hp ▸ ht.le)
    rw [hs₀] at h₂
    have h₁ := hb t ht.le
    rw [hr₀] at h₁
    exact h₁.symm.trans h₂
  obtain ⟨ho,ha⟩ := b.schedule.rooted_schedule_injective b.alternates c.alternates
    (show 0 < 2*(n+2) by omega) (show 0 < 2*(n+2) by omega) b.offset_lt c.offset_lt hp htrack
  exact hbc (eq_of_schedule_agrees ha ho)

end PhysicalWord

theorem regularReturnEvent_eq_physicalWords {d n : ℕ} (hd : 0 < d) (R : ℕ) :
    regularReturnEvent hd R n = ⋃ b : PhysicalWord hd n, ⋃ _ : b.schedule.period ≤ R,
      traceEvent (b.schedule.rooted b.offset) b.schedule.period := by
  ext ω
  constructor
  · rintro ⟨T,hT,hcut,⟨hclose,_⟩,hshape⟩
    obtain ⟨b,hb,htrack⟩ := recover_regularPhysicalWord ω hclose hT hshape
    refine Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨hb.symm ▸ hcut,?_⟩⟩
    intro t ht
    rw [htrack 0 (Nat.zero_le _),stateAt_zero]
    exact (htrack t (hb ▸ ht)).symm
  · intro h
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp h
    obtain ⟨hcut,htrace⟩ := Set.mem_iUnion.mp hb
    refine ⟨b.schedule.period,Nat.zero_lt_of_lt b.offset_lt_period,hcut,b.exactReturn_mem htrace,?_⟩
    have h0 := b.firstReturnWord.1
    rw [b.traceWord_eq 0 (Nat.zero_le _)] at h0
    exact (regularShape_congr (fun j hj => by
      have hr := htrace j hj.le
      rw [h0] at hr
      exact hr)).mpr b.rooted_regular


noncomputable def PhysicalWord.eventWithin {d n : ℕ} {hd : 0 < d}
    (b : PhysicalWord hd n) (R : ℕ) : Set (Environment d) :=
  if b.schedule.period ≤ R then traceEvent (b.schedule.rooted b.offset) b.schedule.period else ∅

theorem PhysicalWord.measurableSet_eventWithin {d n : ℕ} {hd : 0 < d}
    (b : PhysicalWord hd n) (R : ℕ) : MeasurableSet (b.eventWithin R) := by
  classical
  unfold eventWithin
  split
  · exact traceEvent_measurable
  · exact MeasurableSet.empty

theorem PhysicalWord.disjoint_eventWithin {d n : ℕ} {hd : 0 < d}
    {b c : PhysicalWord hd n} (h : b ≠ c) (R : ℕ) :
    Disjoint (b.eventWithin R) (c.eventWithin R) := by
  unfold eventWithin
  split <;> split
  · exact PhysicalWord.traceEvent_disjoint h
  · simp
  · simp
  · simp

theorem regularReturnEvent_eq_wordEvents {d n : ℕ} (hd : 0 < d) (R : ℕ) :
    regularReturnEvent hd R n = ⋃ b : PhysicalWord hd n, b.eventWithin R := by
  rw [regularReturnEvent_eq_physicalWords]
  apply iUnion_congr
  intro b
  unfold PhysicalWord.eventWithin
  split <;> simp_all

/-- Exact regular-class mass as a sum over physical words, with every word
weighted by its true crossing correction. -/
theorem regularProbability_eq_wordSum {d n : ℕ} (hd : 0 < d) (hd' : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hh : straightWeight d p ≠ 0) :
    regularProbability hd p n =
      ∑' b : PhysicalWord hd n, if b.schedule.period ≤ cutoff p then
        (wordMass (turnParameter d p) b.first * wordMass (turnParameter d p) b.second /
          ((d : ℝ)-1)^(2*(n+2))) *
        (crossingWeight d p / straightWeight d p ^ 2) ^ b.schedule.crossingSites.card
      else 0 := by
  classical
  unfold regularProbability
  rw [regularReturnEvent_eq_wordEvents,measure_iUnion
    (fun b c h => PhysicalWord.disjoint_eventWithin h _) (fun b => b.measurableSet_eventWithin _),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  apply tsum_congr
  intro b
  by_cases h : b.schedule.period ≤ cutoff p
  · simpa only [PhysicalWord.eventWithin,ite_eq_left h] using b.mass_eq hp hd' hh
  · simp [PhysicalWord.eventWithin,h]

end LorentzMirror.Escape.Coefficient
