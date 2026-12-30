import LorentzMirror.Escape.Retention.PlaneProbeTurnBudget

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ}
variable (L : ExteriorLinks ι d)

/-- A straight run beginning at a prescribed index uses the actual
arrival velocity after every interior step or exterior link. -/
def wordStraightRun : ℕ → ℕ → List (Port d) → ι × Port d → Prop
  | _, 0, _, _ => True
  | _, _+1, [], _ => False
  | 0, len+1, b::w, x =>
      b = x.2 ∧ (L.move (x.1,b)).elim False (fun y => wordStraightRun 0 len w (y.1,y.2.opposite))
  | start+1, len+1, b::w, x =>
      (L.move (x.1,b)).elim False (fun y => wordStraightRun start (len+1) w (y.1,y.2.opposite))

theorem wordStraightRun_mass_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (start len R : ℕ) (x : ι × Port d) :
    (∑ w : ProbeWords d R, if L.wordStraightRun start len w.ports x
      then L.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (1-freshTransverseProb d p)^len := by
  let q := 1-freshTransverseProb d p
  have hq : 0 ≤ q := sub_nonneg.mpr (PlaneProbeSchedule.transverseProb_mem hd hp).2
  have factor (test : Prop) [Decidable test] (mass reward : ℝ) :
      (if test then mass * reward else 0) = mass * (if test then reward else 0) := by
    split <;> simp_all
  induction R generalizing start len x with
  | zero =>
      cases len with
      | zero =>
          simpa [wordStraightRun] using L.wordPayoff_sum_le_one hp 0 x
      | succ len =>
          simp only [ProbeWords.ports,wordStraightRun,ite_false,Finset.sum_const_zero]
          exact pow_nonneg hq _
  | succ R ih =>
      cases len with
      | zero =>
          simpa [wordStraightRun] using L.wordPayoff_sum_le_one hp (R+1) x
      | succ len =>
          change (∑ s : Port d × ProbeWords d R,
            if L.wordStraightRun start (len+1) (s.1 :: s.2.ports) x
            then L.wordPayoff p (fun _ => 1) (s.1 :: s.2.ports) x else 0) ≤ _
          rw [Fintype.sum_prod_type]
          cases start with
          | zero =>
              have other (b : Port d) (hb : b ≠ x.2) :
                  (∑ w : ProbeWords d R, if L.wordStraightRun 0 (len+1) (b::w.ports) x then
                    L.wordPayoff p (fun _ => 1) (b::w.ports) x else 0) = 0 := by
                simp [wordStraightRun,hb]
              rw [Finset.sum_eq_single x.2 (fun b _ hb => other b hb)]
              · cases hm : L.move (x.1,x.2) with
                | none =>
                    simp [wordStraightRun,wordPayoff,hm]
                    exact pow_nonneg hq (len+1)
                | some y =>
                    simp only [wordStraightRun,wordPayoff,eq_self,true_and,hm,Option.elim_some,
                      factor,← Finset.mul_sum,freshScatter_forward_eq_flight,ite_true]
                    change q * _ ≤ q^(len+1)
                    rw [pow_succ']
                    exact mul_le_mul_of_nonneg_left (ih 0 len (y.1,y.2.opposite)) hq
              · intro hn
                exact (hn (Finset.mem_univ _)).elim
          | succ start =>
              have hrow (b : Port d) :
                  (∑ w : ProbeWords d R, if L.wordStraightRun (start+1) (len+1) (b::w.ports) x then
                    L.wordPayoff p (fun _ => 1) (b::w.ports) x else 0) ≤
                    freshScatter p x.2.opposite b * q^(len+1) := by
                cases hm : L.move (x.1,b) with
                | none =>
                    simp only [wordStraightRun,wordPayoff,hm,Option.elim_none,ite_false,Finset.sum_const_zero]
                    exact mul_nonneg (freshScatter_nonneg hp _ _) (pow_nonneg hq _)
                | some y =>
                    simp only [wordStraightRun,wordPayoff,hm,Option.elim_some,factor,← Finset.mul_sum]
                    exact mul_le_mul_of_nonneg_left (ih start (len+1) (y.1,y.2.opposite))
                      (freshScatter_nonneg hp _ _)
              refine (Finset.sum_le_sum fun b _ => hrow b).trans_eq ?_
              rw [← Finset.sum_mul,freshScatter_row_sum,one_mul]

/-- Charge all potential starts of a prohibited straight run at
the clock when that run would first be observed. -/
theorem wordPayoff_long_straight_prefix_sum_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (len R : ℕ) (x : ι × Port d) :
    (∑ start ∈ Finset.range R, ∑ w : ProbeWords d (start+len),
      if L.wordStraightRun start len w.ports x then L.wordPayoff p (fun _ => 1) w.ports x else 0) ≤
      (R : ℝ)*(1-freshTransverseProb d p)^len := by
  refine (Finset.sum_le_sum fun start _ =>
    L.wordStraightRun_mass_le hd hp start len (start+len) x).trans_eq ?_
  simp [nsmul_eq_mul]

end LorentzMirror.Retention.ExteriorLinks
