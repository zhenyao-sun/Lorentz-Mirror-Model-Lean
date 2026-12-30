import LorentzMirror.Escape.Retention.ClippedComparisonReplay
import LorentzMirror.Escape.Retention.ProbePrefixBudget

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

private theorem probeCharge_le_remaining_potential {A : Type*} [Fintype A]
    (K : List A → A → ℝ) (δ P : List A → ℝ) (cap : ℝ)
    (hK : ∀ h a, 0 ≤ K h a) (hmass : ∀ h, ∑ a, K h a ≤ 1)
    (hcap : ∀ h, P h ≤ cap)
    (hstep : ∀ h, δ h ≤ ∑ a, K h a*(P (a::h)-P h))
    (n : ℕ) (h : List A) : probeCharge K δ n h ≤ cap-P h := by
  induction n generalizing h with
  | zero => simpa [probeCharge] using sub_nonneg.mpr (hcap h)
  | succ n ih =>
      rw [probeCharge]
      calc
        _ ≤ (∑ a, K h a*(P (a::h)-P h)) + ∑ a, K h a*(cap-P (a::h)) :=
          add_le_add (hstep h) (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (hK _ _))
        _ = (∑ a, K h a)*(cap-P h) := by
          rw [← Finset.sum_add_distrib,Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hmass h) (sub_nonneg.mpr (hcap h))

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Sum the actual physical safe-repeat charge under the stopped
fresh kernel. The stop test supplies the already-parsed row guard and
the covered old queries before each safe live decision. -/
theorem comparisonSafeRepeatCharge_le
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i) (F : ℕ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : FlightVelocity width)
    (known : Finset (Site d)) (record : known → Matching d)
    (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width))
    (hold : ∀ u ∈ prior, ClippedProbeRow.canonicalOfPort u ∈ rows)
    (stop : List (Port d) → Prop) (n : ℕ) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start := some (x.1,x.2.opposite)
    let S := probeSafeKernel (physicalProbeFreshKernel report.exteriorLinks physical p start) stop
    let δ h := if stop h then 0 else
      physicalProbeRepeatCost report.exteriorLinks physical p start known record h
    (∀ h a, ¬stop h → (physicalProbeReplay report.exteriorLinks physical start h).2 = some a →
      ∃ f ≤ F, report.GuardedVisitTape C rows x h.reverse f) →
    (∀ h a, ¬stop h → (physicalProbeReplay report.exteriorLinks physical start h).2 = some a →
      physical a.1 ∈ known → ∃ u ∈ prior, physical u.1 = physical a.1) →
    probeCharge S δ n [] ≤ p*((2*F*(rows.card+2*F)+1 : ℕ) : ℝ) := by
  intro physical start S δ hguard hknown
  let cap := 2*F*(rows.card+2*F)+1
  let count (h : List (Port d)) := repeatVisitCount prior (report.wordVisits h.reverse x)
  let P (h : List (Port d)) := p*((min (count h) cap : ℕ) : ℝ)
  have hK (h : List (Port d)) (a : Port d) : 0 ≤ S h a := by
    by_cases hs : stop h
    · simp [S,probeSafeKernel,hs]
    · simpa [S,probeSafeKernel,hs] using
        physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
  have freshMass (h : List (Port d)) : ∑ b : Port d, physicalProbeFreshKernel
      report.exteriorLinks physical p start h b =
      ((physicalProbeReplay report.exteriorLinks physical start h).2).elim 0 (fun _ => 1) := by
    unfold physicalProbeFreshKernel
    cases hs : (physicalProbeReplay report.exteriorLinks physical start h).2 with
    | none => simp
    | some a => simpa using freshScatter_row_sum p a.2
  have hm (h : List (Port d)) : ∑ a, S h a ≤ 1 := by
    by_cases hs : stop h
    · simp [S,probeSafeKernel,hs]
    · simp only [S,probeSafeKernel,hs,ite_false,freshMass]
      cases (physicalProbeReplay report.exteriorLinks physical start h).2 <;> norm_num
  have hcap (h : List (Port d)) : P h ≤ p*(cap : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right (count h) cap) hp.1
  have hstep (h : List (Port d)) : δ h ≤ ∑ a, S h a*(P (a::h)-P h) := by
    by_cases hs : stop h
    · simp [δ,S,probeSafeKernel,hs]
    · cases ha : (physicalProbeReplay report.exteriorLinks physical start h).2 with
      | none =>
          simp [δ,S,probeSafeKernel,hs,physicalProbeRepeatCost,physicalProbeFreshKernel,ha]
      | some a =>
          obtain ⟨f,hf,hf'⟩ := hguard h a hs ha
          have hc : count h ≤ 2*F*(rows.card+2*F) := by
            exact (GuardedVisitTape.repeatVisitCount_le report hgeom hlink C hC hf' prior hold).trans
              (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hf)
                (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hf) _))
          have hcap' : count h ≤ cap := by dsimp [cap]; omega
          have hone : ∑ b : Port d, S h b = 1 := by
            simp only [S,probeSafeKernel,hs,ite_false,freshMass,ha,Option.elim_some]
          have hterm (b : Port d) : δ h ≤ P (b::h)-P h := by
            have hinc := report.comparisonVisitCount_increment_le x prior h b
            change count h ≤ count (b::h) ∧ count (b::h) ≤ count h+1 at hinc
            have hbcap : count (b::h) ≤ cap := by dsimp [cap]; omega
            have hcost := report.comparisonRepeatCost_le_visit_increment physical hgeom hp.1 x known record
              prior h b (fun u hu => hknown h u hs hu)
            change physicalProbeRepeatCost report.exteriorLinks physical p start known record h ≤
              p*((count (b::h)-count h : ℕ) : ℝ) at hcost
            simpa only [δ,hs,ite_false,P,min_eq_left hbcap,min_eq_left hcap',
              Nat.cast_sub hinc.1,mul_sub] using hcost
          calc
            _ = (∑ b : Port d, S h b)*δ h := by rw [hone,one_mul]
            _ ≤ _ := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hterm b) (hK _ _)
  have hsum := probeCharge_le_remaining_potential S δ P (p*(cap : ℝ)) hK hm hcap hstep n []
  have hzero : P [] = 0 := by
    simp only [P,count,List.reverse_nil,wordVisits,repeatVisitCount,Nat.zero_min,Nat.cast_zero,mul_zero]
  rw [hzero,sub_zero] at hsum
  exact hsum

end LorentzMirror.Retention.ClippedUnionExterior
