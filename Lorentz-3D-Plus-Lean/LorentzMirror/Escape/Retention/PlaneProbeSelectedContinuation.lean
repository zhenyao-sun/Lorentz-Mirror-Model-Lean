import LorentzMirror.Escape.Retention.PlaneProbeLateCharges

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem ExteriorLinks.wordPayoff_append (L : ExteriorLinks ι d) (p : ℝ)
    (reward : ι × Port d → ℝ) (u v : List (Port d)) (x : ι × Port d) :
    L.wordPayoff p reward (u++v) x =
      L.wordPayoff p (L.wordPayoff p reward v) u x := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append,wordPayoff]
      cases L.move (x.1,b) with
      | none => rfl
      | some next =>
          simp only [Option.elim_some]
          rw [ih]

theorem ExteriorLinks.wordPayoff_eq_sum_endpoints [DecidableEq ι]
    (L : ExteriorLinks ι d) (p : ℝ) (reward : ι × Port d → ℝ)
    (w : List (Port d)) (x : ι × Port d) :
    L.wordPayoff p reward w x =
      ∑ y : ι × Port d, L.wordPayoff p (fun z => if z = y then 1 else 0) w x * reward y := by
  induction w generalizing x with
  | nil =>
      simp only [wordPayoff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  | cons b w ih =>
      simp only [wordPayoff]
      cases h : L.move (x.1,b) with
      | none => simp
      | some next =>
          simp only [Option.elim_some,mul_assoc,← Finset.mul_sum]
          rw [ih]

namespace ClippedUnionExterior

variable {I : Type*} [Fintype I] {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

/-- Select once at the decision clock, then continue with actual
killed decisions. This is the unnormalized selected arrival law
acting on the exact later payoff. -/
theorem selectedArrivalMass_continue
    (report : ClippedUnionExterior (width := width) lower positive)
    (p : ℝ) {k : ℕ} (desired : Fin (k+1) ↪ Fin d) (N R s : ℕ)
    (x : UnionVelocity width) (reward : UnionVelocity width → ℝ) :
    (∑ u : ProbeWords d R, ∑ v : ProbeWords d s,
      if selectedProbeWord x.2 u.ports N desired then
        report.exteriorLinks.wordPayoff p reward (u.ports++v.ports) x else 0) =
      ∑ y, report.selectedArrivalMass p desired N R x y *
        (report.exteriorLinks.forwardApply p)^[s] reward y := by
  let P := (report.exteriorLinks.forwardApply p)^[s] reward
  have he (u : ProbeWords d R) :
      (∑ v : ProbeWords d s, report.exteriorLinks.wordPayoff p reward (u.ports++v.ports) x) =
        ∑ y : UnionVelocity width, report.exteriorLinks.wordPayoff p
          (fun z => if z = y then 1 else 0) u.ports x * P y := by
    have hword (v : ProbeWords d s) :
        report.exteriorLinks.wordPayoff p reward (u.ports++v.ports) x =
          ∑ y : UnionVelocity width, report.exteriorLinks.wordPayoff p
            (fun z => if z = y then 1 else 0) u.ports x *
              report.exteriorLinks.wordPayoff p reward v.ports y := by
      rw [ExteriorLinks.wordPayoff_append,ExteriorLinks.wordPayoff_eq_sum_endpoints]
    simp_rw [hword]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    simp_rw [← report.exteriorLinks.forwardApply_iterate_eq_word_sum]
    try rfl
  unfold selectedArrivalMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (UnionVelocity width)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : selectedProbeWord x.2 u.ports N desired
  · simp only [hu,ite_true]
    exact he u
  · simp [hu]

end ClippedUnionExterior

end LorentzMirror.Retention
