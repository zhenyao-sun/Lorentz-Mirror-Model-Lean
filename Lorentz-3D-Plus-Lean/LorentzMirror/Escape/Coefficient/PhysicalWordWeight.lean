import LorentzMirror.Escape.Coefficient.PhysicalWord

open Finset MeasureTheory

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def turnParameter (d : ℕ) (p : ℝ) : ℝ := 2 * ((d : ℝ)-1) * turnWeight d p

theorem straightWeight_eq_one_sub_turnParameter {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    straightWeight d p = 1-turnParameter d p := by
  have hh : (2*(d : ℝ)-1) ≠ 0 := by
    have hh : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold straightWeight turnParameter turnWeight
  field_simp
  ring

theorem wordMass_eq_pow {l : ℕ} (u : Fin l → ℤ) (hu : ∀ j, u j ≠ 0) (t : ℝ) :
    wordMass t u = (t/2)^l * (1-t)^((∑ j, (u j).natAbs)-l) := by
  have hsum : (∑ j, ((u j).natAbs-1)) + l = ∑ j, (u j).natAbs := by
    calc
      _ = ∑ j : Fin l, ((u j).natAbs-1+1) := by simp [sum_add_distrib]
      _ = _ := sum_congr rfl fun j _ => by have := Int.natAbs_pos.mpr (hu j); omega
  unfold wordMass
  simp only [signedMass,hu,ite_false,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [prod_pow_eq_pow_sum,← hsum,Nat.add_sub_cancel]

theorem alternating_period {l : ℕ} (u v : Fin l → ℤ) (i k : Fin d)
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (alternatingSchedule u v i k hu hv).period = (∑ j, (u j).natAbs) + ∑ j, (v j).natAbs := by
  let r := alternatingSchedule u v i k hu hv
  have hpair (j : ℕ) : r.time (2*j) =
      (∑ a ∈ range j,(signedEntry u a).natAbs) + ∑ a ∈ range j,(signedEntry v a).natAbs := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1)=2*j+1+1 by omega,r.time_succ,r.time_succ,ih,sum_range_succ,sum_range_succ]
      have he : r.length (2*j) = (signedEntry u j).natAbs := by
        simp [r,alternatingSchedule,show 2*j%2=0 by omega,show 2*j/2=j by omega]
      have ho : r.length (2*j+1) = (signedEntry v j).natAbs := by
        simp [r,alternatingSchedule,show (2*j+1)%2≠0 by omega,show (2*j+1)/2=j by omega]
      rw [he,ho]
      omega
  change r.time (2*l) = _
  rw [hpair]
  congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;> simp

namespace PhysicalWord

variable {d n : ℕ} {hd : 0 < d} (b : PhysicalWord hd n)

theorem mass_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hd' : 2 ≤ d)
    (hh : straightWeight d p ≠ 0) :
    (environmentLaw d p (traceEvent (b.schedule.rooted b.offset) b.schedule.period)).toReal =
      (wordMass (turnParameter d p) b.first * wordMass (turnParameter d p) b.second /
        ((d : ℝ)-1)^(2*(n+2))) *
      (crossingWeight d p / straightWeight d p ^ 2) ^ b.schedule.crossingSites.card := by
  rw [b.schedule.traceEvent_weight_exact b.distinct b.alternates b.closes hp hd' hh b.offset_lt_period]
  congr 1
  rw [wordMass_eq_pow b.first b.first_nonzero,wordMass_eq_pow b.second b.second_nonzero,
    ← straightWeight_eq_one_sub_turnParameter hd']
  have ha (z : Fin (n+2) → ℤ) (hz : ∀ j, z j ≠ 0) : n+2 ≤ ∑ j, (z j).natAbs := by
    have h := sum_le_sum (s := (univ : Finset (Fin (n+2))))
      (f := fun _ => 1) (g := fun j => (z j).natAbs)
      (fun j _ => Int.natAbs_pos.mpr (hz j))
    simpa using h
  have hlen := alternating_period b.first b.second (Port.first hd).1 b.transverse b.first_nonzero b.second_nonzero
  have hexp : b.schedule.period - b.schedule.count =
      ((∑ j, (b.first j).natAbs)-(n+2)) + ((∑ j, (b.second j).natAbs)-(n+2)) := by
    change b.schedule.period - 2*(n+2) = _
    change b.schedule.period = _ at hlen
    have h₁ := ha b.first b.first_nonzero
    have h₂ := ha b.second b.second_nonzero
    omega
  rw [hexp,pow_add]
  have hscale : turnParameter d p / 2 = ((d : ℝ)-1) * turnWeight d p := by
    unfold turnParameter
    ring
  have hne : (d : ℝ)-1 ≠ 0 := by
    have hd'' : (2:ℝ) ≤ d := by exact_mod_cast hd'
    linarith
  rw [hscale,mul_pow,show b.schedule.count = (n+2)+(n+2) by change 2*(n+2)=_; omega,
    show 2*(n+2) = (n+2)+(n+2) by omega,pow_add,pow_add]
  field_simp
  ring

end PhysicalWord

end

end LorentzMirror.Escape.Coefficient
