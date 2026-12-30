import LorentzMirror.Escape.Retention.PlaneProbeFlights
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace LorentzMirror.Retention

open scoped Classical BigOperators

abbrev PlanePosition (k : ℕ) := ℤ × ℤ × (Fin k → ℤ)

namespace PlaneProbeSeed

/-- A completed set of flights in chronological order, with a separate
label for every selected normal flight, the selected tangential flight,
and each unselected flight. The ordering and velocities are fixed before
the selected lengths are integrated. -/
structure ClockPlan (k u N : ℕ) where
  order : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin u)
  normalSign : Fin k → Bool
  tangentSign : Bool
  fixedVelocity : Fin u → PlanePosition k
  fixedLength : Fin u → ℕ
  tail : List (PlanePosition k)

variable {k u N B M : ℕ}

def ClockPlan.lengthAt (P : ClockPlan k u N) (s : PlaneProbeSeed k B M) (j : Fin N) : ℕ :=
  match P.order j with
  | .inl i => (s.2.1 i).val + 1
  | .inr (.inl _) => s.2.2.val + 1
  | .inr (.inr i) => P.fixedLength i

def ClockPlan.velocityAt (P : ClockPlan k u N) (j : Fin N) : PlanePosition k :=
  match P.order j with
  | .inl i => (0,0,fun l => if l = i then if P.normalSign i then 1 else -1 else 0)
  | .inr (.inl _) => (if P.tangentSign then 1 else -1,0,0)
  | .inr (.inr i) => P.fixedVelocity i

def ClockPlan.flightPrefix (P : ClockPlan k u N) (s : PlaneProbeSeed k B M) :
    List (PlanePosition k) :=
  (List.ofFn fun j : Fin N => List.replicate (P.lengthAt s j) (P.velocityAt j)).flatten

def ClockPlan.fixedTime (P : ClockPlan k u N) : ℕ :=
  k+1 + ∑ i, P.fixedLength i

def ClockPlan.fixedDisplacement (P : ClockPlan k u N) : PlanePosition k :=
  ∑ i, P.fixedLength i • P.fixedVelocity i

theorem ClockPlan.prefix_length (P : ClockPlan k u N) (s : PlaneProbeSeed k B M) :
    (P.flightPrefix s).length = P.fixedTime + s.extraLength := by
  rw [flightPrefix,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  rw [← Equiv.sum_comp P.order.symm]
  simp [lengthAt,Fintype.sum_sum_type,Finset.sum_add_distrib,fixedTime,extraLength]
  omega

private theorem sum_flatten_ofFn {G : Type*} [AddCommMonoid G] (f : Fin N → List G) :
    (List.ofFn f).flatten.sum = ∑ i, (f i).sum := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.sum_append,ih,Fin.sum_univ_succ]

theorem ClockPlan.prefix_sum (P : ClockPlan k u N) (s : PlaneProbeSeed k B M) :
    (P.flightPrefix s).sum =
      P.fixedDisplacement +
      (((if P.tangentSign then 1 else -1) * ((s.2.2.val : ℤ)+1),0,
        fun i => (if P.normalSign i then 1 else -1) * (((s.2.1 i).val : ℤ)+1)) : PlanePosition k) := by
  rw [flightPrefix,sum_flatten_ofFn]
  simp only [List.sum_replicate]
  rw [← Equiv.sum_comp P.order.symm]
  simp only [lengthAt,velocityAt,Equiv.apply_symm_apply,Fintype.sum_sum_type,
    Fintype.sum_unique, fixedDisplacement]
  ext i
  · simp [Prod.fst_sum,mul_comm]
    ring
  · simp [Prod.snd_sum,Prod.fst_sum]
  · simp [Prod.snd_sum,Finset.sum_apply,Pi.add_apply,Pi.mul_apply,mul_ite,ite_mul]
    ring

/-- At the deterministic decision horizon, the unselected displacement
depends on the selected lengths only through their total. -/
def ClockPlan.otherAt (P : ClockPlan k u N) (R z : ℕ) : PlanePosition k :=
  P.fixedDisplacement + (P.tail.take (R-(P.fixedTime+z))).sum

theorem ClockPlan.endpoint_at_clock (P : ClockPlan k u N) (R : ℕ)
    (s : PlaneProbeSeed k B M) (hfinish : P.fixedTime + s.extraLength ≤ R) :
    ((s.1.1.val : ℤ),(s.1.2.val : ℤ),0) + ((P.flightPrefix s ++ P.tail).take R).sum =
      endpoint P.normalSign P.tangentSign (P.otherAt R) s := by
  have hlen := P.prefix_length s
  rw [← hlen] at hfinish
  have ht : ((P.flightPrefix s ++ P.tail).take R) =
      P.flightPrefix s ++ P.tail.take (R-(P.flightPrefix s).length) := by
    rw [← Nat.add_sub_of_le hfinish, List.take_append]
    simp
  rw [ht,List.sum_append,P.prefix_sum,hlen]
  simp only [otherAt,endpoint]
  ext i <;> simp <;> ring

/-- The clock-tested mass at one position uses the original tuple
weights. Tests can also discard killed or otherwise ineligible walks. -/
theorem ClockPlan.endpoint_mass_at_clock_le (P : ClockPlan k u N) (R : ℕ)
    (target : PlanePosition k) (eligible : Finset (PlaneProbeSeed k B M))
    (hfinish : ∀ s ∈ eligible, P.fixedTime+s.extraLength ≤ R) (t : ℝ) (ht : t ∈ Set.Ioc 0 1) :
    (∑ s ∈ eligible.filter (fun s =>
      ((s.1.1.val : ℤ),(s.1.2.val : ℤ),0) + ((P.flightPrefix s ++ P.tail).take R).sum = target),
      (1/(B : ℝ)^2)*t^(k+1)*(1-t)^s.extraLength) ≤ (1/(B : ℝ)^2)*t^k := by
  have he : eligible.filter (fun s =>
      ((s.1.1.val : ℤ),(s.1.2.val : ℤ),0) + ((P.flightPrefix s ++ P.tail).take R).sum = target) =
      eligible.filter (fun s => endpoint P.normalSign P.tangentSign (P.otherAt R) s = target) := by
    ext s
    simp only [Finset.mem_filter]
    exact and_congr_right fun hs => by rw [P.endpoint_at_clock R s (hfinish s hs)]
  rw [he]
  exact endpoint_mass_le P.normalSign P.tangentSign (P.otherAt R) target eligible t ht

end PlaneProbeSeed

end LorentzMirror.Retention
