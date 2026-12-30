import LorentzMirror.Escape.Retention.ClippedFlightAdaptiveCost

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Reconstruct the actual departure word of a live straight prefix.
A link may alter the next straight port, so each letter is taken
from the arrival reached by the preceding letters. -/
noncomputable def straightWord (x : FlightVelocity width) :
    ℕ → Option (List (Port d) × FlightVelocity width)
  | 0 => some ([],x)
  | n+1 => (report.straightNext x).bind fun y =>
      (straightWord y n).map fun z => (x.2::z.1,z.2)

theorem straightWord_trace (x : FlightVelocity width) (n : ℕ) :
    (report.straightWord x n).map Prod.snd = report.flightTrace x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      unfold flightTrace
      rw [Function.iterate_succ_apply]
      change (report.straightWord x (n+1)).map Prod.snd =
        (fun a => a.bind report.straightNext)^[n] (report.straightNext x)
      simp only [straightWord]
      cases hm : report.straightNext x with
      | none =>
          have hnone (n : ℕ) : (fun a => a.bind report.straightNext)^[n]
              (none : Option (FlightVelocity width)) = none := by
            induction n with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
          exact (hnone _).symm
      | some y =>
          change ((report.straightWord y n).map (fun z => (x.2::z.1,z.2))).map Prod.snd =
            report.flightTrace y n
          rw [Option.map_map]
          exact ih y

theorem straightWord_length (x : FlightVelocity width) (n : ℕ)
    (w : List (Port d)) (y : FlightVelocity width)
    (h : report.straightWord x n = some (w,y)) : w.length = n := by
  induction n generalizing x w y with
  | zero =>
      have he := Option.some.inj h
      exact congrArg (fun z : List (Port d) × FlightVelocity width => z.1.length) he.symm
  | succ n ih =>
      simp only [straightWord] at h
      cases hm : report.straightNext x with
      | none => simp [hm] at h
      | some z =>
          cases hw : report.straightWord z n with
          | none => simp [hm,hw] at h
          | some out =>
              rcases out with ⟨v,a⟩
              simp only [hm,hw,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              rw [← h.1,List.length_cons,ih z v a hw]

/-- Exact prefix weight at its replayed arrival, including arbitrary
rotation or box change carried by the exterior. -/
theorem straightWord_payoff (x : FlightVelocity width) (n : ℕ)
    (w : List (Port d)) (y : FlightVelocity width)
    (h : report.straightWord x n = some (w,y)) (p : ℝ)
    (reward : FlightVelocity width → ℝ) :
    report.exteriorLinks.wordPayoff p reward w x =
      (1-freshTransverseProb d p)^n * reward y := by
  induction n generalizing x w y with
  | zero =>
      have he := Option.some.inj h
      obtain ⟨hw,hy⟩ := Prod.mk.inj he
      subst w
      subst y
      simp [wordPayoff]
  | succ n ih =>
      simp only [straightWord,straightNext] at h
      cases hm : report.exteriorLinks.move x with
      | none => simp [hm] at h
      | some next =>
          cases hw : report.straightWord (next.1,next.2.opposite) n with
          | none => simp [hm,hw] at h
          | some out =>
              rcases out with ⟨v,a⟩
              simp only [hm,hw,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              rw [← h.1,← h.2]
              simp only [wordPayoff,hm,Option.elim_some,ih _ _ _ hw,
                freshScatter_forward_eq_flight,eq_self,ite_true,pow_succ',mul_assoc]

/-- The actual finite word prefix realizes the flight-choice mass,
with the next transverse decision evaluated at the live arrival. -/
theorem flightChoiceWeight_eq_replayed_word {C : ℕ} (p : ℝ) (x : FlightVelocity width)
    (choice : FlightChoice d C) (w : List (Port d)) (y : FlightVelocity width)
    (h : report.straightWord x choice.1.val = some (w,y)) :
    report.flightChoiceWeight p x choice =
      report.exteriorLinks.wordPayoff p
        (fun a => if choice.2.1 ≠ a.2.1 then freshScatter p a.2.opposite choice.2 else 0) w x := by
  have htrace := report.straightWord_trace x choice.1.val
  rw [h,Option.map_some] at htrace
  rw [flightChoiceWeight,← htrace,Option.elim_some,report.straightWord_payoff x _ w y h]
  simp [mul_ite]

end LorentzMirror.Retention.ClippedUnionExterior
