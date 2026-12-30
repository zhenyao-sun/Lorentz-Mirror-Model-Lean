import LorentzMirror.Escape.Retention.ClippedFlightWordReplay
import LorentzMirror.Escape.Retention.PlaneProbeSelectedContinuation

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The initial straight length, its live arrival, the next
nonstraight departure, and the remaining observed letters. -/
structure FirstFlightReport (width : I → Fin d → ℕ) where
  straightLength : ℕ
  arrival : FlightVelocity width
  departure : Port d
  suffix : List (Port d)

/-- Decode the first completed flight from the actual clipped
decision word. Current velocity is recomputed after each live
exterior hop. -/
noncomputable def parseFirstFlight (x : FlightVelocity width) :
    List (Port d) → Option (FirstFlightReport width)
  | [] => none
  | b::w =>
      if b = x.2 then
        (report.straightNext x).bind fun y =>
          (parseFirstFlight y w).map fun r => {r with straightLength := r.straightLength+1}
      else some ⟨0,x,b,w⟩

/-- Decompose an actual observed clipped word at the first
nonstraight departure, with uniquely reconstructed live prefix. -/
theorem parseFirstFlight_reconstruct (x : FlightVelocity width) (w : List (Port d))
    (r : FirstFlightReport width) (h : report.parseFirstFlight x w = some r) :
    ∃ u : List (Port d), report.straightWord x r.straightLength = some (u,r.arrival) ∧
      w = u ++ r.departure::r.suffix ∧ r.departure ≠ r.arrival.2 := by
  induction w generalizing x r with
  | nil => simp [parseFirstFlight] at h
  | cons b w ih =>
      by_cases he : b = x.2
      · simp only [parseFirstFlight,he,ite_true] at h
        cases hm : report.straightNext x with
        | none => simp [hm] at h
        | some y =>
            cases hr : report.parseFirstFlight y w with
            | none => simp [hm,hr] at h
            | some q =>
                have hq : {q with straightLength := q.straightLength+1} = r := by
                  simpa only [hm,hr,Option.bind_some,Option.map_some,Option.some.injEq] using h
                subst r
                obtain ⟨u,hu,hw,hd⟩ := ih y q hr
                refine ⟨x.2::u,?_,?_,hd⟩
                · simp [straightWord,hm,hu]
                · simp [he,hw]
      · have hr : (⟨0,x,b,w⟩ : FirstFlightReport width) = r := by
          simpa only [parseFirstFlight,he,ite_false,Option.some.injEq] using h
        subst r
        exact ⟨[],rfl,rfl,he⟩

/-- Positive actual words cannot record a same-axis reversal at
their first turn. With the straight cutoff, their exact weight
splits into one flight-choice weight and the actual suffix payoff. -/
theorem parseFirstFlight_weight {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) (w : List (Port d)) (r : FirstFlightReport width)
    (h : report.parseFirstFlight x w = some r) (reward : FlightVelocity width → ℝ)
    (hw : 0 < report.exteriorLinks.wordPayoff p reward w x)
    (C : ℕ) (hC : r.straightLength < C) :
    let a : FlightChoice d C := (⟨r.straightLength,hC⟩,r.departure)
    r.departure.1 ≠ r.arrival.2.1 ∧
      report.exteriorLinks.wordPayoff p reward w x =
        report.flightChoiceWeight p x a *
          (report.flightChoiceNext x a).elim 0
            (report.exteriorLinks.wordPayoff p reward r.suffix) := by
  intro a
  obtain ⟨u,hu,hword,hne⟩ := report.parseFirstFlight_reconstruct x w r h
  have hE :
      report.exteriorLinks.wordPayoff p reward w x =
        (1-freshTransverseProb d p)^r.straightLength *
          (freshScatter p r.arrival.2.opposite r.departure *
            (report.exteriorLinks.move (r.arrival.1,r.departure)).elim 0
              (fun y => report.exteriorLinks.wordPayoff p reward r.suffix (y.1,y.2.opposite))) := by
    rw [hword,ExteriorLinks.wordPayoff_append,report.straightWord_payoff x _ u r.arrival hu]
    rfl
  have hax : r.departure.1 ≠ r.arrival.2.1 := by
    intro he
    have hs : freshScatter p r.arrival.2.opposite r.departure = 0 := by
      simp [freshScatter_forward_eq_flight,hne,he]
    rw [hE,hs,zero_mul,mul_zero] at hw
    exact (lt_irrefl _ hw)
  refine ⟨hax,?_⟩
  have ht := report.straightWord_trace x r.straightLength
  rw [hu,Option.map_some] at ht
  rw [hE]
  unfold flightChoiceWeight flightChoiceNext
  change _ = (report.flightTrace x r.straightLength).elim 0 _ * _
  rw [← ht]
  simp only [Option.elim_some,Option.bind_some]
  change _ = (if r.departure.1 ≠ r.arrival.2.1 then _ else _) * _
  rw [ite_eq_left hax,mul_assoc]
  cases hs : report.exteriorLinks.move (r.arrival.1,r.departure) <;> simp [a,hs]

end LorentzMirror.Retention.ClippedUnionExterior
