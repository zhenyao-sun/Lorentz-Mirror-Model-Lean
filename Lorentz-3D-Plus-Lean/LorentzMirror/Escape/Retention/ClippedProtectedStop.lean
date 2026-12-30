import LorentzMirror.Escape.Retention.ClippedBlockedFirstStop
import LorentzMirror.Escape.Retention.ClippedFreshPayoff
import LorentzMirror.Escape.Retention.ClippedTurnAnswers

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The physical probe rejects a live queried prefix if its actual
clocked tape fails the stronger past-turn and marked-row guard. -/
def protectedProbeReject (C F : ℕ) (x : FlightVelocity width)
    (rows : Finset (ClippedProbeRow (d := d) width))
    (sites : Finset (Σ j, ClippedGrid (width j))) (h : List (Port d)) : Prop :=
  ∃ y, report.exteriorLinks.wordArrival h.reverse x = some y ∧
    ¬∃ complete f, f ≤ F+1 ∧ report.TurnProtectedTape C rows sites none x h.reverse y complete f

/-- Every rejected positive live prefix is one of the physical clock
or paid row-stop classes. This uses the actual checked parser and
the first (F) completed turns, with no idealized positional trace. -/
theorem protectedProbeReject_clock_or_row
    (C F : ℕ) {p : ℝ} (x : FlightVelocity width)
    (rows : Finset (ClippedProbeRow (d := d) width))
    (sites : Finset (Σ j, ClippedGrid (width j))) (h : List (Port d))
    (hpos : 0 < report.exteriorLinks.wordPayoff p (fun _ => 1) h.reverse x)
    (hbad : report.protectedProbeReject C F x rows sites h) :
    (F+1 ≤ report.exteriorLinks.wordTurnCount h.reverse x) ∨
      (∃ s, report.exteriorLinks.wordStraightRun s C h.reverse x) ∨
      report.clippedPaidRowFault C F x rows sites h := by
  obtain ⟨y,hy,hunprotected⟩ := hbad
  obtain ⟨complete,trailing,htape⟩ := report.liveFlightTape_of_wordArrival x h.reverse y hy
  have htrans := LiveFlightTape.transverse report htape hpos
  by_cases hcount : complete.length ≤ F
  · by_cases hlong : ∃ s, report.exteriorLinks.wordStraightRun s C h.reverse x
    · exact Or.inr (Or.inl hlong)
    have hcap := LiveFlightTape.short_of_no_long_run report C htape hlong
    rcases LiveFlightTape.protected_or_fault report C htape rows sites none (by simp) with
      hsafe | hfault
    · exact (hunprotected ⟨complete,complete.length+1,by omega,hsafe⟩).elim
    · rcases ProtectedTapeFault.clock_or_row report hfault with hclock | hrow
      · exact (hlong hclock).elim
      · exact Or.inr (Or.inr ⟨complete,trailing,y,htape,hcount,
          fun r hr => ⟨hcap r hr,htrans r hr⟩,hrow⟩)
  · rw [LiveFlightTape.wordTurnCount_eq report htape htrans]
    exact Or.inl (by omega)

end LorentzMirror.Retention.ClippedUnionExterior
