import LorentzMirror.Escape.Retention.ClippedStoppedRepeat
import LorentzMirror.Escape.Retention.ClippedBlockedFlight

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Enumerates exactly the local cap and row faults needed to
dominate a failure of the guarded-visit test on a live prefix.
The later cases carry the actual first-flight parse and hop. -/
inductive VisitTapeFault (C : ℕ) :
    Finset (ClippedProbeRow (d := d) width) → FlightVelocity width → List (Port d) → Prop
  | row {rows x w} : ((report.flightRowStock C x) ∩ rows).Nonempty →
      VisitTapeFault C rows x w
  | trailing {rows x w y} :
      report.straightWord x w.length = some (w,y) → C < w.length →
      VisitTapeFault C rows x w
  | long {rows x w r} :
      report.parseFirstFlight x w = some r → C ≤ r.straightLength →
      VisitTapeFault C rows x w
  | later {rows x w r next} :
      report.parseFirstFlight x w = some r →
      report.exteriorLinks.move (r.arrival.1,r.departure) = some next →
      VisitTapeFault C (rows ∪ report.flightRowStock C x) (next.1,next.2.opposite) r.suffix →
      VisitTapeFault C rows x w

/-- A failed guarded-row record is covered by an actual parsed
row fault, an actual long run or the actual number of completed
turns exceeding the count budget. -/
theorem LiveFlightTape.guarded_or_fault
    (C : ℕ) {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y)
    (rows : Finset (ClippedProbeRow (d := d) width)) :
    report.GuardedVisitTape C rows x w (complete.length+1) ∨
      report.VisitTapeFault C rows x w := by
  induction h generalizing rows with
  | @straight x w y hw =>
      by_cases hs : Disjoint (report.flightRowStock C x) rows
      · by_cases hc : w.length ≤ C
        · exact Or.inl (.straight hw hc hs)
        · exact Or.inr (.trailing hw (by omega))
      · exact Or.inr (.row (Finset.not_disjoint_iff_nonempty_inter.mp hs))
  | @turn x w r next complete trailing y hr hm ht ih =>
      by_cases hs : Disjoint (report.flightRowStock C x) rows
      · by_cases hc : r.straightLength+1 ≤ C
        · rcases ih (rows ∪ report.flightRowStock C x) with h | h
          · exact Or.inl (.turn hr hm hc hs h)
          · exact Or.inr (.later hr hm h)
        · exact Or.inr (.long hr (by omega))
      · exact Or.inr (.row (Finset.not_disjoint_iff_nonempty_inter.mp hs))

/-- Every geometrically blocked successor is already blocked in
the paid choice at its transverse departure, before its live hop. -/
theorem blockedSuccessor_charge_hazard (C : ℕ)
    (hC : ∀ j i, C+1 ≤ width j i)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (rows : Finset (ClippedProbeRow (d := d) width)) (r : FirstFlightReport width)
    (next : FlightVelocity width)
    (hm : report.exteriorLinks.move (r.arrival.1,r.departure) = some next)
    (htrans : r.arrival.2.1 ≠ r.departure.1)
    (hblock : (report.flightRowStock C (next.1,next.2.opposite) ∩ rows).Nonempty) :
    ∃ line ∈ report.rowNeighborPhysicalLines rows,
      r.arrival.2.1 ≠ line.axis ∧
      line.Contains (clippedSite (lower r.arrival.1.1) (positive r.arrival.1.1) r.arrival.1.2) := by
  have hs : report.straightNext (r.arrival.1,r.departure) = some (next.1,next.2.opposite) := by
    simp [straightNext,hm]
  have hsub := report.flightRowStock_of_departure_subset C (r.arrival.1,r.departure) _ hs
  refine report.blockedFlight_hazard (C+1) hC hrev rows (r.arrival.1,r.departure) r.arrival.2 htrans ?_
  obtain ⟨a,ha⟩ := hblock
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
  exact ⟨a,Finset.mem_inter.mpr ⟨hsub h₁,h₂⟩⟩

end LorentzMirror.Retention.ClippedUnionExterior
