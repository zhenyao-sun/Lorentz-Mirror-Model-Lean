import LorentzMirror.Escape.Retention.ClippedTurnSiteGuard
import LorentzMirror.Escape.Retention.PlaneProbeEarlyFlight

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- A protected current query which revisits a previous turn
has an earlier chronological prefix ending exactly at that turn.
After that departure, its own short straight continuation is the
one that revisits it. -/
theorem TurnProtectedTape.turn_revisit_source
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    {C rows sites pending x w y complete F} (hC : ∀ j i, C+1 ≤ width j i)
    (h : report.TurnProtectedTape C rows sites pending x w y complete F)
    (r : FirstFlightReport width) (hr : r ∈ complete) (hy : y.1 = r.arrival.1) :
    ∃ pfx suffix, w = pfx++r.departure::suffix ∧
      report.exteriorLinks.wordArrival pfx x = some r.arrival ∧
      (∃ n < C, report.flightTrace (r.arrival.1,r.departure) (n+1) = some y) ∧
      report.transversePivot r.arrival.1 := by
  induction h with
  | straight => simp at hr
  | @turn rows sites pending x w q next y complete F hq hm hc hg htail ih =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w q hq
      rcases List.mem_cons.mp hr with heq | hr
      · subst r
        by_cases htailTurn : complete = []
        · subst complete
          cases htail with
          | straight ht hn hs hp =>
              have hlast := report.straightWord_trace (next.1,next.2.opposite) q.suffix.length
              rw [ht,Option.map_some] at hlast
              have hhop : report.flightTrace (q.arrival.1,q.departure) 1 = some (next.1,next.2.opposite) := by
                unfold flightTrace
                simp [straightNext,hm]
              have hreturn : report.flightTrace (q.arrival.1,q.departure) (q.suffix.length+1) = some y := by
                rw [Nat.add_comm,report.flightTrace_add,hhop,Option.bind_some,← hlast]
              have hpos : q.suffix.length+1 < C+1 := by omega
              refine ⟨u,q.suffix,he,report.straightWord_wordArrival _ _ _ _ hu,⟨q.suffix.length,hn,hreturn⟩,?_⟩
              exact report.flightTrace_return_to_start_pivot hgeom hlink (C+1) hC (q.arrival.1,q.departure) y _
                hpos (by omega) hreturn hy.symm
        · have hnever := TurnProtectedTape.pending_site_retired report hgeom hlink hC htail htailTurn
            (q.arrival.1,q.departure) (by simp)
          exact (hnever hy).elim
      · obtain ⟨pfx,suffix,hs,hl,hreturn,hpivot⟩ := ih hr hy
        let first := u++[q.departure]
        have hfirst : report.exteriorLinks.wordArrival first x = some (next.1,next.2.opposite) := by
          unfold first
          rw [report.wordArrival_append_tape,report.straightWord_wordArrival _ _ _ _ hu]
          simp [wordArrival,hm]
        refine ⟨first++pfx,suffix,?_,?_,hreturn,hpivot⟩
        · simp [first,he,hs,List.append_assoc]
        · rw [report.wordArrival_append_tape,hfirst,Option.bind_some,hl]

/-- An actual earlier turn causing a protected repeat cannot be
early enough that its capped continuation stays in the initial
physical margin. This is the geometric cutoff used before the
selected mass is propagated. -/
theorem turn_revisit_not_early
    (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (m n : ℕ) (x y : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m)
    (hreturn : report.flightTrace x (n+1) = some y) (hy : x.1 = y.1) :
    B < m+(n+1) := by
  by_contra! he
  exact (report.flightTrace_early_ne_start origin B hface j m (n+1) (by omega) he x y hx hreturn)
    (congrArg (unionPhysicalSite (lower := lower) (positive := positive)) hy.symm)


/-- A live physical decision word stays in the original box's
early envelope through its actual clock, irrespective of turns. -/
theorem wordArrival_earlyEnvelope
    (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (m : ℕ) (w : List (Port d)) (x y : FlightVelocity width)
    (hm : m+w.length ≤ B)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m)
    (hw : report.exteriorLinks.wordArrival w x = some y) :
    y.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j (m+w.length) := by
  induction w generalizing m x with
  | nil =>
      have he : x = y := Option.some.inj hw
      simpa [he] using hx
  | cons b w ih =>
      cases hs : report.exteriorLinks.move (x.1,b) with
      | none => simp [ExteriorLinks.wordArrival,hs] at hw
      | some z =>
          simp only [ExteriorLinks.wordArrival,hs,Option.bind_some] at hw
          have hsmall : m < B := by
            simp only [List.length_cons] at hm
            omega
          obtain ⟨henv,_,_⟩ := report.earlyEnvelope_live_step origin B hface hsmall hx hs
          have hlen : m+1+w.length ≤ B := by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hm
          simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
            ih (m+1) (z.1,z.2.opposite) hlen henv hw

/-- A protected turn-pin repeat in a physical plane probe must
have a late source, since an early source plus the entire
hypothetical short flight would still be inside the margin. -/
theorem turn_revisit_source_clock_ge
    (origin : I → Site d) (B R C : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (x y : FlightVelocity width) (pfx : List (Port d)) (r : FirstFlightReport width)
    (hRC : R+C ≤ B)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hpfx : report.exteriorLinks.wordArrival pfx x = some r.arrival)
    (hreturn : ∃ n < C, report.flightTrace (r.arrival.1,r.departure) (n+1) = some y)
    (hy : y.1 = r.arrival.1) : R ≤ pfx.length := by
  by_contra! h
  obtain ⟨n,hn,hreturn⟩ := hreturn
  have henv := report.wordArrival_earlyEnvelope origin B hface j 0 pfx x r.arrival
    (by omega) hx hpfx
  have hlate := report.turn_revisit_not_early origin B hface j (0+pfx.length) n
    (r.arrival.1,r.departure) y henv hreturn hy.symm
  omega

end LorentzMirror.Retention.ClippedUnionExterior
