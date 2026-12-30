import LorentzMirror.Escape.Retention.ClippedTurnAnswers
import LorentzMirror.Escape.Retention.ClippedPaidFlightEncoding

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- A protected live prefix cannot have an early unsafe old mark
in its starting box. The other unsafe case rewinds to the real
transverse departure, which must be a late pivot. -/
theorem protectedUnsafePin_late_source
    (origin : I → Site d) (B R : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    {C rows sites x h y complete F} (hC : ∀ j i, C+1 ≤ width j i) (hRC : R+C ≤ B)
    (j : I) (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (safe : report.TurnProtectedTape C rows sites none x h.reverse y complete F)
    {p : ℝ} (hpos : 0 < report.exteriorLinks.wordPayoff p (fun _ => 1) h.reverse x)
    (known : Finset (Site d)) (record : known → Matching d) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    (∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites) →
    unsafeProbeSite known record
      (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h).1 (physical y.1) →
    (R < h.length ∧ physical y.1 ∈ known) ∨
      ∃ r ∈ complete, ∃ pfx suffix,
        h.reverse = pfx++r.departure::suffix ∧
        report.exteriorLinks.wordArrival pfx x = some r.arrival ∧
        R ≤ pfx.length ∧ r.departure.1 ≠ r.arrival.2.1 ∧ report.transversePivot r.arrival.1 := by
  intro physical hmarked hu
  have h := TurnProtectedTape.unsafe_pin_source report physical hgeom hgeom hlink hC safe known record hu
  obtain ⟨_,htape⟩ := TurnProtectedTape.live report safe
  rcases h with ⟨hk,hne⟩ | ⟨r,hr,pfx,suffix,he,hpfx,hy,hreturn,hpivot⟩
  · refine Or.inl ⟨?_,hk⟩
    by_contra! he
    have hlen : 0+h.reverse.length ≤ B := by simp only [List.length_reverse]; omega
    have henv := report.wordArrival_earlyEnvelope origin B hface j 0
      h.reverse x y hlen hx (LiveFlightTape.wordArrival report htape)
    exact (TurnProtectedTape.final_query_exclusion report hgeom hlink hC safe).1
      (hmarked y.1 henv.1 hk hne)
  · exact Or.inr ⟨r,hr,pfx,suffix,he,hpfx,
      report.turn_revisit_source_clock_ge origin B R C hface j x y pfx r hRC hx hpfx hreturn hy,
      LiveFlightTape.transverse report htape hpos r hr,hpivot⟩

/-- Before the fixed early clock any live query is in its starting
box. Thus a disclosed-site query outside the recorded prior set
of that box is necessarily late. -/
theorem uncoveredOldQuery_is_late
    (origin : I → Site d) (B R : ℕ) (hR : R ≤ B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (x y : FlightVelocity width) (w : List (Port d))
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hy : report.exteriorLinks.wordArrival w x = some y)
    (known : Finset (Site d)) (prior : Finset (FlightVelocity width)) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    (∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior, physical u.1 = physical a) →
    physical y.1 ∈ known →
    (¬∃ u ∈ prior, physical u.1 = physical y.1) → R < w.length := by
  intro physical hprior hknown hmissing
  by_contra! hw
  have henv := report.wordArrival_earlyEnvelope origin B hface j 0 w x y (by omega) hx hy
  exact hmissing (hprior y.1 henv.1 hknown)

end LorentzMirror.Retention.ClippedUnionExterior
