import LorentzMirror.Escape.Retention.ClippedRecordFault
import LorentzMirror.Escape.Retention.ClippedPriorProbeRows

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Listing all canonical rows through a site excludes every
query there in a guarded short flight, irrespective of its axis. -/
theorem flightTrace_avoids_listed_sites (C : ℕ) (start next : FlightVelocity width)
    (n : ℕ) (hn : n < C) (htrace : report.flightTrace start n = some next)
    (sites : Finset (Σ j, ClippedGrid (width j)))
    (hguard : Disjoint (report.flightRowStock C start) (markedCanonicalRows sites)) :
    next.1 ∉ sites := by
  intro hx
  exact Finset.disjoint_left.mp hguard
    (report.canonicalOfPort_mem_flightRowStock C start next n hn htrace)
    (canonicalOfPort_mem_markedCanonicalRows sites next hx)

/-- The actual parsed tape carries the protection of old full marks
and all transverse turn sites except the one that began the current
flight. That one is paid at its own transverse pivot if revisited.
The optional site is retired on the next completed flight. -/
inductive TurnProtectedTape (C : ℕ) :
    Finset (ClippedProbeRow (d := d) width) →
    Finset (Σ j, ClippedGrid (width j)) → Option (FlightVelocity width) →
    FlightVelocity width → List (Port d) → FlightVelocity width → List (FirstFlightReport width) → ℕ → Prop
  | straight {rows sites pivot x w y} :
      report.straightWord x w.length = some (w,y) →
      w.length < C →
      Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites) →
      (∀ dep ∈ pivot, report.straightNext dep = some x) →
      TurnProtectedTape C rows sites pivot x w y [] 1
  | turn {rows sites pivot x w r next y complete F} :
      report.parseFirstFlight x w = some r →
      report.exteriorLinks.move (r.arrival.1,r.departure) = some next →
      r.straightLength+1 ≤ C →
      Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites) →
      TurnProtectedTape C (rows ∪ report.flightRowStock C x)
        (pivot.elim sites (fun dep => insert dep.1 sites)) (some (r.arrival.1,r.departure))
        (next.1,next.2.opposite) r.suffix y complete F →
      TurnProtectedTape C rows sites pivot x w y (r::complete) (F+1)

/-- The covered old/turn site lists only strengthen the exact
retired-row guard used to count all chronological repeat queries. -/
theorem TurnProtectedTape.guarded {C rows sites pivot x w y complete F}
    (h : report.TurnProtectedTape C rows sites pivot x w y complete F) :
    report.GuardedVisitTape C rows x w F := by
  induction h with
  | straight hw hc hs _ =>
      exact .straight hw hc.le (hs.mono_right Finset.subset_union_left)
  | turn hp hm hc hs _ ih =>
      exact .turn hp hm hc (hs.mono_right Finset.subset_union_left) ih

/-- If a protected live current query repeats a preceding turn,
that turn was the very departure which began its flight. The
record lists the physical pre-hop departure, so this remaining
possibility is charged at the actual transverse exterior pivot. -/
theorem TurnProtectedTape.final_query_exclusion
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    {C rows sites pivot x w y complete F} (hC : ∀ j i, C+1 ≤ width j i)
    (h : report.TurnProtectedTape C rows sites pivot x w y complete F) :
    y.1 ∉ sites ∧
      (∀ dep ∈ pivot, y.1 = dep.1 → report.transversePivot y.1) ∧
      (∀ r ∈ complete, y.1 = r.arrival.1 → report.transversePivot y.1) := by
  induction h with
  | @straight rows sites pivot x w y hw hc hguard hnext =>
      have ht := report.straightWord_trace x w.length
      rw [hw,Option.map_some] at ht
      have hs := report.flightTrace_avoids_listed_sites C x y w.length hc ht.symm sites
        (hguard.mono_right Finset.subset_union_right)
      refine ⟨hs,?_,by simp⟩
      intro dep hdep he
      have hstep : report.flightTrace dep 1 = some x := by
        unfold flightTrace
        simpa using hnext dep hdep
      have hall : report.flightTrace dep (1+w.length) = some y := by
        rw [report.flightTrace_add,hstep,Option.bind_some,← ht]
      exact he ▸ report.flightTrace_return_to_start_pivot hgeom hlink (C+1) hC dep y
        (1+w.length) (by omega) (by omega) hall he.symm
  | @turn rows sites pivot x w r next y complete F hr hm hc hguard htail ih =>
      obtain ⟨hused,hpivot,hturns⟩ := ih
      have hsubset : sites ⊆ pivot.elim sites (fun dep => insert dep.1 sites) := by
        cases pivot with
        | none => exact Finset.Subset.rfl
        | some dep => exact Finset.subset_insert _ _
      refine ⟨fun h => hused (hsubset h),?_,?_⟩
      · intro dep hdep hy
        cases pivot with
        | none => simp at hdep
        | some dep' =>
            have hsame : dep' = dep := by simpa using hdep
            subst dep'
            exact (hused (Finset.mem_insert.mpr (Or.inl hy))).elim
      · intro r' hr' he
        rcases List.mem_cons.mp hr' with h | h
        · subst r'
          exact hpivot (r.arrival.1,r.departure) (by simp) he
        · exact hturns r' h he



/-- Once the next turn has been observed, the preceding turn site
is retired and cannot be the live terminal query of a protected tape. -/
theorem TurnProtectedTape.pending_site_retired
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    {C rows sites pivot x w y complete F} (hC : ∀ j i, C+1 ≤ width j i)
    (h : report.TurnProtectedTape C rows sites pivot x w y complete F)
    (hturn : complete ≠ []) (dep : FlightVelocity width) (hdep : dep ∈ pivot) :
    y.1 ≠ dep.1 := by
  cases h with
  | straight => exact (hturn rfl).elim
  | turn hp hm hc hg tail =>
      have hno := (TurnProtectedTape.final_query_exclusion report hgeom hlink hC tail).1
      intro hy
      cases pivot with
      | none => simp at hdep
      | some dep' =>
          have he : dep' = dep := by simpa using hdep
          subst dep'
          exact hno (Finset.mem_insert.mpr (Or.inl hy))

/-- The stronger protection introduces no new kind of fault:
a failed guard is still a physical row collision or a capped
flight, now with all old turn sites' rows included. -/
inductive ProtectedTapeFault (C : ℕ) :
    Finset (ClippedProbeRow (d := d) width) → Finset (Σ j, ClippedGrid (width j)) →
    Option (FlightVelocity width) → FlightVelocity width → List (Port d) → Prop
  | row {rows sites pivot x w} :
      ((report.flightRowStock C x) ∩ (rows ∪ markedCanonicalRows sites)).Nonempty →
      ProtectedTapeFault C rows sites pivot x w
  | trailing {rows sites pivot x w y} :
      report.straightWord x w.length = some (w,y) → C ≤ w.length →
      ProtectedTapeFault C rows sites pivot x w
  | long {rows sites pivot x w r} : report.parseFirstFlight x w = some r →
      C ≤ r.straightLength → ProtectedTapeFault C rows sites pivot x w
  | later {rows sites pivot x w r next} : report.parseFirstFlight x w = some r →
      report.exteriorLinks.move (r.arrival.1,r.departure) = some next →
      ProtectedTapeFault C (rows ∪ report.flightRowStock C x)
        (pivot.elim sites (fun dep => insert dep.1 sites)) (some (r.arrival.1,r.departure))
        (next.1,next.2.opposite) r.suffix →
      ProtectedTapeFault C rows sites pivot x w

theorem LiveFlightTape.protected_or_fault (C : ℕ) {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y)
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j)))
    (pivot : Option (FlightVelocity width)) (hpivot : ∀ dep ∈ pivot, report.straightNext dep = some x) :
    report.TurnProtectedTape C rows sites pivot x w y complete (complete.length+1) ∨
      report.ProtectedTapeFault C rows sites pivot x w := by
  induction h generalizing rows sites pivot with
  | @straight x w y hw =>
      by_cases hs : Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites)
      · by_cases hc : w.length < C
        · exact Or.inl (.straight hw hc hs hpivot)
        · exact Or.inr (.trailing hw (by omega))
      · exact Or.inr (.row (Finset.not_disjoint_iff_nonempty_inter.mp hs))
  | @turn x w r next complete trailing y hr hm ht ih =>
      by_cases hs : Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites)
      · by_cases hc : r.straightLength+1 ≤ C
        · have hp : ∀ dep ∈ (some (r.arrival.1,r.departure) : Option (FlightVelocity width)),
              report.straightNext dep = some (next.1,next.2.opposite) := by
            intro dep he
            have he' : (r.arrival.1,r.departure) = dep := by simpa using he
            rw [← he']
            simp [straightNext,hm]
          rcases ih (rows ∪ report.flightRowStock C x)
            (pivot.elim sites (fun dep => insert dep.1 sites)) _ hp with h | h
          · exact Or.inl (.turn hr hm hc hs h)
          · exact Or.inr (.later hr hm h)
        · exact Or.inr (.long hr (by omega))
      · exact Or.inr (.row (Finset.not_disjoint_iff_nonempty_inter.mp hs))

end LorentzMirror.Retention.ClippedUnionExterior
