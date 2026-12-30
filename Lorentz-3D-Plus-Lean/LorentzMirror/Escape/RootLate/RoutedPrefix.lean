import LorentzMirror.Escape.RootLate.DepartureDiscrepancy

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {ι : Type*}

/-- A candidate history specifies the outgoing ports, hence also the
sequence of arrivals and the exact observations made along the route. -/
def routeRecord (site : ι → Site d) (L : ExteriorLinks ι d) (b : Port d) :
    Option ((ι × Port d) × DepartureCylinder d) →
      Option ((ι × Port d) × DepartureCylinder d)
  | none => none
  | some (x,C) =>
    (L.move (x.1,b)).map (fun y => (y,C.observe (site x.1) (departureReport x.2 b)))

def routedHistory (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (h : List (Port d)) :
    Option ((ι × Port d) × DepartureCylinder d) :=
  h.foldl (fun record b => routeRecord site L b record) (some (start,C))

noncomputable def frozenDeparture (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ)
    (h : List (Port d)) (b : Port d) : ℝ :=
  match routedHistory site L start C h with
  | none => 0
  | some (x,R) =>
    if L.move (x.1,b) = none then 0 else departureInRecord R p (site x.1) x.2 b

/-- The comparison draws a fresh departure at every visit. Routing is
identical, including the killing arms. -/
noncomputable def iidDeparture (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ)
    (h : List (Port d)) (b : Port d) : ℝ :=
  match routedHistory site L start C h with
  | none => 0
  | some (x,_) => if L.move (x.1,b) = none then 0 else freshScatter p x.2 b

/-- Operational execution in one fixed matching field. Once a route is
killed or an asserted port disagrees with the matching, the history fails. -/
def execute (site : ι → Site d) (L : ExteriorLinks ι d) (η : MarkedEnvironment d)
    (x : ι × Port d) : List (Port d) → Option (ι × Port d)
  | [] => some x
  | b :: tail =>
    if (η (site x.1)).2 x.2 = b then
      (L.move (x.1,b)).bind (fun y => execute site L η y tail)
    else none

private theorem execute_append (site : ι → Site d) (L : ExteriorLinks ι d)
    (η : MarkedEnvironment d) (x : ι × Port d) (h k : List (Port d)) :
    execute site L η x (h ++ k) =
      (execute site L η x h).bind (fun y => execute site L η y k) := by
  induction h generalizing x with
  | nil => rfl
  | cons b h ih =>
    simp only [List.cons_append, execute]
    split
    · cases he : L.move (x.1,b) with
      | none => rfl
      | some y => exact ih y
    · rfl

/-- A cylinder contains exactly the environments for which all recorded
departures occur, even when the route revisits a site. -/
theorem routedHistory_event (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (h : List (Port d)) (y : ι × Port d)
    (η : MarkedEnvironment d) :
    (η ∈ C.event ∧ execute site L η start h = some y) ↔
      ∃ R, routedHistory site L start C h = some (y,R) ∧ η ∈ R.event := by
  induction h using List.reverseRecOn generalizing y with
  | nil =>
    simp [routedHistory,execute,and_comm]
  | append_singleton h b ih =>
    rw [execute_append]
    unfold routedHistory at ⊢
    rw [List.foldl_append]
    change (_ ∧ _) ↔ ∃ R, routeRecord site L b (routedHistory site L start C h) =
      some (y,R) ∧ η ∈ R.event
    cases he : routedHistory site L start C h with
    | none =>
      constructor
      · rintro ⟨hc,hx⟩
        cases hr : execute site L η start h with
        | none => simp [hr] at hx
        | some z =>
          obtain ⟨R,hR,_⟩ := (ih z).mp ⟨hc,hr⟩
          simp [he] at hR
      · simp [routeRecord]
    | some q =>
      obtain ⟨z,R⟩ := q
      have hprev : η ∈ C.event ∧ execute site L η start h = some z ↔ η ∈ R.event := by
        rw [ih z]
        simp [he]
      have hexec (hc : η ∈ C.event) (w : ι × Port d)
          (hw : execute site L η start h = some w) : w = z := by
        obtain ⟨S,hS,_⟩ := (ih w).mp ⟨hc,hw⟩
        rw [he,Option.some.injEq,Prod.mk.injEq] at hS
        exact hS.1.symm
      constructor
      · rintro ⟨hc,hx⟩
        cases hr : execute site L η start h with
        | none => simp [hr] at hx
        | some w =>
          have hr' : execute site L η start h = some z := by
            rwa [hexec hc _ hr] at hr
          rw [hr'] at hx
          change execute site L η z [b] = some y at hx
          simp only [execute] at hx
          split at hx
          next hb =>
            cases hm : L.move (z.1,b) with
            | none => simp [hm] at hx
            | some v =>
              have hy : v = y := by simpa [hm] using hx
              subst v
              exact ⟨R.observe (site z.1) (departureReport z.2 b),by simp [routeRecord,hm],
                by rw [DepartureCylinder.observe_event]; exact ⟨hprev.mp ⟨hc,hr'⟩,hb⟩⟩
          next _ => simp at hx
      · rintro ⟨S,hS,hη⟩
        cases hm : L.move (z.1,b) with
        | none => simp [routeRecord,hm] at hS
        | some v =>
          simp [routeRecord,hm] at hS
          obtain ⟨rfl,rfl⟩ := hS
          rw [DepartureCylinder.observe_event] at hη
          obtain ⟨hc,hx⟩ := hprev.mpr hη.1
          have hb : (η (site z.1)).2 z.2 = b := hη.2
          exact ⟨hc,by simp [hx,execute,hb,hm]⟩

/-- The unnormalized mass of a whole live prefix includes the initial
successful seed cylinder. -/
noncomputable def routedMass (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (h : List (Port d)) : ℝ :=
  match routedHistory site L start C h with
  | none => 0
  | some (_,R) => R.mass p

theorem routedMass_append (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (h : List (Port d)) (b : Port d) :
    routedMass site L start C p (h ++ [b]) =
      routedMass site L start C p h * frozenDeparture site L start C p h b := by
  have he : routedHistory site L start C (h ++ [b]) =
      routeRecord site L b (routedHistory site L start C h) := by
    simp [routedHistory,List.foldl_append]
  simp only [routedMass,frozenDeparture,he]
  cases hr : routedHistory site L start C h with
  | none => simp [routeRecord]
  | some q =>
    obtain ⟨x,R⟩ := q
    cases hm : L.move (x.1,b) with
    | none => simp [routeRecord,hm]
    | some y => simp [routeRecord,hm,DepartureCylinder.mass_observe,departureInRecord]

end LorentzMirror.Escape.RootLate
