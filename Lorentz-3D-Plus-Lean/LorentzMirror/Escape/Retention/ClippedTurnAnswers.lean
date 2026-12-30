import LorentzMirror.Escape.Retention.ClippedTurnSource
import LorentzMirror.Escape.Retention.ClippedComparisonReplay

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The full observed physical answer pins in chronological order. -/
noncomputable def clippedDecisionAnswers (physical : (Σ j, ClippedGrid (width j)) → Site d) :
    List (Port d) → FlightVelocity width → List (ProbeAnswer d)
  | [], _ => []
  | b::w, x => ((physical x.1,x.2.opposite),b) ::
      (report.straightNext (x.1,b)).elim [] (clippedDecisionAnswers physical w)

theorem clippedDecisionAnswers_append (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (u v : List (Port d)) (x : FlightVelocity width) :
    report.clippedDecisionAnswers physical (u++v) x =
      report.clippedDecisionAnswers physical u x ++
        (report.exteriorLinks.wordArrival u x).elim [] (report.clippedDecisionAnswers physical v) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih =>
      cases hm : report.exteriorLinks.move (x.1,b) with
      | none => simp [clippedDecisionAnswers,wordArrival,straightNext,hm]
      | some a =>
          simp only [List.cons_append,wordArrival,clippedDecisionAnswers,straightNext,hm,
            Option.map_some,Option.bind_some,Option.elim_some,ih]

/-- The stopped physical posterior uses exactly the chronological
pin tape, stored in reverse order. -/
theorem comparisonReplay_answers_eq (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (x : FlightVelocity width) (h : List (Port d)) :
    (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h).1.reverse =
      report.clippedDecisionAnswers physical h.reverse x := by
  induction h with
  | nil => rfl
  | cons b h ih =>
      let r := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h
      have ha : r.2.map (fun a => (a.1,a.2.opposite)) = report.exteriorLinks.wordArrival h.reverse x :=
        (report.comparisonReplay_eq_wordVisits physical x h).1
      cases hr : r.2 with
      | none =>
          have hdead : report.exteriorLinks.wordArrival h.reverse x = none := by
            simpa only [hr,Option.map_none] using ha.symm
          have he : physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) (b::h) = r := by
            unfold physicalProbeReplay
            change r.2.elim r _ = _
            rw [hr]
            rfl
          simpa only [he,List.reverse_cons,report.clippedDecisionAnswers_append,hdead,Option.elim_none,List.append_nil]
            using ih
      | some a =>
          have hlive : report.exteriorLinks.wordArrival h.reverse x = some (a.1,a.2.opposite) := by
            simpa only [hr,Option.map_some] using ha.symm
          have he : physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) (b::h) =
              ((((physical a.1,a.2),b)::r.1),report.exteriorLinks.move (a.1,b)) := by
            unfold physicalProbeReplay
            change r.2.elim r _ = _
            rw [hr]
            rfl
          simp [he,List.reverse_cons,report.clippedDecisionAnswers_append,hlive,
            clippedDecisionAnswers,show r.1.reverse = _ from ih]
          cases report.straightNext (a.1,b) <;> rfl

private theorem straightWord_all_straight_answers (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (x y : FlightVelocity width) (n : ℕ) (w : List (Port d))
    (h : report.straightWord x n = some (w,y)) :
    ∀ q ∈ report.clippedDecisionAnswers physical w x, q.2 = q.1.2.opposite := by
  induction n generalizing x w with
  | zero =>
      have he : ([],x) = (w,y) := Option.some.inj h
      have hw : [] = w := congrArg Prod.fst he
      subst w
      simp [clippedDecisionAnswers]
  | succ n ih =>
      simp only [straightWord] at h
      cases hs : report.straightNext x with
      | none => simp [hs] at h
      | some next =>
          cases hw : report.straightWord next n with
          | none => simp [hs,hw] at h
          | some z =>
              rcases z with ⟨u,v⟩
              simp only [hs,hw,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              intro q hq
              simp only [clippedDecisionAnswers,Prod.mk.eta,hs,Option.elim_some,List.mem_cons] at hq
              rcases hq with rfl | hq
              · simp
              · exact ih _ _ hw q hq

/-- Every observed nonstraight pin of the actual comparison
is a completed flight in the chronological tape. Thus its later
repeat can be charged to the paid departure of that specific turn. -/
theorem LiveFlightTape.nonstraight_answer_from_turn
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    {x w complete trailing y} (h : report.LiveFlightTape x w complete trailing y)
    (q : ProbeAnswer d) (hq : q ∈ report.clippedDecisionAnswers physical w x)
    (hne : q.2 ≠ q.1.2.opposite) :
    ∃ r ∈ complete, q = ((physical r.arrival.1,r.arrival.2.opposite),r.departure) := by
  induction h with
  | straight hw =>
      exact (hne (report.straightWord_all_straight_answers physical _ _ _ _ hw q hq)).elim
  | @turn x w r next complete trailing y hr hm ht ih =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hr
      have hs : report.straightNext (r.arrival.1,r.departure) = some (next.1,next.2.opposite) := by
        simp [straightNext,hm]
      rw [he,report.clippedDecisionAnswers_append,report.straightWord_wordArrival _ _ _ _ hu] at hq
      simp only [Option.elim_some,clippedDecisionAnswers,hs,List.mem_append,List.mem_cons] at hq
      rcases hq with hstraight | hturn | htail
      · exact (hne (report.straightWord_all_straight_answers physical _ _ _ _ hu q hstraight)).elim
      · exact ⟨r,List.mem_cons_self ..,hturn⟩
      · obtain ⟨s,hs,he⟩ := ih htail
        exact ⟨s,List.mem_cons_of_mem _ hs,he⟩


/-- The stronger tape is a transcript of the actual live parser,
with the same completed turns. -/
theorem TurnProtectedTape.live {C rows sites pending x w y complete F}
    (h : report.TurnProtectedTape C rows sites pending x w y complete F) :
    ∃ trailing, report.LiveFlightTape x w complete trailing y := by
  induction h with
  | straight hw _ _ _ => exact ⟨_,.straight hw⟩
  | turn hp hm _ _ _ ih =>
      obtain ⟨n,ht⟩ := ih
      exact ⟨n,.turn hp hm ht⟩

/-- At a protected prefix, the comparison's unsafe pin is either
a previously disclosed nonblank site or a repeat of an actual
paid turn. In the latter case the returned source is the live
clock at that earlier transverse departure. -/
theorem TurnProtectedTape.unsafe_pin_source
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (hphysical : Function.Injective physical)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    {C rows sites pending x h y complete F} (hC : ∀ j i, C+1 ≤ width j i)
    (safe : report.TurnProtectedTape C rows sites pending x h.reverse y complete F)
    (known : Finset (Site d)) (record : known → Matching d)
    (hu : unsafeProbeSite known record
      (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h).1 (physical y.1)) :
    (∃ hk : physical y.1 ∈ known, record ⟨physical y.1,hk⟩ ≠ Matching.straight d) ∨
    ∃ r ∈ complete, ∃ pfx suffix,
      h.reverse = pfx++r.departure::suffix ∧
      report.exteriorLinks.wordArrival pfx x = some r.arrival ∧ y.1 = r.arrival.1 ∧
      (∃ n < C, report.flightTrace (r.arrival.1,r.departure) (n+1) = some y) ∧
      report.transversePivot r.arrival.1 := by
  rcases hu with hold | ⟨q,hq,he,hne⟩
  · exact Or.inl hold
  · have hq' : q ∈ (physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h).1.reverse := by
      simpa using hq
    rw [report.comparisonReplay_answers_eq] at hq'
    obtain ⟨trailing,htape⟩ := TurnProtectedTape.live report safe
    obtain ⟨r,hr,hrq⟩ := LiveFlightTape.nonstraight_answer_from_turn report physical htape q hq' hne
    have hy : y.1 = r.arrival.1 := hphysical ((congrArg (fun a : ProbeAnswer d => a.1.1) hrq).symm.trans he).symm
    obtain ⟨pfx,suffix,hword,harrival,hreturn,hpivot⟩ :=
      TurnProtectedTape.turn_revisit_source report hgeom hlink hC safe r hr hy
    exact Or.inr ⟨r,hr,pfx,suffix,hword,harrival,hy,hreturn,hpivot⟩

end LorentzMirror.Retention.ClippedUnionExterior
