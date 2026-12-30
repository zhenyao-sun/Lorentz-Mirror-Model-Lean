import LorentzMirror.Escape.Retention.ClippedStoppedRepeat
import LorentzMirror.Escape.Retention.PhysicalProbeComparison

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem wordVisits_append_of_dead (pfx suffix : List (Port d)) (x : FlightVelocity width)
    (h : report.exteriorLinks.wordArrival pfx x = none) :
    report.wordVisits (pfx++suffix) x = report.wordVisits pfx x := by
  induction pfx generalizing x with
  | nil => simp [wordArrival] at h
  | cons a w ih =>
      cases hm : report.exteriorLinks.move (x.1,a) with
      | none =>
          have he : report.straightNext (x.1,a) = none := by simp [straightNext,hm]
          simp [wordVisits,he]
      | some z =>
          simp only [wordArrival,hm,Option.bind_some] at h
          have he : report.straightNext (x.1,a) = some (z.1,z.2.opposite) := by simp [straightNext,hm]
          simp only [List.cons_append,wordVisits,he,Option.elim_some,ih _ h]

/-- The physical comparison's newest-first replay has exactly the
sites of the chronological clipped visits and the same live arrival.
This equality also covers a killed replay and its last query. -/
theorem comparisonReplay_eq_wordVisits (physical : (Σ j, ClippedGrid (width j)) → Site d)
    (x : FlightVelocity width) (h : List (Port d)) :
    let replay := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h
    replay.2.map (fun a => (a.1,a.2.opposite)) = report.exteriorLinks.wordArrival h.reverse x ∧
      replay.1.reverse.map (fun ans => ans.1.1) = (report.wordVisits h.reverse x).map (physical ∘ Prod.fst) := by
  induction h with
  | nil => simp [physicalProbeReplay,wordArrival,wordVisits]
  | cons b h ih =>
      let r := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h
      have harr : r.2.map (fun a => (a.1,a.2.opposite)) = report.exteriorLinks.wordArrival h.reverse x := ih.1
      have hsites : r.1.reverse.map (fun ans => ans.1.1) =
        (report.wordVisits h.reverse x).map (physical ∘ Prod.fst) := ih.2
      let r' := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) (b::h)
      change r'.2.map (fun a => (a.1,a.2.opposite)) = report.exteriorLinks.wordArrival (b::h).reverse x ∧
        r'.1.reverse.map (fun ans => ans.1.1) =
          (report.wordVisits (b::h).reverse x).map (physical ∘ Prod.fst)
      simp only [List.reverse_cons]
      cases hr : r.2 with
      | none =>
          have hdead : report.exteriorLinks.wordArrival h.reverse x = none := by
            simpa only [hr,Option.map_none] using harr.symm
          have he : r' = r := by
            change r.2.elim r (fun a =>
              ((((physical a.1,a.2),b)::r.1),report.exteriorLinks.move (a.1,b))) = r
            rw [hr]
            rfl
          rw [he,report.wordArrival_append_tape,hdead,hr,report.wordVisits_append_of_dead _ _ _ hdead]
          exact ⟨rfl,hsites⟩
      | some a =>
          have hlive : report.exteriorLinks.wordArrival h.reverse x = some (a.1,a.2.opposite) := by
            simpa only [hr,Option.map_some] using harr.symm
          have he : r' = ((((physical a.1,a.2),b)::r.1),report.exteriorLinks.move (a.1,b)) := by
            change r.2.elim r (fun c =>
              ((((physical c.1,c.2),b)::r.1),report.exteriorLinks.move (c.1,b))) = _
            rw [hr]
            rfl
          rw [he,report.wordArrival_append_tape,hlive,report.wordVisits_append _ _ _ _ hlive]
          refine ⟨?_,?_⟩
          · cases hm : report.exteriorLinks.move (a.1,b) <;> simp [wordArrival,hm]
          · simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,wordVisits_singleton,
              Function.comp_apply,Prod.fst]
            rw [hsites]

/-- Each actual frozen-to-fresh repeat charge is paid by a distinct
new unit of the chronological visit count, including the last
decision if its departure kills immediately. -/
theorem comparisonRepeatCost_le_visit_increment
    (physical : (Σ j, ClippedGrid (width j)) → Site d) (hphysical : Function.Injective physical)
    {p : ℝ} (hp : 0 ≤ p) (x : FlightVelocity width)
    (known : Finset (Site d)) (record : known → Matching d)
    (prior : Finset (FlightVelocity width))
    (h : List (Port d)) (b : Port d)
    (hknown : ∀ a, (physicalProbeReplay report.exteriorLinks physical
      (some (x.1,x.2.opposite)) h).2 = some a → physical a.1 ∈ known →
      ∃ u ∈ prior, physical u.1 = physical a.1) :
    physicalProbeRepeatCost report.exteriorLinks physical p (some (x.1,x.2.opposite)) known record h ≤
      p*((repeatVisitCount prior (report.wordVisits (b::h).reverse x) -
        repeatVisitCount prior (report.wordVisits h.reverse x) : ℕ) : ℝ) := by
  let replay := physicalProbeReplay report.exteriorLinks physical (some (x.1,x.2.opposite)) h
  have hreplay := report.comparisonReplay_eq_wordVisits physical x h
  change replay.2.map (fun a => (a.1,a.2.opposite)) = _ ∧ _ at hreplay
  unfold physicalProbeRepeatCost
  change replay.2.elim _ _ ≤ _
  cases hr : replay.2 with
  | none => simp only [Option.elim_none]; positivity
  | some a =>
      simp only [Option.elim_some]
      split
      · rename_i ht
        have harr : report.exteriorLinks.wordArrival h.reverse x = some (a.1,a.2.opposite) := by
          simpa only [hr,Option.map_some] using hreplay.1.symm
        have hm : ∃ u ∈ (report.wordVisits h.reverse x).toFinset ∪ prior,
            u.1 = (a.1 : Σ j, ClippedGrid (width j)) := by
          rcases ht.2 with hk | ⟨q,hq,he⟩
          · obtain ⟨u,hu,huv⟩ := hknown _ hr hk
            exact ⟨u,Finset.mem_union_right _ hu,hphysical huv⟩
          · have hq' : q.1.1 ∈ replay.1.reverse.map (fun ans => ans.1.1) :=
              List.mem_map.mpr ⟨q,by simpa using hq,rfl⟩
            rw [hreplay.2] at hq'
            obtain ⟨u,hu,hux⟩ := List.mem_map.mp hq'
            exact ⟨u,Finset.mem_union_left _ (List.mem_toFinset.mpr hu),hphysical (hux.trans he)⟩
        rw [List.reverse_cons,report.wordVisits_append _ _ _ _ harr,wordVisits_singleton,
          repeatVisitCount_append]
        simp only [repeatVisitCount,if_pos hm,Nat.add_zero,Nat.add_sub_cancel_left,Nat.cast_one,mul_one,le_refl]
      · positivity


/-- Appending one physical answer adds at most one repeat query
to the chronological count, whether the probe lives or dies. -/
theorem comparisonVisitCount_increment_le (x : FlightVelocity width)
    (prior : Finset (FlightVelocity width)) (h : List (Port d)) (b : Port d) :
    repeatVisitCount prior (report.wordVisits h.reverse x) ≤
      repeatVisitCount prior (report.wordVisits (b::h).reverse x) ∧
    repeatVisitCount prior (report.wordVisits (b::h).reverse x) ≤
      repeatVisitCount prior (report.wordVisits h.reverse x)+1 := by
  rw [List.reverse_cons]
  cases ha : report.exteriorLinks.wordArrival h.reverse x with
  | none =>
      rw [report.wordVisits_append_of_dead _ _ _ ha]
      omega
  | some a =>
      rw [report.wordVisits_append _ _ _ _ ha,wordVisits_singleton,repeatVisitCount_append]
      simp only [repeatVisitCount]
      split <;> omega

end LorentzMirror.Retention.ClippedUnionExterior
