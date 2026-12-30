import LorentzMirror.Escape.Retention.ClippedChronologicalVisits

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The row guard evaluated on the parsed real prefix. The prior
window rows are passed in at the first flight; thereafter the tape
retires the actual capped two-row stock after each flight. -/
inductive GuardedVisitTape (C : ℕ) : Finset (ClippedProbeRow (d := d) width) →
    FlightVelocity width → List (Port d) → ℕ → Prop
  | straight {rows x w y} :
      report.straightWord x w.length = some (w,y) →
      w.length ≤ C → Disjoint (report.flightRowStock C x) rows →
      GuardedVisitTape C rows x w 1
  | turn {rows x w r next F} :
      report.parseFirstFlight x w = some r →
      report.exteriorLinks.move (r.arrival.1,r.departure) = some next →
      r.straightLength+1 ≤ C → Disjoint (report.flightRowStock C x) rows →
      GuardedVisitTape C (rows ∪ report.flightRowStock C x) (next.1,next.2.opposite) r.suffix F →
      GuardedVisitTape C rows x w (F+1)

private theorem straightWord_visits_ofFn (x y : FlightVelocity width) (n : ℕ)
    (u : List (Port d)) (h : report.straightWord x n = some (u,y)) :
    ∃ q : Fin n → FlightVelocity width,
      (∀ j, report.flightTrace x j.val = some (q j)) ∧ report.wordVisits u x = List.ofFn q := by
  obtain ⟨q,hq,he⟩ := report.straightWord_visits x y n u h
  rw [List.ofFn_succ_last] at he
  have he' := congrArg List.dropLast he
  simp only [List.dropLast_append_cons,List.dropLast_singleton,List.append_nil] at he'
  exact ⟨q ∘ Fin.castSucc,fun j => hq j.castSucc,he'⟩

/-- Exact chronology and a uniform pathwise count on any stopped
prefix that passes the actual row guard. Each safe flight costs
at most twice the sum of prior and newly retired canonical rows. -/
theorem GuardedVisitTape.repeatVisitCount_le
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C : ℕ) (hC : ∀ j i, C ≤ width j i)
    {rows : Finset (ClippedProbeRow (d := d) width)} {x : FlightVelocity width}
    {w : List (Port d)} {F : ℕ} (h : report.GuardedVisitTape C rows x w F)
    (prior : Finset (FlightVelocity width))
    (hold : ∀ u ∈ prior, ClippedProbeRow.canonicalOfPort u ∈ rows) :
    repeatVisitCount prior (report.wordVisits w x) ≤ 2*F*(rows.card+2*F) := by
  induction h generalizing prior with
  | @straight rows x w y hw hcap hguard =>
      obtain ⟨q,hq,he⟩ := report.straightWord_visits_ofFn x y w.length w hw
      rw [he,repeatVisitCount_ofFn]
      simpa using report.flightTrace_repeat_queries_card_le hgeom hlink C hC x hcap q hq prior rows hold hguard
  | @turn rows x w r next F hp hm hcap hguard ht ih =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hp
      obtain ⟨q,hq,hqs⟩ := report.straightWord_visits x r.arrival r.straightLength u hu
      have hs : report.straightNext (r.arrival.1,r.departure) = some (next.1,next.2.opposite) := by
        simp [straightNext,hm]
      have hprefix : report.exteriorLinks.wordArrival (u++[r.departure]) x =
          some (next.1,next.2.opposite) := by
        rw [report.wordArrival_append_tape,report.straightWord_wordArrival _ _ _ _ hu]
        simp [wordArrival,hm]
      have hvisits : report.wordVisits (u++[r.departure]) x = List.ofFn q := by
        rw [report.wordVisits_append _ _ _ _ (report.straightWord_wordArrival _ _ _ _ hu)]
        simpa only [wordVisits_singleton] using hqs
      rw [he,show u++r.departure::r.suffix = (u++[r.departure])++r.suffix by simp,
        report.wordVisits_append _ _ _ _ hprefix,repeatVisitCount_append,hvisits]
      have hcurrent := report.flightTrace_repeat_queries_card_le hgeom hlink C hC x hcap q hq prior rows hold hguard
      rw [← repeatVisitCount_ofFn] at hcurrent
      have hmore (a : FlightVelocity width) (ha : a ∈ (List.ofFn q).toFinset ∪ prior) :
          ClippedProbeRow.canonicalOfPort a ∈ rows ∪ report.flightRowStock C x := by
        rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
          exact Finset.mem_union_right _ (report.canonicalOfPort_mem_flightRowStock C x _ _
            (j.isLt.trans_le hcap) (hq j))
        · exact Finset.mem_union_left _ (hold a ha)
      have htotal := ih _ hmore
      have hstock : (rows ∪ report.flightRowStock C x).card ≤ rows.card+2 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (report.flightRowStock_card_le C hC x) _)
      calc
        _ ≤ 2*(rows.card+2) + 2*F*((rows ∪ report.flightRowStock C x).card+2*F) :=
          Nat.add_le_add hcurrent htotal
        _ ≤ 2*(rows.card+2) + 2*F*(rows.card+2+2*F) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hstock _)) _
        _ ≤ _ := by nlinarith

end LorentzMirror.Retention.ClippedUnionExterior
