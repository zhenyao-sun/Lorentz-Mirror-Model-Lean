import LorentzMirror.Escape.Retention.ClippedPaidFlightEncoding
import LorentzMirror.Escape.Retention.ClippedTurnSiteGuard
import LorentzMirror.Escape.Retention.PlaneProbeStraightBudget

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem straightWord_count_append (x y : FlightVelocity width) (n : ℕ)
    (u v : List (Port d)) (hu : report.straightWord x n = some (u,y)) :
    report.exteriorLinks.wordTurnCount (u++v) x =
      report.exteriorLinks.wordTurnCount v y := by
  induction n generalizing x u y with
  | zero =>
      have h : ([],x) = (u,y) := Option.some.inj hu
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl
  | succ n ih =>
      simp only [straightWord,straightNext] at hu
      cases hm : report.exteriorLinks.move x with
      | none => simp [hm] at hu
      | some next =>
          cases ht : report.straightWord (next.1,next.2.opposite) n with
          | none => simp [hm,ht] at hu
          | some tail =>
              rcases tail with ⟨w,z⟩
              simp only [hm,ht,Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at hu
              obtain ⟨rfl,rfl⟩ := hu
              have heq : ¬(x.2.1 ≠ x.2.1) := not_not_intro rfl
              simpa only [List.cons_append,wordTurnCount,hm,Option.elim_some,if_neg heq,zero_add] using
                ih _ _ _ ht

/-- The live parsed record counts exactly the number of
physical transverse decisions in the same timed departure word. -/
theorem LiveFlightTape.wordTurnCount_eq {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y)
    (htrans : ∀ r ∈ complete, r.departure.1 ≠ r.arrival.2.1) :
    report.exteriorLinks.wordTurnCount w x = complete.length := by
  induction h with
  | @straight x w y hw =>
      simpa [wordTurnCount] using report.straightWord_count_append x y w.length w [] hw
  | @turn x w r next complete trailing y hr hm ht ih =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hr
      rw [he,report.straightWord_count_append _ _ _ _ _ hu]
      have ha := htrans r (List.mem_cons_self ..)
      simp only [wordTurnCount,if_pos ha,hm,Option.elim_some,List.length_cons,
        ih (fun q hq => htrans q (List.mem_cons_of_mem _ hq)),Nat.add_comm]

private theorem straightWord_run_at_zero (x y : FlightVelocity width) (n : ℕ)
    (u v : List (Port d)) (hu : report.straightWord x n = some (u,y))
    (len : ℕ) (hlen : len ≤ n) : report.exteriorLinks.wordStraightRun 0 len (u++v) x := by
  induction len generalizing x y n u with
  | zero => simp [wordStraightRun]
  | succ len ih =>
      cases n with
      | zero => omega
      | succ n =>
          simp only [straightWord,straightNext] at hu
          cases hm : report.exteriorLinks.move x with
          | none => simp [hm] at hu
          | some next =>
              cases ht : report.straightWord (next.1,next.2.opposite) n with
              | none => simp [hm,ht] at hu
              | some tail =>
                  rcases tail with ⟨q,z⟩
                  simp only [hm,ht,Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at hu
                  obtain ⟨rfl,rfl⟩ := hu
                  simpa only [List.cons_append,wordStraightRun,hm,Option.elim_some,eq_self,true_and] using
                    ih (next.1,next.2.opposite) z n q ht (by omega)

private theorem wordStraightRun_after_live (u v : List (Port d)) (x y : FlightVelocity width)
    (hu : report.exteriorLinks.wordArrival u x = some y) {start len : ℕ}
    (hv : report.exteriorLinks.wordStraightRun start len v y) :
    report.exteriorLinks.wordStraightRun (u.length+start) len (u++v) x := by
  cases len with
  | zero => simp [wordStraightRun]
  | succ len =>
      induction u generalizing x with
      | nil =>
          have he : x = y := Option.some.inj hu
          simpa [he] using hv
      | cons a u ih =>
          cases hm : report.exteriorLinks.move (x.1,a) with
          | none => simp [ExteriorLinks.wordArrival,hm] at hu
          | some next =>
              simp only [wordArrival,hm,Option.bind_some] at hu
              simpa only [List.length_cons,List.cons_append,Nat.succ_add,wordStraightRun,hm,
                Option.elim_some] using ih _ hu

/-- A row collision along an actual protected tape, with the
earlier chronological parsed choices available. -/
inductive ProtectedRowFault (C : ℕ) :
    Finset (ClippedProbeRow (d := d) width) → Finset (Σ j, ClippedGrid (width j)) →
    Option (FlightVelocity width) → FlightVelocity width → List (Port d) → Prop
  | row {rows sites pending x w} :
      ((report.flightRowStock C x) ∩ (rows ∪ markedCanonicalRows sites)).Nonempty →
      ProtectedRowFault C rows sites pending x w
  | later {rows sites pending x w r next} : report.parseFirstFlight x w = some r →
      report.exteriorLinks.move (r.arrival.1,r.departure) = some next →
      ProtectedRowFault C (rows ∪ report.flightRowStock C x)
        (pending.elim sites (fun dep => insert dep.1 sites)) (some (r.arrival.1,r.departure))
        (next.1,next.2.opposite) r.suffix →
      ProtectedRowFault C rows sites pending x w

/-- Every actual protected-record long-run fault exhibits a
straight run in the original deterministic-clock departure word.
The row-fault branches are the only alternatives. -/
theorem ProtectedTapeFault.clock_or_row {C rows sites pending x w}
    (h : report.ProtectedTapeFault C rows sites pending x w) :
    (∃ s, report.exteriorLinks.wordStraightRun s C w x) ∨
      report.ProtectedRowFault C rows sites pending x w := by
  induction h with
  | @row rows sites pending x w hr =>
      exact Or.inr (.row hr)
  | @trailing rows sites pending x w y hw hc =>
      exact Or.inl ⟨0,by simpa using report.straightWord_run_at_zero x y w.length w [] hw C hc⟩
  | @long rows sites pending x w r hp hc =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hp
      exact Or.inl ⟨0,he ▸ report.straightWord_run_at_zero x r.arrival r.straightLength u
        (r.departure::r.suffix) hu C hc⟩
  | @later rows sites pending x w r next hp hm ht ih =>
      rcases ih with ⟨s,hs⟩ | hrow
      · obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hp
        let prefixWord := u++[r.departure]
        have hpfx : report.exteriorLinks.wordArrival prefixWord x = some (next.1,next.2.opposite) := by
          unfold prefixWord
          rw [report.wordArrival_append_tape,report.straightWord_wordArrival _ _ _ _ hu]
          simp [ExteriorLinks.wordArrival,hm]
        have hrun := report.wordStraightRun_after_live prefixWord r.suffix x _ hpfx hs
        exact Or.inl ⟨prefixWord.length+s,by simpa [prefixWord,he,List.append_assoc] using hrun⟩
      · exact Or.inr (.later hp hm hrow)


/-- Any capped-flight failure in a completed parsed turn is
already a long straight run in the original decision word. -/
theorem LiveFlightTape.short_of_no_long_run (C : ℕ) {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y)
    (hclock : ¬∃ s, report.exteriorLinks.wordStraightRun s C w x) :
    ∀ r ∈ complete, r.straightLength < C := by
  induction h with
  | straight => simp
  | @turn x w q next complete trailing y hq hm ht ih =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w q hq
      intro r hr
      rcases List.mem_cons.mp hr with hqr | hr
      · subst r
        by_contra! hl
        have hrun := report.straightWord_run_at_zero x q.arrival q.straightLength u
          (q.departure::q.suffix) hu C hl
        rw [← he] at hrun
        exact hclock ⟨0,hrun⟩
      · apply ih _ r hr
        rintro ⟨s,hs⟩
        let first := u++[q.departure]
        have hfirst : report.exteriorLinks.wordArrival first x = some (next.1,next.2.opposite) := by
          unfold first
          rw [report.wordArrival_append_tape,report.straightWord_wordArrival _ _ _ _ hu]
          simp [ExteriorLinks.wordArrival,hm]
        have hrun := report.wordStraightRun_after_live first q.suffix x _ hfirst hs
        exact hclock ⟨_,by simpa [first,he,List.append_assoc] using hrun⟩

end LorentzMirror.Retention.ClippedUnionExterior
