import LorentzMirror.Escape.RootLate.TapeSelfReturn

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ}

/-- The last turn of a live word is witnessed by one of its actual
departures, with the tape immediately before that departure. -/
def TapeTurnWitness (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turnCap : ℕ)
    (initial t : RootFlightTape (gridRegion low forward B)) (word : List (Port d)) : Prop :=
  ∀ z, t.lastTurn = some z → ∃ pre b post u,
    word = pre++b::post ∧ initial.run low forward L cap turnCap pre = some u ∧
      u.arrival.1.val = z ∧ b.1 ≠ u.arrival.2.1 ∧ L.move (u.arrival.1,b) = some t.flightStart

theorem tape_live_word_invariants (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep) (cap turnCap : ℕ)
    (hcap : cap+1 < B) (initial t : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (retired : Finset (ProbeLine d)) (word : List (Port d)) (p : ℝ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    initial.lastTurn = none → TapeReportInvariant L cap initial C →
    TapeIncidenceInvariant L cap initial retired →
    initial.run low forward L cap turnCap word = some t →
    (∀ pre b post u, word = pre++b::post → initial.run low forward L cap turnCap pre = some u →
      0 < freshScatter p u.arrival.2 b) →
    (∃ R rows, TapeReportInvariant L cap t R ∧ TapeIncidenceInvariant L cap t rows) ∧
      TapeTurnWitness low forward L cap turnCap initial t word := by
  intro L hinit hI hret ht hp
  induction word using List.reverseRecOn generalizing t with
  | nil =>
    change some initial = some t at ht
    cases ht
    exact ⟨⟨C,retired,hI,hret⟩,fun z h => by rw [hinit] at h; cases h⟩
  | append_singleton w b ih =>
    rw [RootFlightTape.run_append_decision] at ht
    cases hx : initial.run low forward L cap turnCap w with
    | none => simp [hx] at ht
    | some u =>
      rw [hx,Option.bind_some] at ht
      have hpb := hp w b [] u rfl hx
      obtain ⟨⟨R,rows,hR,hrows⟩,hw⟩ := ih u hx (by
        intro pre a post v he hv
        exact hp pre a (post++[b]) v (by rw [he,List.append_assoc]; rfl) hv)
      have hR' := tapeReportInvariant_advance low forward ω keep hkeep cap turnCap hcap u t b R hR ht
      obtain ⟨rows',hrows'⟩ := tapeIncidence_advance low forward ω keep hkeep cap turnCap hcap
        u t rows b R hR hrows ht
      refine ⟨⟨_,rows',hR',hrows'⟩,?_⟩
      intro z hz
      unfold RootFlightTape.advance at ht
      split at ht
      · cases ht
      · dsimp only at ht
        split at ht
        · split at ht
          · cases hm : L.move (u.arrival.1,b) with
            | none => simp [hm] at ht
            | some y =>
              rw [hm] at ht
              cases ht
              obtain ⟨pre,a,post,v,he,hv,hsite,haxis,hroute⟩ := hw z hz
              exact ⟨pre,a,post++[b],v,by rw [he,List.append_assoc]; rfl,hv,hsite,haxis,hroute⟩
          · cases ht
        next hb =>
          split at ht
          · cases hm : L.move (u.arrival.1,b) with
            | none => simp [hm] at ht
            | some y =>
              rw [hm] at ht
              cases ht
              exact ⟨w,b,[],u,rfl,hx,Option.some.inj hz,
                (RootFlightTape.freshScatter_positive_straight_or_transverse _ _ hpb).resolve_left hb,hm⟩
          · cases ht

/-- Under the exact routed fresh step law, a failure immediately after
a safe prefix is a length cap, turn cap, blocked turn, repeat cap, or a
return to the most recent transverse departure of this same word.
Exterior killing has zero weight in the step law. -/
theorem seeded_firstUnsafe_extension
    (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap repeatCap : ℕ) (hcap : cap+1 < B)
    (initial : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (retired : Finset (ProbeLine d))
    (w : List (Port d)) (b : Port d) (p : ℝ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let safe := rootPrefixSafe Subtype.val L initial.arrival C
      (livePreQuery low forward L cap turnCap initial) repeatCap
    initial.lastTurn = none → TapeReportInvariant L cap initial C →
    TapeIncidenceInvariant L cap initial retired →
    (∀ pre a post u, w = pre++a::post → initial.run low forward L cap turnCap pre = some u →
      0 < freshScatter p u.arrival.2 a) →
    safe w → 0 < iidDeparture Subtype.val L initial.arrival C p w b → ¬safe (w++[b]) →
    ∃ t, initial.run low forward L cap turnCap w = some t ∧
      ((b = t.arrival.2.opposite ∧ cap ≤ t.elapsed) ∨
       (b.1 ≠ t.arrival.2.1 ∧
        (turnCap ≤ t.turns ∨ incidenceLine (t.arrival.1,b) ∈
          incomingBlockedRows low forward B L (t.rows ∪ straightRowsAhead L t.flightStart cap))) ∨
       repeatCap < spentQueries Subtype.val L initial.arrival C (w++[b]) +
         repeatQuery Subtype.val L initial.arrival C (w++[b]) ∨
       ∃ (pre : List (Port d)) (a : Port d) (post : List (Port d)) (u next : RootFlightTape (gridRegion low forward B)),
         w++[b] = pre++a::post ∧ initial.run low forward L cap turnCap pre = some u ∧
         initial.run low forward L cap turnCap (w++[b]) = some next ∧
         u.arrival.1.val = next.arrival.1.val ∧ a.1 ≠ u.arrival.2.1 ∧
         u.arrival ∈ shortSelfReturnArrivals low forward ω keep) := by
  intro L safe hinit hI hret hp hw hpos hbad
  have hs (v : List (Port d)) := seeded_rootPrefixSafe_iff low forward ω keep hkeep cap turnCap
    repeatCap hcap initial C v hI
  obtain ⟨⟨t,ht,hunused,hnlast⟩,_⟩ := (hs w).mp hw
  refine ⟨t,ht,?_⟩
  obtain ⟨R,hR,_⟩ := tapeReportInvariant_run low forward ω keep hkeep cap turnCap hcap initial t w C hI ht
  unfold iidDeparture at hpos
  rw [hR] at hpos
  cases hy : L.move (t.arrival.1,b) with
  | none => simp [hy] at hpos
  | some y =>
    have hpb : 0 < freshScatter p t.arrival.2 b := by simpa [hy] using hpos
    cases hnext : initial.run low forward L cap turnCap (w++[b]) with
    | none =>
      rcases RootFlightTape.firstRejectedLive_step low forward L cap turnCap initial t w b y hpb ht hy hnext with
          h | h | h | h
      · exact False.elim (hunused h)
      · exact False.elim (hnlast h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | some next =>
      by_cases hc : repeatCap < spentQueries Subtype.val L initial.arrival C (w++[b]) +
          repeatQuery Subtype.val L initial.arrival C (w++[b])
      · exact Or.inr (Or.inr (Or.inl hc))
      · have hpos' (pre : List (Port d)) (a : Port d) (post : List (Port d)) (u : RootFlightTape (gridRegion low forward B))
            (he : w++[b] = pre++a::post) (hu : initial.run low forward L cap turnCap pre = some u) :
            0 < freshScatter p u.arrival.2 a := by
          cases post using List.reverseRecOn with
          | nil =>
            obtain ⟨rfl,hba⟩ := List.append_inj' he rfl
            have heq : b = a := List.cons.inj hba |>.1
            subst a
            rw [ht,Option.some.injEq] at hu
            simpa [← hu] using hpb
          | append_singleton qs q =>
            have he' : w++[b] = (pre++a::qs)++[q] := by
              rw [he,List.append_assoc]
              rfl
            exact hp pre a qs u (List.append_inj_left' he' rfl) hu
        obtain ⟨⟨S,rows,hS,hrows⟩,hturn⟩ := tape_live_word_invariants low forward ω keep hkeep cap turnCap
          hcap initial next C retired (w++[b]) p hinit hI hret hnext hpos'
        have hlast : next.lastTurn = some next.arrival.1.val := by
          by_contra hh
          apply hbad
          refine (hs _).mpr ⟨⟨next,hnext,fun hr => hh ?_,hh⟩,Nat.le_of_not_gt hc⟩
          exact tapeIncidence_collision_lastTurn low forward ω keep hkeep cap (by omega) next rows S hS hrows hr
        obtain ⟨pre,a,post,u,he,hu,hz,ha,hm⟩ := hturn _ hlast
        refine Or.inr (Or.inr (Or.inr ⟨pre,a,post,u,next,he,hu,rfl,hz,ha,?_⟩))
        have hpath : straightArrival L (u.arrival.1,a.opposite) (1+next.elapsed) = some next.arrival := by
          rw [straightArrival_add]
          change (L.move (u.arrival.1,a.opposite.opposite)).bind _ = _
          rw [Port.opposite_opposite,hm]
          exact hS.clock
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,1+next.elapsed,by omega,
          by have := hS.elapsed; omega,next.arrival,hpath,hz.symm⟩

end LorentzMirror.Escape.RootLate
