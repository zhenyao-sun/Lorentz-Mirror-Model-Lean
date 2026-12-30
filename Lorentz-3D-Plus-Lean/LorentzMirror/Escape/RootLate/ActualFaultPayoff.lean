import LorentzMirror.Escape.RootLate.TapeRepeatCount
import LorentzMirror.Escape.RootLate.FirstUnsafePayoff

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ}

/-- The actual fault classes that remain after accounting for all
repeated queries in the comparison budget. -/
noncomputable def tapePhysicalFault (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (cap turnCap : ℕ)
    (s : RootFlightTape (gridRegion low forward B)) (j : Fin 4)
    (word : List (Port d)) (b : Port d) : Prop :=
  let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
  ∃ t, s.run low forward L cap turnCap word = some t ∧
    match j.val with
    | 0 => b = t.arrival.2.opposite ∧ cap ≤ t.elapsed
    | 1 => b.1 ≠ t.arrival.2.1 ∧ turnCap ≤ t.turns
    | 2 => b.1 ≠ t.arrival.2.1 ∧ incidenceLine (t.arrival.1,b) ∈
        incomingBlockedRows low forward B L (t.rows ∪ straightRowsAhead L t.flightStart cap)
    | _ => ∃ (pre : List (Port d)) (a : Port d) (post : List (Port d))
        (u next : RootFlightTape (gridRegion low forward B)),
      word++[b] = pre++a::post ∧ s.run low forward L cap turnCap pre = some u ∧
      s.run low forward L cap turnCap (word++[b]) = some next ∧
      u.arrival.1.val = next.arrival.1.val ∧ a.1 ≠ u.arrival.2.1 ∧
      u.arrival ∈ shortSelfReturnArrivals low forward ω keep

/-- The frozen payoff is bounded by fresh survival, the four physical
first-unsafe masses, and the already counted repeat correction.
All terms use one fixed exterior and the same seed record. -/
theorem seededTape_actual_fault_payoff
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap repeatCap : ℕ) (hcap : cap+1 < B)
    (initial : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (retired : Finset (ProbeLine d))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let U := initial.rows.card+(2+d)*turnCap+2
    let Q := iidDeparture Subtype.val L initial.arrival C p
    let safe := livePreQuery low forward L cap turnCap initial
    initial.lastTurn = none → TapeReportInvariant L cap initial C →
    TapeIncidenceInvariant L cap initial retired → TapeBlankWitness initial C →
    U*U*Fintype.card (Port d)+1 ≤ repeatCap →
    prefixPayoff (frozenDeparture Subtype.val L initial.arrival C p) (fun _ => 1) n [] ≤
      prefixPayoff Q (fun _ => 1) n [] +
        ∑ j : Fin 4, prefixFirstFault Q safe (tapePhysicalFault low forward ω keep cap turnCap initial j) n [] +
        2*p*repeatCap := by
  intro L U Q safe hinit hI hret hblank hbound
  let guard := rootPrefixSafe Subtype.val L initial.arrival C safe repeatCap
  have hs (w : List (Port d)) : guard w ↔ safe w := by
    change rootPrefixSafe Subtype.val L initial.arrival C
      (livePreQuery low forward L cap turnCap initial) repeatCap w ↔ safe w
    rw [seeded_rootPrefixSafe_iff low forward ω keep hkeep cap turnCap repeatCap hcap initial C w hI]
    refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    obtain ⟨t,ht,_,_⟩ := hx
    exact (tape_live_repeat_bound low forward ω keep hkeep cap turnCap hcap initial t C retired w
      hI hret hblank ht).trans hbound
  have hnil : safe [] := by
    have hnlast : initial.lastTurn ≠ some initial.arrival.1.val := by rw [hinit]; simp
    have hi : (initial.arrival.1.val,initial.arrival.2) ∉ initial.used := fun h =>
      hnlast (tapeIncidence_collision_lastTurn low forward ω keep hkeep cap (by omega)
        initial retired C hI hret h)
    exact ⟨initial,rfl,hi,hnlast⟩
  let ctx := fun w : List (Port d) =>
    ∀ pre a post u, w = pre++a::post → initial.run low forward L cap turnCap pre = some u →
      0 < freshScatter p u.arrival.2 a
  have hctx (w : List (Port d)) (b : Port d) (hw : ctx w) (hsw : safe w)
      (hb : 0 < Q w b) : ctx (w++[b]) := by
    obtain ⟨t,ht,_,_⟩ := hsw
    obtain ⟨R,hR⟩ := RootFlightTape.run_route low forward L cap turnCap w initial t C ht
    have hp' : 0 < freshScatter p t.arrival.2 b := by
      change 0 < iidDeparture Subtype.val L initial.arrival C p w b at hb
      unfold iidDeparture at hb
      rw [hR] at hb
      cases hx : L.move (t.arrival.1,b) with
      | none => simp [hx] at hb
      | some y => simpa [hx] using hb
    intro pre a post u he hu
    cases post using List.reverseRecOn with
    | nil =>
      obtain ⟨rfl,hba⟩ := List.append_inj' he rfl
      have heq : b = a := (List.cons.inj hba).1
      subst a
      rw [ht,Option.some.injEq] at hu
      simpa [← hu] using hp'
    | append_singleton tail c =>
      have he' : w++[b] = (pre++a::tail)++[c] := by rw [he,List.append_assoc]; rfl
      exact hw pre a tail u (List.append_inj_left' he' rfl) hu
  have hcover (w : List (Port d)) (b : Port d) (hw : ctx w) (hsw : safe w)
      (hb : 0 < Q w b) (hu : ¬safe (w++[b])) :
      ∃ j, tapePhysicalFault low forward ω keep cap turnCap initial j w b := by
    obtain ⟨t,ht,hf⟩ := seeded_firstUnsafe_extension low forward ω keep hkeep cap turnCap repeatCap
      hcap initial C retired w b p hinit hI hret hw ((hs w).mpr hsw) hb (fun h => hu ((hs _).mp h))
    rcases hf with hf | ⟨haxis,hf | hf⟩ | hf | hf
    · exact ⟨0,t,ht,hf⟩
    · exact ⟨1,t,ht,haxis,hf⟩
    · exact ⟨2,t,ht,haxis,hf⟩
    · by_cases hl : (initial.run low forward L cap turnCap (w++[b])).isSome = true
      · obtain ⟨next,hn⟩ := Option.isSome_iff_exists.mp hl
        exact False.elim (hf.not_ge ((tape_live_repeat_bound low forward ω keep hkeep cap turnCap hcap
          initial next C retired _ hI hret hblank hn).trans hbound))
      · have hnone : initial.run low forward L cap turnCap (w++[b]) = none := by
          cases hh : initial.run low forward L cap turnCap (w++[b]) with
          | none => rfl
          | some _ => simp [hh] at hl
        obtain ⟨R,hR⟩ := RootFlightTape.run_route low forward L cap turnCap w initial t C ht
        obtain ⟨y,hy⟩ : ∃ y, L.move (t.arrival.1,b) = some y := by
          unfold Q iidDeparture at hb
          rw [hR] at hb
          cases he : L.move (t.arrival.1,b) with
          | none => simp [he] at hb
          | some y => exact ⟨y,rfl⟩
        have hp' : 0 < freshScatter p t.arrival.2 b := by
          simpa [Q,iidDeparture,hR,hy] using hb
        obtain ⟨u,hu',hin,hla⟩ := hsw
        rw [ht,Option.some.injEq] at hu'
        subst u
        have hrej := RootFlightTape.firstRejectedLive_step low forward L cap turnCap initial t w b y hp' ht hy hnone
        rcases hrej with h | h | h | ⟨hx,h | h⟩
        · exact False.elim (hin h)
        · exact False.elim (hla h)
        · exact ⟨0,t,ht,h⟩
        · exact ⟨1,t,ht,hx,h⟩
        · exact ⟨2,t,ht,hx,h⟩
    · exact ⟨3,t,ht,hf⟩
  have he : guard = safe := funext fun w => propext (hs w)
  have hcomp := routed_prefix_comparison Subtype.val L initial.arrival C hp guard (fun _ => (1 : ℝ))
    (fun w => repeatCap - spentQueries Subtype.val L initial.arrival C w)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ h => h.2.2) (by
      intro w b h
      have hc := h.2.1
      rw [spentQueries_append]
      omega) n []
  have hsum := prefixPayoffUntil_firstFault_le Q safe ctx (fun _ => 1)
    (tapePhysicalFault low forward ω keep cap turnCap initial)
    (fun w b => (routed_rows Subtype.val L initial.arrival C hp w).2.2.1 b)
    (fun _ => zero_le_one) hctx hcover n [] (by intro pre a post u h; simp at h) hnil
  rw [he] at hcomp
  have hz : spentQueries Subtype.val L initial.arrival C [] = 0 := by simp [spentQueries]
  rw [hz,Nat.sub_zero] at hcomp
  exact hcomp.trans (add_le_add hsum le_rfl)

end LorentzMirror.Escape.RootLate
