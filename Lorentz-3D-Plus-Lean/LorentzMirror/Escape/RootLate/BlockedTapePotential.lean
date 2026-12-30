import LorentzMirror.Escape.RootLate.ActualSelfReturnPayoff

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {region : Finset (Site d)}

noncomputable def blockedTapeTimes (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ)
    (t : RootFlightTape (gridRegion low forward B)) : Finset ℕ :=
  blockedTimes L t.flightStart (incomingBlockedRows low forward B L (tapeRowStock L cap t))
    (Finset.range (cap+1))

noncomputable def blockedTapeRemaining (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ)
    (t : RootFlightTape (gridRegion low forward B)) : Finset ℕ :=
  (blockedTapeTimes low forward L cap t).filter fun k => t.elapsed ≤ k

theorem blockedTapeTimes_card (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap : ℕ) (hcap : cap < B) (t : RootFlightTape (gridRegion low forward B)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (blockedTapeTimes low forward L cap t).card ≤ 6*(t.rows.card+2) := by
  intro L
  have hstock : (tapeRowStock L cap t).card ≤ t.rows.card+2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (straightRowsAhead_card low forward ω keep hkeep t.flightStart cap hcap) _)
  have hb := (incomingBlockedRows_card low forward B L (tapeRowStock L cap t)).trans
    (Nat.mul_le_mul_left 3 hstock)
  exact (actualShortFlight_blockedTimes_card low forward ω keep hkeep t.flightStart _ cap hcap).trans
    (by omega)

theorem blockedTapeCurrent_mem (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap : ℕ)
    (t : RootFlightTape (gridRegion low forward B)) (C : DepartureCylinder d)
    (hI : TapeReportInvariant L cap t C) (b : Port d)
    (haxis : b.1 ≠ t.arrival.2.1)
    (hb : incidenceLine (t.arrival.1,b) ∈ incomingBlockedRows low forward B L (tapeRowStock L cap t)) :
    t.elapsed ∈ blockedTapeRemaining low forward L cap t :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hI.elapsed),t.arrival,hI.clock,b,haxis,hb⟩,le_rfl⟩

private theorem blockedTape_step (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turnCap : ℕ)
    (t u : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (ht : t.advance low forward L cap turnCap b = some u) :
    (u.turns = t.turns ∧
      blockedTapeRemaining low forward L cap u = (blockedTapeRemaining low forward L cap t).erase t.elapsed) ∨
    (u.turns = t.turns+1 ∧ t.turns < turnCap) := by
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht
    · split at ht
      · cases hm : L.move (t.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          refine Or.inl ⟨rfl,?_⟩
          ext k
          simp only [blockedTapeRemaining, Finset.mem_filter,Finset.mem_erase]
          have he : t.elapsed+1 ≤ k ↔ k ≠ t.elapsed ∧ t.elapsed ≤ k := by omega
          rw [he]
          tauto
      · cases ht
    · split at ht
      next hg =>
        cases hm : L.move (t.arrival.1,b) with
        | none => simp [hm] at ht
        | some y =>
          rw [hm] at ht
          cases ht
          exact Or.inr ⟨rfl,hg.1⟩
      · cases ht

/-- An actual live advance spends a candidate if the current clock
is a possible blocked turn. On a fresh flight the whole old remainder
is retired and one turn pays for the new candidate list. -/
theorem blockedTape_spend (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turnCap A : ℕ)
    (t u : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (ht : t.advance low forward L cap turnCap b = some u)
    (hnew : (blockedTapeRemaining low forward L cap u).card ≤ A) :
    let before := blockedTapeRemaining low forward L cap t
    let after := blockedTapeRemaining low forward L cap u
    (if t.elapsed ∈ before then 1 else 0) + (turnCap-u.turns)*A + after.card ≤
      (turnCap-t.turns)*A + before.card := by
  intro before after
  rcases blockedTape_step low forward L cap turnCap t u b ht with ⟨hturn,hrows⟩ | ⟨hturn,hcap⟩
  · change after = before.erase t.elapsed at hrows
    rw [hturn,hrows]
    by_cases h : t.elapsed ∈ before
    · rw [if_pos h,Finset.card_erase_of_mem h]
      have := Finset.card_pos.mpr ⟨_,h⟩
      omega
    · simp [h,Finset.erase_eq_of_notMem h]
  · have he : turnCap-t.turns = (turnCap-u.turns)+1 := by omega
    rw [he,Nat.add_mul,one_mul]
    have hc : (if t.elapsed ∈ before then 1 else 0) ≤ before.card := by
      split
      · exact Finset.card_pos.mpr ⟨_,by assumption⟩
      · exact Nat.zero_le _
    change after.card ≤ A at hnew
    omega

/-- A blocked query costs at most p, and each live flight can consume
each deterministic candidate time only once. This bounds the actual
stepwise first-unsafe mass without a stopping-time change of law. -/
theorem actualBlockedTurnPayoff_le
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B) (s : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (retired : Finset (ProbeLine d))
    (hzero : s.turns = 0) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ)
    (w : List (Port d)) (t : RootFlightTape (gridRegion low forward B)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let A := 6*(s.rows.card+(2+d)*turnCap+2)
    TapeReportInvariant L cap s C → TapeIncidenceInvariant L cap s retired →
    TapeBlankWitness s C → s.run low forward L cap turnCap w = some t →
    prefixFirstFault (iidDeparture Subtype.val L s.arrival C p)
      (livePreQuery low forward L cap turnCap s)
      (tapePhysicalFault low forward ω keep cap turnCap s 2) n w ≤
      (((turnCap-t.turns)*A+(blockedTapeRemaining low forward L cap t).card : ℕ):ℝ)*p := by
  intro L A hI hret hblank ht
  let Q := iidDeparture Subtype.val L s.arrival C p
  let safe := livePreQuery low forward L cap turnCap s
  let fault := tapePhysicalFault low forward ω keep cap turnCap s 2
  let R := blockedTapeRemaining low forward L cap
  let budget := fun t : RootFlightTape (gridRegion low forward B) => (turnCap-t.turns)*A+(R t).card
  have hQ (v : List (Port d)) (b : Port d) := (routed_rows Subtype.val L s.arrival C hp v).2.2.1 b
  have hrow (v : List (Port d)) := (routed_rows Subtype.val L s.arrival C hp v).2.2.2
  have hbound (v : List (Port d)) (u : RootFlightTape (gridRegion low forward B))
      (hu : s.run low forward L cap turnCap v = some u) : (R u).card ≤ A := by
    obtain ⟨_,_,hg,_,hk⟩ := tape_live_repeat_charges low forward ω keep hkeep cap turnCap hcap
      s u C retired v hI hret hblank hu
    rw [hzero,Nat.sub_zero] at hg
    rw [hzero,max_eq_left (Nat.zero_le _)] at hk
    have hf : (R u).card ≤ (blockedTapeTimes low forward L cap u).card :=
      Finset.card_filter_le _ _
    have hc := hf.trans (blockedTapeTimes_card low forward ω keep hkeep cap (by omega) u)
    change (R u).card ≤ _ at hc
    exact hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (hg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)) _))
  change prefixFirstFault Q safe fault n w ≤ (budget t:ℝ)*p
  induction n generalizing w t with
  | zero => exact mul_nonneg (Nat.cast_nonneg _) hp.1
  | succ n ih =>
    rw [prefixFirstFault]
    split
    next hs =>
      obtain ⟨C',hC,hC'⟩ := tapeReportInvariant_run low forward ω keep hkeep cap turnCap hcap
        s t w C hI ht
      let spend := if t.elapsed ∈ R t then 1 else 0
      have hspend : spend ≤ budget t := by
        have hc : spend ≤ (R t).card := by
          dsimp [spend]
          split
          · exact Finset.card_pos.mpr ⟨_,by assumption⟩
          · exact Nat.zero_le _
        exact hc.trans (Nat.le_add_left _ _)
      have hrem : 0 ≤ ((budget t-spend:ℕ):ℝ)*p :=
        mul_nonneg (Nat.cast_nonneg _) hp.1
      have hblocked (b : Port d) (hb : fault w b) :
          t.elapsed ∈ R t ∧ b ≠ t.arrival.2.opposite := by
        obtain ⟨u,hu,haxis,hr⟩ := hb
        rw [ht,Option.some.injEq] at hu
        subst u
        exact ⟨blockedTapeCurrent_mem low forward L cap t C' hC' b haxis hr,
          fun he => haxis (show b.1 = t.arrival.2.opposite.1 from congrArg (fun q : Port d => q.1) he)⟩
      have hcost : (∑ b, Q w b * (if fault w b then 1 else 0)) ≤ (spend:ℝ)*p := by
        by_cases hb : t.elapsed ∈ R t
        · have hEq : spend = 1 := if_pos hb
          rw [hEq,Nat.cast_one,one_mul]
          calc
            _ ≤ ∑ b, if b ≠ t.arrival.2.opposite then Q w b else 0 := by
              apply Finset.sum_le_sum
              intro b _
              by_cases hh : fault w b
              · simp [hh,(hblocked b hh).2]
              · rw [if_neg hh,mul_zero]
                split
                · exact hQ _ _
                · exact le_rfl
            _ = ∑ b ∈ Finset.univ.erase t.arrival.2.opposite, Q w b := by
              rw [← Finset.sum_filter]
              congr 1
              ext b
              simp
            _ ≤ _ := (Finset.sum_le_sum fun b _ => by
              unfold Q iidDeparture
              rw [hC]
              cases he : L.move (t.arrival.1,b) with
              | none => simpa [he] using freshScatter_nonneg hp t.arrival.2 b
              | some _ => simp [he]).trans (transverse_scatter_erase_le hp t.arrival.2)
        · have hEq : spend = 0 := if_neg hb
          rw [hEq,Nat.cast_zero,zero_mul]
          apply Finset.sum_nonpos
          intro b _
          rw [if_neg (fun hf => hb (hblocked b hf).1),mul_zero]
      calc
        _ ≤ ∑ b, Q w b * (((budget t-spend:ℕ):ℝ)*p+(if fault w b then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro b _
          apply mul_le_mul_of_nonneg_left _ (hQ _ _)
          by_cases hx : safe (w++[b])
          · rw [if_pos hx]
            obtain ⟨u,hu,_,_⟩ := hx
            have hu' := hu
            rw [RootFlightTape.run_append_decision,ht,Option.bind_some] at hu'
            have hused := blockedTape_spend low forward L cap turnCap A t u b hu' (hbound _ _ hu)
            have hused' : spend+budget u ≤ budget t := by
              simpa only [budget,spend,R,Nat.add_assoc] using hused
            have hle : budget u ≤ budget t-spend := by omega
            exact (ih _ _ hu).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hp.1).trans
              (le_add_of_nonneg_right (by split <;> norm_num)))
          · rw [if_neg hx]
            exact le_add_of_nonneg_left hrem
        _ ≤ ((budget t-spend:ℕ):ℝ)*p+(spend:ℝ)*p := by
          simp_rw [mul_add,Finset.sum_add_distrib]
          rw [← Finset.sum_mul]
          exact add_le_add (mul_le_of_le_one_left hrem (hrow _)) hcost
        _ = _ := by rw [Nat.cast_sub hspend]; ring
    next _ => exact mul_nonneg (Nat.cast_nonneg _) hp.1

theorem actualBlockedTurnPayoff_initial_le
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B) (s : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (retired : Finset (ProbeLine d))
    (hzero : s.turns = 0) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C → TapeIncidenceInvariant L cap s retired →
    TapeBlankWitness s C →
    prefixFirstFault (iidDeparture Subtype.val L s.arrival C p)
      (livePreQuery low forward L cap turnCap s)
      (tapePhysicalFault low forward ω keep cap turnCap s 2) n [] ≤
      6*((turnCap:ℝ)+1)*(s.rows.card+(2+(d:ℝ))*turnCap+2)*p := by
  intro L hI hret hblank
  have h := actualBlockedTurnPayoff_le low forward ω keep hkeep cap turnCap hcap s C retired hzero hp
    n [] s hI hret hblank rfl
  rw [hzero,Nat.sub_zero] at h
  have hf : (blockedTapeRemaining low forward L cap s).card ≤
      (blockedTapeTimes low forward L cap s).card := Finset.card_filter_le _ _
  have hc := hf.trans (blockedTapeTimes_card low forward ω keep hkeep cap (by omega) s)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp.1)
  have hc' : ((blockedTapeRemaining low forward L cap s).card:ℝ) ≤ 6*(s.rows.card+2) := by
    exact_mod_cast hc
  push_cast
  nlinarith only [hc',show 0 ≤ (2+(d:ℝ))*turnCap by positivity]

end LorentzMirror.Escape.RootLate
