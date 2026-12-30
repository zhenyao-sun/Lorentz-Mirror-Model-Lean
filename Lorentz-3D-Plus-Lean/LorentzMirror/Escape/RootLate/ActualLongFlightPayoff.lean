import LorentzMirror.Escape.RootLate.ActualExcessTurnPayoff

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ}

private theorem advance_elapsed_eq (low : Site d) (forward : Fin d → Bool)
    (L : ExteriorLinks ↥(gridRegion low forward B) d) (cap turnCap : ℕ)
    (s t : RootFlightTape (gridRegion low forward B)) (b : Port d)
    (ht : s.advance low forward L cap turnCap b = some t) :
    t.elapsed = if b = s.arrival.2.opposite then s.elapsed+1 else 0 := by
  unfold RootFlightTape.advance at ht
  split at ht
  · cases ht
  · dsimp only at ht
    split at ht <;> rename_i hb
    · split at ht
      · cases he : L.move (s.arrival.1,b) with
        | none => simp [he] at ht
        | some y =>
          rw [he] at ht
          cases ht
          simp [hb]
      · cases ht
    · split at ht
      · cases he : L.move (s.arrival.1,b) with
        | none => simp [he] at ht
        | some y =>
          rw [he] at ht
          cases ht
          simp [hb]
      · cases ht

/-- The first unsafe long flight in the true stopped tape has the
uniform geometric cost of its remaining straight run, plus one
fresh geometric cost for each possible restart. -/
theorem actualLongFlightPayoff_le
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B) (s : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ)
    (w : List (Port d)) (t : RootFlightTape (gridRegion low forward B)) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let z := 1-p/2
    TapeReportInvariant L cap s C → s.run low forward L cap turnCap w = some t →
    prefixFirstFault (iidDeparture Subtype.val L s.arrival C p)
      (livePreQuery low forward L cap turnCap s)
      (tapePhysicalFault low forward ω keep cap turnCap s 0) n w ≤
      (n:ℝ)*z^(cap+1)+z^(cap+1-t.elapsed) := by
  intro L z hI ht
  let Q := iidDeparture Subtype.val L s.arrival C p
  let safe := livePreQuery low forward L cap turnCap s
  let fault := tapePhysicalFault low forward ω keep cap turnCap s 0
  let V := z^(cap+1)
  have hz : 0 ≤ z := by dsimp [z]; linarith [hp.2]
  have hV : 0 ≤ V := pow_nonneg hz _
  have hQ (v : List (Port d)) (b : Port d) := (routed_rows Subtype.val L s.arrival C hp v).2.2.1 b
  have hrow (v : List (Port d)) := (routed_rows Subtype.val L s.arrival C hp v).2.2.2
  change prefixFirstFault Q safe fault n w ≤ (n:ℝ)*V+z^(cap+1-t.elapsed)
  induction n generalizing w t with
  | zero => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hV) (pow_nonneg hz _)
  | succ n ih =>
    have hnon : 0 ≤ (n:ℝ)*V+V := by positivity
    rw [prefixFirstFault]
    split
    next hs =>
      obtain ⟨R,hR,hR'⟩ := tapeReportInvariant_run low forward ω keep hkeep cap turnCap hcap s t w C hI ht
      let e := cap-t.elapsed
      have he : cap+1-t.elapsed = e+1 := by have := hR'.elapsed; omega
      have hpoint (b : Port d) :
          (if safe (w++[b]) then prefixFirstFault Q safe fault n (w++[b]) else if fault w b then 1 else 0) ≤
            (n:ℝ)*V+V+(if b = t.arrival.2.opposite then z^e else 0) := by
        by_cases hn : safe (w++[b])
        · rw [if_pos hn]
          obtain ⟨u,hu,_,_⟩ := hn
          have huRun := hu
          rw [RootFlightTape.run_append_decision,ht,Option.bind_some] at hu
          have hx := advance_elapsed_eq low forward L cap turnCap t u b hu
          refine (ih _ _ huRun).trans ?_
          by_cases hs' : b = t.arrival.2.opposite
          · rw [hx,if_pos hs',if_pos hs']
            have hsub : cap+1-(t.elapsed+1) = e := by dsimp [e]; omega
            rw [hsub]
            linarith
          · rw [hx,if_neg hs',if_neg hs',Nat.sub_zero,add_zero]
        · rw [if_neg hn]
          by_cases hf : fault w b
          · rw [if_pos hf]
            obtain ⟨u,hu,hb,hel⟩ := hf
            rw [ht,Option.some.injEq] at hu
            subst u
            have he0 : e = 0 := Nat.sub_eq_zero_of_le hel
            rw [if_pos hb,he0,pow_zero]
            exact le_add_of_nonneg_left hnon
          · rw [if_neg hf]
            exact add_nonneg hnon (by split <;> positivity)
      have hstraight : Q w t.arrival.2.opposite ≤ z := by
        unfold Q iidDeparture
        rw [hR]
        cases hy : L.move (t.arrival.1,t.arrival.2.opposite) with
        | none => simpa [hy] using hz
        | some _ => simpa [hy,z] using freshStraight_upper hd hp t.arrival.2
      calc
        _ ≤ ∑ b, Q w b * ((n:ℝ)*V+V+(if b = t.arrival.2.opposite then z^e else 0)) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpoint b) (hQ _ _)
        _ = (∑ b, Q w b)*((n:ℝ)*V+V) + Q w t.arrival.2.opposite * z^e := by
          simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul, mul_ite,mul_zero]
          simp
        _ ≤ ((n:ℝ)*V+V) + z*z^e :=
          add_le_add (mul_le_of_le_one_left hnon (hrow _))
            (mul_le_mul_of_nonneg_right hstraight (pow_nonneg hz _))
        _ = _ := by rw [he,pow_succ',Nat.cast_succ,add_mul,one_mul]
    next _ => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hV) (pow_nonneg hz _)

theorem actualLongFlightPayoff_initial_le
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (cap turnCap : ℕ) (hcap : cap+1 < B) (s : RootFlightTape (gridRegion low forward B))
    (C : DepartureCylinder d) (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : ℕ)
    (hzero : s.elapsed = 0) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    TapeReportInvariant L cap s C →
    prefixFirstFault (iidDeparture Subtype.val L s.arrival C p)
      (livePreQuery low forward L cap turnCap s)
      (tapePhysicalFault low forward ω keep cap turnCap s 0) n [] ≤
      ((n:ℝ)+1)*(1-p/2)^(cap+1) := by
  intro L hI
  have h := actualLongFlightPayoff_le low forward ω keep hkeep cap turnCap hcap s C hd hp n [] s hI rfl
  rw [hzero,Nat.sub_zero] at h
  simpa only [add_mul,one_mul] using h

end LorentzMirror.Escape.RootLate
