import LorentzMirror.Escape.RootLate.FreshDecay
import LorentzMirror.Escape.Retention.Trail

namespace LorentzMirror.Escape.RootLate

open Retention
open scoped Classical

variable {d : ℕ} (region : Finset (Site d)) (ω : Environment d)

/-- Before reading a matching, the next incoming half-port is the
reversal of the currently outgoing bond. -/
def nextIncoming (s : State d) (n : ℕ) : State d := reverseState (stateAt ω s n)

private theorem nextIncoming_site (s : State d) (n : ℕ) :
    (nextIncoming ω s n).1 = (stateAt ω s (n+1)).1 := by
  rw [stateAt_succ]
  rfl

abbrev GridState := ↥region × Port d

def outState (a : GridState region) : State d := (a.1.val,a.2)

noncomputable def physicalRoute (a : GridState region) : Option (GridState region) :=
  if hn : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region then
    let s := nextIncoming ω (outState region a) (Nat.find hn)
    some (⟨s.1,Nat.find_spec hn⟩,s.2)
  else none

theorem physicalRoute_interior (a : GridState region)
    (ha : (nextIncoming ω (outState region a) 0).1 ∈ region) :
    physicalRoute region ω a = some
      (⟨(nextIncoming ω (outState region a) 0).1,ha⟩,(nextIncoming ω (outState region a) 0).2) := by
  have h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region := ⟨0,ha⟩
  have he : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h ha)
  simp [physicalRoute,h,he]

/-- The actual exterior routing is a partial injection. If two outgoing
bonds route to the same incoming half-port, injectivity of the original
dynamics identifies the later trajectory with a shift of the other.
An interior start rules out a nonzero shift. -/
theorem physicalRoute_injective_live {a b z : GridState region}
    (ha : physicalRoute region ω a = some z) (hb : physicalRoute region ω b = some z) : a = b := by
  have ha' : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region := by
    by_contra h
    simp [physicalRoute,h] at ha
  have hb' : ∃ n, (nextIncoming ω (outState region b) n).1 ∈ region := by
    by_contra h
    simp [physicalRoute,h] at hb
  have hf (c : GridState region) (h : ∃ n, (nextIncoming ω (outState region c) n).1 ∈ region)
      (hc : physicalRoute region ω c = some z) :
      nextIncoming ω (outState region c) (Nat.find h) = outState region z := by
    rw [physicalRoute,dif_pos h] at hc
    exact congrArg (outState region) (Option.some.inj hc)
  have he := (hf a ha' ha).trans (hf b hb' hb).symm
  have he' := congrArg reverseState he
  simp only [nextIncoming,reverseState_reverseState] at he'
  have hneq (a b : GridState region)
      (ha : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region)
      (hb : ∃ n, (nextIncoming ω (outState region b) n).1 ∈ region)
      (hn : Nat.find ha < Nat.find hb)
      (hs : stateAt ω (outState region a) (Nat.find ha) =
        stateAt ω (outState region b) (Nat.find hb)) : False := by
    let k := Nat.find hb - Nat.find ha
    have hk : 0 < k := by dsimp [k]; omega
    have hsum : k + Nat.find ha = Nat.find hb := by dsimp [k]; omega
    have ht : stateAt ω (outState region b) k = outState region a := by
      apply stateAt_injective ω (Nat.find ha)
      change stateAt ω (stateAt ω (outState region b) k) (Nat.find ha) =
        stateAt ω (outState region a) (Nat.find ha)
      rw [← stateAt_add,hsum,hs]
    have hregion : (nextIncoming ω (outState region b) (k-1)).1 ∈ region := by
      rw [nextIncoming_site,show k-1+1 = k by omega,ht]
      exact a.1.property
    exact Nat.find_min hb (show k-1 < Nat.find hb by dsimp [k]; omega) hregion
  rcases lt_trichotomy (Nat.find ha') (Nat.find hb') with h | h | h
  · exact (hneq a b ha' hb' h he').elim
  · have hsame := (congrArg (stateAt ω (outState region a)) h).symm.trans he'
    have hl := stateAt_injective ω _ hsame
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hl)) (congrArg (fun z : State d => z.2) hl)
  · exact (hneq b a hb' ha' h he'.symm).elim

/-- The concrete kernel routing induced by the original frozen exterior. -/
noncomputable def physicalExteriorLinks : ExteriorLinks ↥region d where
  move := physicalRoute region ω
  injective_on_live := physicalRoute_injective_live region ω

/-- If the exterior fields agree, the two original trajectories agree
up to the decision returning to the interior, before reading that site's
matching. -/
private theorem exterior_prefix_agrees (σ : Environment d)
    (hσ : ∀ x ∉ region, σ x = ω x) (s : State d) {N : ℕ}
    (hN : ∀ k < N, (nextIncoming ω s k).1 ∉ region) :
    ∀ n ≤ N, stateAt ω s n = stateAt σ s n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ,stateAt_succ,← ih (by omega)]
    have h := hσ _ (hN n (by omega))
    change σ ((stateAt ω s n).1 + (stateAt ω s n).2.displacement) =
      ω ((stateAt ω s n).1 + (stateAt ω s n).2.displacement) at h
    simp only [step,h]

private theorem physicalRoute_congr_live (σ : Environment d)
    (hσ : ∀ x ∉ region, σ x = ω x) (a : GridState region)
    (hn : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region) :
    physicalRoute region ω a = physicalRoute region σ a := by
  let n := Nat.find hn
  have hOutside (k : ℕ) (hk : k < n) : (nextIncoming ω (outState region a) k).1 ∉ region :=
    Nat.find_min hn hk
  have he (k : ℕ) (hk : k ≤ n) : nextIncoming ω (outState region a) k =
      nextIncoming σ (outState region a) k := by
    unfold nextIncoming
    rw [exterior_prefix_agrees region ω σ hσ _ hOutside k hk]
  have hn' : ∃ k, (nextIncoming σ (outState region a) k).1 ∈ region := by
    refine ⟨n,?_⟩
    rw [← he n le_rfl]
    exact Nat.find_spec hn
  have hle : Nat.find hn' ≤ n := by
    apply Nat.find_min' hn'
    rw [← he n le_rfl]
    exact Nat.find_spec hn
  have hEq : Nat.find hn' = n := by
    refine le_antisymm hle (le_of_not_gt fun hlt => hOutside _ hlt ?_)
    rw [he _ hlt.le]
    exact Nat.find_spec hn'
  rw [physicalRoute,physicalRoute,dif_pos hn,dif_pos hn']
  apply congrArg some
  have hsame := (he n le_rfl).trans (congrArg (nextIncoming σ (outState region a)) hEq.symm)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hsame)) (congrArg (fun z : State d => z.2) hsame)

theorem physicalRoute_congr (σ : Environment d)
    (hσ : ∀ x ∉ region, σ x = ω x) (a : GridState region) :
    physicalRoute region ω a = physicalRoute region σ a := by
  by_cases h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region
  · exact physicalRoute_congr_live region ω σ hσ a h
  by_cases h' : ∃ n, (nextIncoming σ (outState region a) n).1 ∈ region
  · exact (physicalRoute_congr_live region σ ω (fun x hx => (hσ x hx).symm) a h').symm
  · simp [physicalRoute,h,h']

/-- Routing with absorption at the first step out of the enclosing
domain. No exterior trajectory is allowed to re-enter after that stop. -/
noncomputable def physicalRouteWithin (keep : Set (Site d)) (a : GridState region) :
    Option (GridState region) :=
  if h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region then
    if ∀ k ≤ Nat.find h, (nextIncoming ω (outState region a) k).1 ∈ keep then
      physicalRoute region ω a
    else none
  else none

theorem physicalRouteWithin_injective_live (keep : Set (Site d)) {a b z : GridState region}
    (ha : physicalRouteWithin region ω keep a = some z)
    (hb : physicalRouteWithin region ω keep b = some z) : a = b := by
  have haux (c : GridState region) (h : physicalRouteWithin region ω keep c = some z) :
      physicalRoute region ω c = some z := by
    unfold physicalRouteWithin at h
    split at h
    · split at h
      · exact h
      · cases h
    · cases h
  exact physicalRoute_injective_live region ω (haux a ha) (haux b hb)

noncomputable def physicalExteriorLinksWithin (keep : Set (Site d)) : ExteriorLinks ↥region d where
  move := physicalRouteWithin region ω keep
  injective_on_live := physicalRouteWithin_injective_live region ω keep

theorem physicalRouteWithin_interior (keep : Set (Site d)) (hkeep : ∀ x ∈ region, x ∈ keep)
    (a : GridState region) (ha : (nextIncoming ω (outState region a) 0).1 ∈ region) :
    physicalRouteWithin region ω keep a = some
      (⟨(nextIncoming ω (outState region a) 0).1,ha⟩,(nextIncoming ω (outState region a) 0).2) := by
  have h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region := ⟨0,ha⟩
  have he : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h ha)
  rw [physicalRouteWithin,dif_pos h]
  have hh : ∀ k ≤ Nat.find h, (nextIncoming ω (outState region a) k).1 ∈ keep := by
    intro k hk
    have hk' : k = 0 := by omega
    exact hk'.symm ▸ hkeep _ ha
  rw [ite_eq_left hh]
  exact physicalRoute_interior region ω a ha

private theorem physicalRouteWithin_congr_live (keep : Set (Site d)) (σ : Environment d)
    (hσ : ∀ x ∉ region, σ x = ω x) (a : GridState region)
    (hn : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region) :
    physicalRouteWithin region ω keep a = physicalRouteWithin region σ keep a := by
  let n := Nat.find hn
  have hOutside (k : ℕ) (hk : k < n) : (nextIncoming ω (outState region a) k).1 ∉ region :=
    Nat.find_min hn hk
  have he (k : ℕ) (hk : k ≤ n) : nextIncoming ω (outState region a) k =
      nextIncoming σ (outState region a) k := by
    unfold nextIncoming
    rw [exterior_prefix_agrees region ω σ hσ _ hOutside k hk]
  have hn' : ∃ k, (nextIncoming σ (outState region a) k).1 ∈ region := by
    refine ⟨n,?_⟩
    rw [← he n le_rfl]
    exact Nat.find_spec hn
  have hle : Nat.find hn' ≤ n := by
    apply Nat.find_min' hn'
    rw [← he n le_rfl]
    exact Nat.find_spec hn
  have hEq : Nat.find hn' = n := by
    refine le_antisymm hle (le_of_not_gt fun hlt => hOutside _ hlt ?_)
    rw [he _ hlt.le]
    exact Nat.find_spec hn'
  have hkeep : (∀ k ≤ n, (nextIncoming ω (outState region a) k).1 ∈ keep) ↔
      (∀ k ≤ n, (nextIncoming σ (outState region a) k).1 ∈ keep) := by
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [he k hk]
  rw [physicalRouteWithin,physicalRouteWithin,dif_pos hn,dif_pos hn',hEq]
  change (if ∀ k ≤ n, (nextIncoming ω (outState region a) k).1 ∈ keep then _ else _) = _
  by_cases hk : ∀ k ≤ n, (nextIncoming ω (outState region a) k).1 ∈ keep
  · rw [ite_eq_left hk,ite_eq_left (hkeep.mp hk),physicalRoute_congr region ω σ hσ]
  · rw [ite_eq_right hk,ite_eq_right (fun hw => hk (hkeep.mpr hw))]

/-- The grounded finite-box linking rule is determined by the original
exterior alone, including the decisions killed at the outer boundary. -/
theorem physicalRouteWithin_congr (keep : Set (Site d)) (σ : Environment d)
    (hσ : ∀ x ∉ region, σ x = ω x) (a : GridState region) :
    physicalRouteWithin region ω keep a = physicalRouteWithin region σ keep a := by
  by_cases h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region
  · exact physicalRouteWithin_congr_live region ω keep σ hσ a h
  by_cases h' : ∃ n, (nextIncoming σ (outState region a) n).1 ∈ region
  · exact (physicalRouteWithin_congr_live region σ keep ω (fun x hx => (hσ x hx).symm) a h').symm
  · simp [physicalRouteWithin,h,h']

/-- An exterior arm that leaves the enclosing domain before returning
to the erased cell is a killing port in the actual routing. -/
theorem physicalRouteWithin_kill (keep : Set (Site d)) (a : GridState region) (t : ℕ)
    (hout : (nextIncoming ω (outState region a) t).1 ∉ keep)
    (hnot : ∀ k < t, (nextIncoming ω (outState region a) k).1 ∉ region) :
    physicalRouteWithin region ω keep a = none := by
  classical
  by_cases h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region
  · have ht : t ≤ Nat.find h :=
      le_of_not_gt fun hk => hnot _ hk (Nat.find_spec h)
    rw [physicalRouteWithin,dif_pos h,ite_eq_right (fun hkeep => hout (hkeep _ ht))]
  · simp [physicalRouteWithin,h]

end LorentzMirror.Escape.RootLate
