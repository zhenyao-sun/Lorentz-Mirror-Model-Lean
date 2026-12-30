import LorentzMirror.Escape.RootLate.PhysicalRouting

open scoped Classical

namespace LorentzMirror.Escape.RootLate

variable {d : ℕ} (region : Finset (Site d))

/-- A live exterior link only reads matchings at exterior sites in
the enclosing kept domain. Its terminal arrival in the erased cell
does not read a matching. -/
theorem physicalRouteWithin_eq_of_kept_exterior {ω ξ : Environment d}
    (keep : Set (Site d)) (h : ∀ z ∈ keep, z ∉ region → ω z = ξ z)
    (a : GridState region) :
    physicalRouteWithin region ω keep a = physicalRouteWithin region ξ keep a := by
  have transfer {u v : Environment d} (huv : ∀ z ∈ keep, z ∉ region → u z = v z)
      (b : GridState region) (hb : physicalRouteWithin region u keep a = some b) :
      physicalRouteWithin region v keep a = some b := by
    unfold physicalRouteWithin at hb
    split at hb
    next he =>
      split at hb
      next hstay =>
        let n := Nat.find he
        let s := outState region a
        have hstay' : ∀ k ≤ n, (nextIncoming u s k).1 ∈ keep := hstay
        have hout (k : ℕ) (hk : k < n) : (nextIncoming u s k).1 ∉ region :=
          Nat.find_min he hk
        have hstates (k : ℕ) (hk : k ≤ n) : stateAt u s k = stateAt v s k := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [stateAt_succ,stateAt_succ,← ih (by omega)]
            have hmatch := huv _ (hstay' k (by omega)) (hout k (by omega))
            exact Prod.ext rfl (congrArg (fun m : Matching d => m (stateAt u s k).2.opposite) hmatch)
        have hin (k : ℕ) (hk : k ≤ n) : nextIncoming u s k = nextIncoming v s k :=
          congrArg reverseState (hstates k hk)
        have hv : ∃ k, (nextIncoming v s k).1 ∈ region :=
          ⟨n,(hin n le_rfl) ▸ Nat.find_spec he⟩
        have hh := Nat.find_min' hv (show (nextIncoming v s n).1 ∈ region from
          (hin n le_rfl) ▸ Nat.find_spec he)
        have hn : Nat.find hv = n := hh.antisymm (le_of_not_gt fun hk =>
          hout _ hk ((hin _ hk.le).symm ▸ Nat.find_spec hv))
        have hstayv (k : ℕ) (hk : k ≤ Nat.find hv) : (nextIncoming v s k).1 ∈ keep := by
          have hk' : k ≤ n := hk.trans hh
          exact (hin k hk') ▸ hstay' k hk'
        unfold physicalRouteWithin
        rw [dif_pos hv,if_pos hstayv]
        rw [physicalRoute,dif_pos he] at hb
        rw [physicalRoute,dif_pos hv]
        rw [← hb]
        apply congrArg some
        have ha : nextIncoming v s (Nat.find hv) = nextIncoming u s (Nat.find he) :=
          ((congrArg (nextIncoming v s) hn).trans (hin n le_rfl).symm)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst ha)) (congrArg (fun q : State d => q.2) ha)
      next _ => cases hb
    next _ => cases hb
  cases hu : physicalRouteWithin region ω keep a with
  | some b => rw [transfer h b hu]
  | none =>
    cases hv : physicalRouteWithin region ξ keep a with
    | none => rfl
    | some b =>
      exact False.elim (by
        have he := transfer (fun z hz hr => (h z hz hr).symm) b hv
        rw [hu] at he
        cases he)

end LorentzMirror.Escape.RootLate
