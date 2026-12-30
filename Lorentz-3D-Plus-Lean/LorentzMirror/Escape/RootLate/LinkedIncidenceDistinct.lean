import LorentzMirror.Escape.RootLate.LinkedPhysicalClock

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (region : Finset (Site d))

/-- The outgoing incidence selected at a live query is the original
physical state immediately after that query. -/
theorem linkedPhysicalClock_outgoing (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (start a : GridState region) (s : State d) (j : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η j = some a) :
    outState region (a.1,(η a.1.val).2 a.2) = stateAt (matchingField η) s
      (linkedPhysicalClock region η exterior keep start j+1) := by
  have hh := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j a ha).1
  rw [stateAt_succ]
  exact congrArg (fun r : State d => (r.1,(η r.1).2 r.2)) hh

/-- An interior arrival before the first physical return uses neither
half-incidence already used at an earlier interior decision. -/
theorem linkedPhysicalClock_incidence_distinct (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (start a : GridState region) (s : State d) (n : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some a)
    (hstop : ∀ k, 0 < k → k ≤ linkedPhysicalClock region η exterior keep start n →
      stateAt (matchingField η) s k ≠ s)
    {i j : ℕ} (hij : i < j) (hjn : j < n)
    {x y : GridState region}
    (hx : linkedState (physicalExteriorLinksWithin region exterior keep) start η i = some x)
    (hy : linkedState (physicalExteriorLinksWithin region exterior keep) start η j = some y) :
    y ≠ x ∧ y ≠ (x.1,(η x.1.val).2 x.2) := by
  let T := linkedPhysicalClock region η exterior keep start
  let ω := matchingField η
  have hbefore : ∀ k, 0 < k → k < T n+1 → stateAt ω s k ≠ s :=
    fun k h0 hk => hstop k h0 (by change k ≤ T n; omega)
  have hpos (l : ℕ) (z : GridState region)
      (hz : linkedState (physicalExteriorLinksWithin region exterior keep) start η l = some z) :
      outState region z = reverseState (stateAt ω s (T l)) :=
    (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart l z hz).1
  have hl : (linkedState (physicalExteriorLinksWithin region exterior keep) start η n).isSome = true := by simp [ha]
  have hTi : T i < T j :=
    linkedPhysicalClock_strict_before_live region η exterior keep start n hl hij hjn.le
  have hTj : T j < T n :=
    linkedPhysicalClock_strict_before_live region η exterior keep start n hl hjn le_rfl
  have hbond (k l : ℕ) (hk : k < T n+1) (hl : l < T n+1)
      (he : physicalBond (stateAt ω s k) = physicalBond (stateAt ω s l)) : k = l :=
    congrArg Fin.val (before_firstReturn_bond_injective ω s hbefore
      (a₁ := ⟨k,hk⟩) (a₂ := ⟨l,hl⟩) he)
  constructor
  · intro he
    have hh := congrArg (fun x => physicalBond (outState region x)) he
    rw [hpos j y hy,hpos i x hx,physicalBond_reverseState,physicalBond_reverseState] at hh
    exact hTi.ne (hbond _ _ (by omega) (by omega) hh).symm
  · intro he
    have hh := congrArg (outState region) he
    rw [hpos j y hy,linkedPhysicalClock_outgoing region η exterior keep start x s i
      hexterior hstart hx] at hh
    change reverseState (stateAt ω s (T j)) = stateAt ω s (T i+1) at hh
    have hkey := congrArg physicalBond hh
    rw [physicalBond_reverseState] at hkey
    have he' := hbond _ _ (by omega) (by omega) hkey
    rw [← he'] at hh
    exact reverseState_ne _ hh

end LorentzMirror.Escape.RootLate
