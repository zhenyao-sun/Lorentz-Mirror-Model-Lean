import LorentzMirror.Foundation.Orbit

namespace LorentzMirror.Retention

open scoped Classical

variable {d : ℕ}

/-- Incoming outward port at the return to the region. It is read
from the preceding external state, before the matching at the
return site is queried. -/
def exteriorReturnPort (ω : Environment d) (depart : State d) (n : ℕ) : State d :=
  reverseState (stateAt ω depart (n-1))

def IsFirstExteriorReturn (ω : Environment d) (interior : Set (Site d))
    (depart : State d) (n : ℕ) : Prop :=
  0 < n ∧ (stateAt ω depart n).1 ∈ interior ∧
    ∀ k : ℕ, 0 < k → k < n → (stateAt ω depart k).1 ∉ interior

theorem exteriorReturnPort_ne_departure (ω : Environment d) (depart : State d) (n : ℕ) :
    exteriorReturnPort ω depart n ≠ depart := by
  intro h
  have hr : stateAtInt ω depart ((n-1 : ℕ) : ℤ) = reverseState depart := by
    change stateAt ω depart (n-1) = reverseState depart
    simpa only [exteriorReturnPort,reverseState_reverseState] using congrArg reverseState h
  exact stateAtInt_ne_reverse ω depart _ hr

private theorem stateAt_site_succ (ω : Environment d) (s : State d) (n : ℕ) :
    (stateAt ω s (n+1)).1 = (reverseState (stateAt ω s n)).1 := by
  rw [stateAt_succ]
  rfl

/-- Erasing the interior leaves the physical exterior port return
unchanged, including its first-entry clock. The return matching
itself is outside the recorded exterior prefix. -/
theorem firstExteriorReturn_of_agreeOutside {ω ω' : Environment d} {interior : Set (Site d)}
    {depart : State d} {n : ℕ} (h : IsFirstExteriorReturn ω interior depart n)
    (hag : ∀ x ∉ interior, ω x = ω' x) :
    IsFirstExteriorReturn ω' interior depart n ∧
      exteriorReturnPort ω' depart n = exteriorReturnPort ω depart n := by
  have hstates (k : ℕ) (hk : k < n) : stateAt ω' depart k = stateAt ω depart k := by
    induction k with
    | zero => rfl
    | succ k ih =>
        have he := ih (by omega)
        have hout := h.2.2 (k+1) (by omega) hk
        rw [stateAt_succ,stateAt_succ,he]
        rw [stateAt_succ] at hout
        change (stateAt ω depart k).1 + (stateAt ω depart k).2.displacement ∉ interior at hout
        let y := (stateAt ω depart k).1 + (stateAt ω depart k).2.displacement
        exact congrArg (fun m : Matching d => (y,m (stateAt ω depart k).2.opposite))
          (hag y hout).symm
  have hr : exteriorReturnPort ω' depart n = exteriorReturnPort ω depart n :=
    congrArg reverseState (hstates (n-1) (by have := h.1; omega))
  refine ⟨⟨h.1,?_,?_⟩,hr⟩
  · have hn : n-1+1 = n := by have := h.1; omega
    rw [← hn,stateAt_site_succ,show reverseState (stateAt ω' depart (n-1)) =
      reverseState (stateAt ω depart (n-1)) from hr,← stateAt_site_succ,hn]
    exact h.2.1
  · intro k h0 hk
    rw [hstates k hk]
    exact h.2.2 k h0 hk

/-- Reversing a physical first-return prefix gives the first
exterior return from the other port. In particular the exterior
return relation pairs distinct ports, even if both ports label
the same coordinate row of a box. -/
theorem firstExteriorReturn_reverse {ω : Environment d} {interior : Set (Site d)}
    {depart : State d} {n : ℕ} (hd : depart.1 ∈ interior)
    (h : IsFirstExteriorReturn ω interior depart n) :
    IsFirstExteriorReturn ω interior (exteriorReturnPort ω depart n) n ∧
      exteriorReturnPort ω (exteriorReturnPort ω depart n) n = depart ∧
      (∀ k : ℕ, 0 < k → k ≤ n →
        (stateAt ω (exteriorReturnPort ω depart n) k).1 = (stateAt ω depart (n-k)).1) := by
  let returned := exteriorReturnPort ω depart n
  have hn : n-1+1 = n := by have := h.1; omega
  have hrev (k : ℤ) :
      stateAtInt ω returned k =
        reverseState (stateAtInt ω depart (((n-1 : ℕ) : ℤ)-k)) := by
    rw [reverseState_stateAtInt]
    unfold returned exteriorReturnPort
    change stateAtInt ω (reverseState (stateAtInt ω depart ((n-1 : ℕ) : ℤ))) k = _
    rw [reverseState_stateAtInt,stateAtInt_add]
    congr 1
    omega
  have heq (k : ℕ) (hk : k < n) :
      stateAt ω returned k = reverseState (stateAt ω depart (n-1-k)) := by
    have he : (((n-1 : ℕ) : ℤ)-(k : ℤ)) = ((n-1-k : ℕ) : ℤ) := by omega
    have hx := hrev (k : ℤ)
    rw [he] at hx
    exact hx
  have hpos (k : ℕ) (h0 : 0 < k) (hk : k ≤ n) :
      (stateAt ω returned k).1 = (stateAt ω depart (n-k)).1 := by
    have hs : k-1+1 = k := by omega
    conv_lhs => rw [← hs,stateAt_site_succ,heq (k-1) (by omega),reverseState_reverseState]
    rw [show n-1-(k-1) = n-k by omega]
  refine ⟨⟨h.1,?_ ,?_⟩,?_,hpos⟩
  · rw [hpos n h.1 le_rfl,Nat.sub_self,stateAt_zero]
    exact hd
  · intro k hk hkn
    rw [hpos k hk hkn.le]
    exact h.2.2 _ (by omega) (by omega)
  · change reverseState (stateAt ω returned (n-1)) = depart
    rw [heq (n-1) (by have := h.1; omega),Nat.sub_self,stateAt_zero,reverseState_reverseState]

/-- Physical exterior pairing before any terminal exit from the
ambient box. Only the sites strictly before reentry are queried. -/
def PhysicalExteriorPairs (ω : Environment d) (interior ambient : Set (Site d))
    (a b : State d) : Prop :=
  a.1 ∈ interior ∧ ∃ n, IsFirstExteriorReturn ω interior a n ∧
    exteriorReturnPort ω a n = b ∧
    ∀ k : ℕ, 0 < k → k < n → (stateAt ω a k).1 ∈ ambient

theorem PhysicalExteriorPairs.unique {ω : Environment d} {interior ambient : Set (Site d)}
    {a b c : State d} (hb : PhysicalExteriorPairs ω interior ambient a b)
    (hc : PhysicalExteriorPairs ω interior ambient a c) : b = c := by
  obtain ⟨_,n,hn,he,_⟩ := hb
  obtain ⟨_,m,hm,hc,_⟩ := hc
  have hnmin : ¬ m < n := fun h => hn.2.2 _ hm.1 h hm.2.1
  have hmmin : ¬ n < m := fun h => hm.2.2 _ hn.1 h hn.2.1
  have hnm : n = m := by omega
  exact he.symm.trans (hnm.symm ▸ hc)

theorem PhysicalExteriorPairs.ne {ω : Environment d} {interior ambient : Set (Site d)}
    {a b : State d} (h : PhysicalExteriorPairs ω interior ambient a b) : a ≠ b := by
  obtain ⟨_,n,_,he,_⟩ := h
  exact fun hab => exteriorReturnPort_ne_departure ω a n (he.trans hab.symm)

theorem PhysicalExteriorPairs.symm {ω : Environment d} {interior ambient : Set (Site d)}
    {a b : State d} (h : PhysicalExteriorPairs ω interior ambient a b) :
    PhysicalExteriorPairs ω interior ambient b a := by
  obtain ⟨ha,n,hn,he,hambient⟩ := h
  subst b
  obtain ⟨hr,hback,hsite⟩ := firstExteriorReturn_reverse ha hn
  have hp : (exteriorReturnPort ω a n).1 = (stateAt ω a n).1 := by
    have htime : n-1+1 = n := by have := hn.1; omega
    unfold exteriorReturnPort
    rw [← stateAt_site_succ,htime]
  refine ⟨hp.symm ▸ hn.2.1,n,hr,hback,?_⟩
  intro k hk hkn
  rw [hsite k hk hkn.le]
  exact hambient _ (by omega) (by omega)

theorem PhysicalExteriorPairs.congr_ambientExterior {ω ω' : Environment d}
    {interior ambient : Set (Site d)} {a b : State d}
    (hag : ∀ x ∈ ambient, x ∉ interior → ω x = ω' x) :
    PhysicalExteriorPairs ω interior ambient a b ↔ PhysicalExteriorPairs ω' interior ambient a b := by
  have implication {ξ η : Environment d} (hag : ∀ x ∈ ambient, x ∉ interior → ξ x = η x)
      (h : PhysicalExteriorPairs ξ interior ambient a b) :
      PhysicalExteriorPairs η interior ambient a b := by
    obtain ⟨ha,n,hn,he,hambient⟩ := h
    have hstates (q : ℕ) (hq : q < n) : stateAt ξ a q = stateAt η a q := by
      induction q with
      | zero => rfl
      | succ q ih =>
          have he := ih (by omega)
          have hout := hn.2.2 (q+1) (by omega) hq
          have hkeep := hambient (q+1) (by omega) hq
          rw [stateAt_succ,stateAt_succ,← he]
          rw [stateAt_succ] at hout hkeep
          let y := (stateAt ξ a q).1 + (stateAt ξ a q).2.displacement
          exact congrArg (fun m : Matching d => (y,m (stateAt ξ a q).2.opposite)) (hag y hkeep hout)
    have hlast : n-1+1 = n := by have := hn.1; omega
    have hpos : (stateAt η a n).1 = (stateAt ξ a n).1 := by
      rw [← hlast,stateAt_site_succ,stateAt_site_succ,← hstates (n-1) (by have := hn.1; omega)]
    have hport : exteriorReturnPort η a n = exteriorReturnPort ξ a n :=
      congrArg reverseState (hstates (n-1) (by have := hn.1; omega)).symm
    refine ⟨ha,n,⟨hn.1,hpos.symm ▸ hn.2.1,?_⟩,hport.trans he,?_⟩
    · intro k hk hkn
      rw [← hstates k hkn]
      exact hn.2.2 k hk hkn
    · intro k hk hkn
      rw [← hstates k hkn]
      exact hambient k hk hkn
  exact ⟨implication hag,implication fun x hx hxn => (hag x hx hxn).symm⟩

theorem PhysicalExteriorPairs.congr_outside {ω ω' : Environment d} {interior ambient : Set (Site d)}
    {a b : State d} (hag : ∀ x ∉ interior, ω x = ω' x) :
    PhysicalExteriorPairs ω interior ambient a b ↔ PhysicalExteriorPairs ω' interior ambient a b :=
  PhysicalExteriorPairs.congr_ambientExterior fun x _ hx => hag x hx

end LorentzMirror.Retention
