import LorentzMirror.Escape.RootLate.PhysicalRouting
import LorentzMirror.Escape.Retention.Box

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (region : Finset (Site d))
private theorem nextIncoming_physical_site (ω : Environment d) (s : State d) (n : ℕ) :
    (nextIncoming ω s n).1 = (stateAt ω s (n+1)).1 := by
  rw [stateAt_succ]
  rfl

/-- The reverse of the first incoming physical bond is killed when
the erased exterior is followed out to the original outer terminal. -/
theorem firstPhysicalEntry_kills (ω exterior : Environment d) (keep : Set (Site d))
    (s : State d) (n : ℕ)
    (hagree : ∀ z ∉ region, exterior z = ω z)
    (hkeep : ∀ z ∈ region, z ∈ keep)
    (hstart : s.1 ∉ keep)
    (hentry : (stateAt ω s (n+1)).1 ∈ region)
    (hfirst : ∀ k ≤ n, (stateAt ω s k).1 ∉ region) :
    let b := reverseState (stateAt ω s n)
    let a : GridState region := (⟨b.1,by
      have h := nextIncoming_physical_site ω s n
      exact h.symm ▸ hentry⟩, b.2)
    physicalRouteWithin region exterior keep a = none := by
  intro b a
  have ha : outState region a = b := rfl
  rw [physicalRouteWithin_congr region exterior keep ω (fun z hz => (hagree z hz).symm)]
  apply physicalRouteWithin_kill region ω keep a n
  · rw [nextIncoming,ha]
    change (reverseState (stateAt ω (reverseState (stateAt ω s n)) n)).1 ∉ keep
    rw [stateAt_reverse_end,reverseState_reverseState]
    exact hstart
  · intro k hk
    rw [nextIncoming,ha]
    have he : stateAt ω b k = reverseState (stateAt ω s (n-k)) := by
      have hr := stateAt_reverse_end ω (stateAt ω s (n-k)) k
      rw [← Retention.stateAt_add,Nat.sub_add_cancel hk.le] at hr
      exact hr
    rw [he,reverseState_reverseState]
    exact hfirst _ (Nat.sub_le _ _)

/-- An exterior terminal whose physical path visits the cell
determines a specific killed port of the actual exterior. -/
theorem physicalTerminal_has_killedPort (ω exterior : Environment d) (keep : Set (Site d))
    (s : State d) (hagree : ∀ z ∉ region, exterior z = ω z)
    (hkeep : ∀ z ∈ region, z ∈ keep) (hstart : s.1 ∉ keep)
    (hvisit : ∃ m, (stateAt ω s m).1 ∈ region) :
    ∃ (n : ℕ) (a : GridState region), outState region a = reverseState (stateAt ω s n) ∧
      (∀ k ≤ n, (stateAt ω s k).1 ∉ region) ∧
      physicalRouteWithin region exterior keep a = none := by
  let t := Nat.find hvisit
  have ht : (stateAt ω s t).1 ∈ region := Nat.find_spec hvisit
  have ht0 : 0 < t := by
    by_contra! h
    have ht' : t = 0 := by omega
    rw [ht',stateAt_zero] at ht
    exact hstart (hkeep _ ht)
  let n := t-1
  have he : n+1 = t := by omega
  have hfirst (k : ℕ) (hk : k ≤ n) : (stateAt ω s k).1 ∉ region :=
    Nat.find_min hvisit (by omega)
  refine ⟨n,_,rfl,hfirst,firstPhysicalEntry_kills region ω exterior keep s n hagree hkeep hstart
    (he.symm ▸ ht) hfirst⟩

/-- Terminal prefixes entering the same directed bond have the same
outer terminal if no intermediate bond is an outer terminal. This
distinguishes finite-box paths even if they connect outside the box. -/
theorem terminalPrefix_entry_injective {ω : Environment d} {kept : Set (PhysicalBond d)}
    {s t : State d} {i j : ℕ}
    (hs : physicalBond s ∉ kept) (ht : physicalBond t ∉ kept)
    (hi : ∀ k, 0 < k → k ≤ i → physicalBond (stateAt ω s k) ∈ kept)
    (hj : ∀ k, 0 < k → k ≤ j → physicalBond (stateAt ω t k) ∈ kept)
    (he : stateAt ω s i = stateAt ω t j) : s = t := by
  have hle {a b : State d} {n m : ℕ}
      (ha : physicalBond a ∉ kept)
      (hb : ∀ k, 0 < k → k ≤ m → physicalBond (stateAt ω b k) ∈ kept)
      (hnm : n ≤ m) (hab : stateAt ω a n = stateAt ω b m) : a = b := by
    have hback : a = stateAt ω b (m-n) := by
      apply stateAt_injective ω n
      change stateAt ω a n = stateAt ω (stateAt ω b (m-n)) n
      rw [← Retention.stateAt_add,Nat.sub_add_cancel hnm]
      exact hab
    by_cases h : n = m
    · simpa [h] using hback
    · exact False.elim (ha (hback.symm ▸ hb (m-n) (by omega) (Nat.sub_le _ _)))
  rcases le_total i j with h | h
  · exact hle hs hj h he
  · exact (hle ht hi h he.symm).symm

/-- A finite collection of genuine distinct outer terminal prefixes
produces at least that many killed ports of the erased central cell. -/
theorem terminalPrefixes_killedPorts_card {I : Type*} [Fintype I]
    (ω exterior : Environment d) (keep : Set (Site d)) (kept : Set (PhysicalBond d))
    (s : I ↪ State d) (time : I → ℕ)
    (hagree : ∀ z ∉ region, exterior z = ω z)
    (hkeep : ∀ z ∈ region, z ∈ keep)
    (hstart : ∀ i, (s i).1 ∉ keep)
    (hterm : ∀ i, physicalBond (s i) ∉ kept)
    (hinside : ∀ i k, 0 < k → k ≤ time i → physicalBond (stateAt ω (s i) k) ∈ kept)
    (hentry : ∀ i, (stateAt ω (s i) (time i+1)).1 ∈ region)
    (hfirst : ∀ i k, k ≤ time i → (stateAt ω (s i) k).1 ∉ region) :
    Fintype.card I ≤ (Finset.univ.filter
      (fun a : GridState region => physicalRouteWithin region exterior keep a = none)).card := by
  let a (i : I) : GridState region :=
    (⟨(reverseState (stateAt ω (s i) (time i))).1,by
      have he := nextIncoming_physical_site ω (s i) (time i)
      change (reverseState (stateAt ω (s i) (time i))).1 = _ at he
      exact he.symm ▸ hentry i⟩,(reverseState (stateAt ω (s i) (time i))).2)
  let K := Finset.univ.filter (fun a : GridState region => physicalRouteWithin region exterior keep a = none)
  let f (i : I) : ↥K := ⟨a i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    firstPhysicalEntry_kills region ω exterior keep (s i) (time i) hagree hkeep
      (hstart i) (hentry i) (hfirst i)⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    have hs := congrArg (fun z : ↥K => reverseState (outState region z.val)) he
    change reverseState (reverseState (stateAt ω (s i) (time i))) =
      reverseState (reverseState (stateAt ω (s j) (time j))) at hs
    rw [reverseState_reverseState,reverseState_reverseState] at hs
    exact s.injective (terminalPrefix_entry_injective (hterm i) (hterm j) (hinside i) (hinside j) hs)
  simpa using Fintype.card_le_of_injective f hf

/-- Actual distinct boundary terminals of the uncut enclosing box
whose trajectories visit the central cell before exit produce distinct
killed physical ports when that cell is erased. -/
theorem boxTerminals_killedPorts_card {I : Type*} [Fintype I]
    (outer : Finset (Site d)) (ω exterior : Environment d)
    (s : I ↪ BoxTerminal outer ∅)
    (hagree : ∀ z ∉ region, exterior z = ω z)
    (hsub : region ⊆ outer)
    (hvisit : ∀ i, ∃ m ≤ terminalLength ω (keptBonds_finite outer ∅) (s i).val,
      (stateAt ω (s i).val.val m).1 ∈ region) :
    Fintype.card I ≤ (Finset.univ.filter
      (fun a : GridState region => physicalRouteWithin region exterior (↑outer) a = none)).card := by
  let t : I ↪ State d := ⟨fun i => (s i).val.val,
    fun i j h => s.injective (Subtype.ext (Subtype.ext h))⟩
  have hout (i : I) : (t i).1 ∉ outer := by
    intro hi
    exact (s i).val.property (physicalBond_mem_keptBonds.mpr
      ⟨Set.notMem_empty _,hi,(s i).property⟩)
  have hex (i : I) : ∃ m, (stateAt ω (t i) m).1 ∈ region := by
    obtain ⟨m,_,hm⟩ := hvisit i
    exact ⟨m,hm⟩
  let m (i : I) := Nat.find (hex i)
  have hm (i : I) : (stateAt ω (t i) (m i)).1 ∈ region := Nat.find_spec (hex i)
  have hpos (i : I) : 0 < m i := by
    by_contra! hz
    have he : m i = 0 := by omega
    apply hout i
    apply hsub
    simpa only [he,stateAt_zero] using hm i
  let n (i : I) := m i-1
  have hn (i : I) : n i+1 = m i := Nat.sub_add_cancel (hpos i)
  apply terminalPrefixes_killedPorts_card region ω exterior (↑outer) (keptBonds outer ∅) t n
    hagree (fun _ hz => hsub hz) hout (fun i => (s i).val.property)
  · intro i k hk hkn
    have hmin : m i ≤ terminalLength ω (keptBonds_finite outer ∅) (s i).val := by
      obtain ⟨a,ha,hin⟩ := hvisit i
      exact (Nat.find_min' (hex i) hin).trans ha
    exact (terminalLength_spec ω (keptBonds_finite outer ∅) (s i).val).interior k hk (by
      have he := hn i
      omega)
  · intro i
    rw [hn i]
    exact hm i
  · intro i k hk
    exact Nat.find_min (hex i) (show k < m i from by have he := hn i; omega)

end LorentzMirror.Escape.RootLate
