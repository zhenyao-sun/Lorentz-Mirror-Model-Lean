import LorentzMirror.Escape.RootLate.PhysicalLinkedWindow
import LorentzMirror.Escape.RootLate.LinkedSeedEligibility
import LorentzMirror.Escape.RootLate.LineQueryBudget

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (region : Finset (Site d))

/-- Additional physical decisions beyond the first step until a
routed outgoing bond reaches its next interior arrival. -/
noncomputable def exteriorDelay (ω : Environment d) (a : GridState region) : ℕ :=
  if h : ∃ n, (nextIncoming ω (outState region a) n).1 ∈ region
  then Nat.find h else 0

theorem physicalRoute_delay_spec (ω : Environment d) (keep : Set (Site d))
    (a b : GridState region) (h : physicalRouteWithin region ω keep a = some b) :
    outState region b = nextIncoming ω (outState region a) (exteriorDelay region ω a) ∧
      ∀ k < exteriorDelay region ω a, (nextIncoming ω (outState region a) k).1 ∉ region := by
  unfold physicalRouteWithin at h
  split at h
  next he =>
    split at h
    · rw [exteriorDelay,dif_pos he]
      unfold physicalRoute at h
      rw [dif_pos he] at h
      exact ⟨congrArg (outState region) (Option.some.inj h).symm,
        fun k hk => Nat.find_min he hk⟩
    · cases h
  · cases h

variable (η : MarkedEnvironment d) (exterior : Environment d)
  (keep : Set (Site d)) (start : GridState region)

noncomputable def linkedPhysicalClock : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let t := linkedPhysicalClock n
    match linkedState (physicalExteriorLinksWithin region exterior keep) start η n with
    | none => t
    | some a => t+1+exteriorDelay region (matchingField η) (a.1,(η a.1.val).2 a.2)

theorem linkedState_live_earlier
    (L : ExteriorLinks ↥region d) (s : GridState region)
    (η : MarkedEnvironment d) {n j : ℕ} (hj : j ≤ n)
    (hn : (linkedState L s η n).isSome = true) :
    (linkedState L s η j).isSome = true := by
  induction n with
  | zero =>
    have he : j = 0 := by omega
    simpa [he] using hn
  | succ n ih =>
    by_cases he : j = n+1
    · simpa [he] using hn
    · apply ih (by omega)
      cases h : linkedState L s η n with
      | some a => rfl
      | none => simp [linkedState,h] at hn

/-- The linked clock samples the original physical trajectory at
successive interior arrivals, and skips only exterior sites. -/
theorem linkedPhysicalClock_spec (s : State d)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (n : ℕ) (a : GridState region)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some a) :
    outState region a = nextIncoming (matchingField η) s
        (linkedPhysicalClock region η exterior keep start n) ∧
      ∀ t < linkedPhysicalClock region η exterior keep start n,
        (nextIncoming (matchingField η) s t).1 ∈ region →
          ∃ j < n, linkedPhysicalClock region η exterior keep start j = t := by
  let L := physicalExteriorLinksWithin region exterior keep
  let ω := matchingField η
  let T := linkedPhysicalClock region η exterior keep start
  induction n generalizing a with
  | zero =>
    change some start = some a at ha
    cases ha
    exact ⟨hstart,by simp [T,linkedPhysicalClock]⟩
  | succ n ih =>
    change (linkedState L start η n).bind (fun b => L.move (b.1,(η b.1.val).2 b.2)) = _ at ha
    cases hb : linkedState L start η n with
    | none => simp [hb] at ha
    | some b =>
      rw [hb,Option.bind_some] at ha
      have ⟨hbpos,hbefore⟩ := ih b hb
      let out : GridState region := (b.1,(η b.1.val).2 b.2)
      have hout : outState region out = stateAt ω s (T n+1) := by
        have hp := congrArg (fun a : State d => (a.1,ω a.1 a.2)) hbpos
        rw [stateAt_succ]
        exact hp
      change physicalRouteWithin region exterior keep out = some a at ha
      rw [physicalRouteWithin_congr region exterior keep ω (fun z hz => (hexterior z hz).symm)] at ha
      obtain ⟨hpos,hskip⟩ := physicalRoute_delay_spec region ω keep out a ha
      have hclock : T (n+1) = T n+1+exteriorDelay region ω out := by
        simp only [T,linkedPhysicalClock,show linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some b from hb,out,ω]
      refine ⟨?_,?_⟩
      · change outState region a = nextIncoming ω s (T (n+1))
        rw [hclock,hpos,nextIncoming,hout,← Retention.stateAt_add]
        rfl
      · intro t ht htin
        by_cases ht₀ : t < T n
        · obtain ⟨j,hj,hjt⟩ := hbefore t ht₀ htin
          exact ⟨j,hj.step,hjt⟩
        · by_cases ht₁ : t = T n
          · exact ⟨n,Nat.lt_succ_self _,ht₁.symm⟩
          · exfalso
            change t < T (n+1) at ht
            have ht₂ : t = T n+1+(t-(T n+1)) := by omega
            have hd : t-(T n+1) < exteriorDelay region ω out := by rw [hclock] at ht; omega
            apply hskip _ hd
            unfold nextIncoming at htin ⊢
            rw [hout,← Retention.stateAt_add,← ht₂]
            exact htin


theorem linkedPhysicalClock_strict_before_live (n : ℕ)
    (hlive : (linkedState (physicalExteriorLinksWithin region exterior keep) start η n).isSome = true)
    {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    linkedPhysicalClock region η exterior keep start i <
      linkedPhysicalClock region η exterior keep start j := by
  let T := linkedPhysicalClock region η exterior keep start
  let L := physicalExteriorLinksWithin region exterior keep
  have hs (k : ℕ) (hk : k < n) : T k < T (k+1) := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp
      (linkedState_live_earlier region L start η hk.le hlive)
    change T k < linkedPhysicalClock region η exterior keep start (k+1)
    rw [linkedPhysicalClock,show linkedState (physicalExteriorLinksWithin region exterior keep) start η k =
      some a from ha]
    change T k < T k+1+exteriorDelay region (matchingField η) (a.1,(η a.1.val).2 a.2)
    omega
  have hmono (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) : T i ≤ T j := by
    induction j generalizing i with
    | zero =>
      have he : i = 0 := by omega
      simp [he]
    | succ j ih =>
      by_cases he : i = j+1
      · simp [he]
      · exact (ih i (by omega) (by omega)).trans (hs j (by omega)).le
  exact (hs i (by omega)).trans_le (hmono (i+1) j (by omega) hjn)

theorem nextIncoming_physical_site (ω : Environment d) (s : State d) (k : ℕ) :
    (nextIncoming ω s k).1 = (stateAt ω s (k+1)).1 := by
  rw [stateAt_succ]
  rfl

/-- Every interior decision before the endpoint of a live linked
window occurs at exactly one of its linked query indices. -/
theorem linkedClock_interiorTimes_image (s : State d) (low high : ℤ)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (n : ℕ) (a : GridState region)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some a) :
    let T := linkedPhysicalClock region η exterior keep start
    interiorTimes η s low high (T n+1) = (Finset.range n).image (fun j => T j+1) := by
  intro T
  let L := physicalExteriorLinksWithin region exterior keep
  have hlive : (linkedState L start η n).isSome = true := by simp [L,ha]
  ext k
  constructor
  · intro hk
    obtain ⟨hkN,hk0,hkbox⟩ := Finset.mem_filter.mp hk
    have hk' : k < T n+1 := Finset.mem_range.mp hkN
    let t := k-1
    have he : t+1 = k := by omega
    have ht : t < T n := by omega
    have hm : (nextIncoming (matchingField η) s t).1 ∈ region := by
      rw [nextIncoming_physical_site,he,hregion]
      exact hkbox
    obtain ⟨j,hj,hT⟩ := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart n a ha).2 t ht hm
    change T j = t at hT
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,by rw [hT,he]⟩
  · intro hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_range.mp hj
    have hT := linkedPhysicalClock_strict_before_live region η exterior keep start n hlive hj' le_rfl
    change T j < T n at hT
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (linkedState_live_earlier region L start η hj'.le hlive)
    have hpos := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j b hb).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,?_⟩
    change inCoordinateBox low high (stateAt (matchingField η) s (T j+1)).1
    rw [← hregion,← nextIncoming_physical_site,← hpos]
    exact b.1.property

end LorentzMirror.Escape.RootLate
