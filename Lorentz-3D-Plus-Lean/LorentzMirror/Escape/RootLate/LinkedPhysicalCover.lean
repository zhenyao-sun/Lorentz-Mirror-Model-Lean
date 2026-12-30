import LorentzMirror.Escape.RootLate.LinkedPhysicalClock

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} (region : Finset (Site d))

/-- A kept physical prefix ending at an interior arrival is represented
by the linked dynamics, with exactly the original physical clock. -/
theorem linkedPhysicalClock_cover (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (start : GridState region) (s : State d) (N : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (hN : (nextIncoming (matchingField η) s N).1 ∈ region)
    (hkeep : ∀ t ≤ N, (nextIncoming (matchingField η) s t).1 ∈ keep) :
    ∃ n ≤ N, ∃ a, linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some a ∧
      linkedPhysicalClock region η exterior keep start n = N := by
  let ω := matchingField η
  let L := physicalExteriorLinksWithin region exterior keep
  let T := linkedPhysicalClock region η exterior keep start
  suffices ∀ fuel t j a, N-t ≤ fuel → t ≤ N → linkedState L start η j = some a →
      T j = t → j ≤ t → ∃ n ≤ N, ∃ b, linkedState L start η n = some b ∧ T n = N by
    exact this N 0 0 start (by omega) (Nat.zero_le _) rfl rfl (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro t j a hF ht ha hj hjt
    have htN : t = N := by omega
    exact ⟨j,by omega,a,ha,hj.trans htN⟩
  | succ fuel ih =>
    intro t j a hF ht ha hj hjt
    by_cases htN : t = N
    · exact ⟨j,by omega,a,ha,hj.trans htN⟩
    let b : GridState region := (a.1,(η a.1.val).2 a.2)
    have hpos := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j a ha).1
    change outState region a = nextIncoming ω s (T j) at hpos
    have hb : outState region b = stateAt ω s (t+1) := by
      rw [hj] at hpos
      rw [stateAt_succ]
      exact congrArg (fun q : State d => (q.1,ω q.1 q.2)) hpos
    have he (k : ℕ) : nextIncoming ω (outState region b) k = nextIncoming ω s (t+1+k) := by
      unfold nextIncoming
      rw [hb,← Retention.stateAt_add]
    have hE : ∃ k, (nextIncoming ω (outState region b) k).1 ∈ region := by
      refine ⟨N-(t+1),?_⟩
      rwa [he,Nat.add_sub_of_le (by omega)]
    have hD : Nat.find hE ≤ N-(t+1) := Nat.find_min' hE (by
      rwa [he,Nat.add_sub_of_le (by omega)])
    let c : GridState region := (⟨_,Nat.find_spec hE⟩,
      (nextIncoming ω (outState region b) (Nat.find hE)).2)
    have hr : physicalRouteWithin region ω keep b = some c := by
      rw [physicalRouteWithin,dif_pos hE,if_pos,physicalRoute,dif_pos hE]
      intro k hk
      rw [he]
      exact hkeep _ (by omega)
    have ha' : linkedState L start η (j+1) = some c := by
      change (linkedState L start η j).bind (fun a => L.move (a.1,(η a.1.val).2 a.2)) = _
      rw [ha,Option.bind_some]
      change physicalRouteWithin region exterior keep b = _
      rw [physicalRouteWithin_congr region exterior keep ω (fun z hz => (hexterior z hz).symm)]
      exact hr
    have hclk : T (j+1) = t+1+Nat.find hE := by
      change linkedPhysicalClock region η exterior keep start (j+1) = _
      rw [linkedPhysicalClock,show linkedState (physicalExteriorLinksWithin region exterior keep) start η j =
        some a from ha]
      change T j+1+exteriorDelay region ω b = _
      rw [hj,exteriorDelay,dif_pos hE]
    exact ih (t+1+Nat.find hE) (j+1) c (by omega) (by omega) ha' hclk (by omega)

/-- A physical interval of consecutive interior arrivals is represented
by equally many consecutive linked indices. -/
theorem linkedPhysicalClock_final_interval (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (start a : GridState region) (s : State d) (n R : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η n = some a)
    (hR : R ≤ linkedPhysicalClock region η exterior keep start n)
    (hinside : ∀ t, linkedPhysicalClock region η exterior keep start n-R ≤ t →
      t ≤ linkedPhysicalClock region η exterior keep start n →
        (nextIncoming (matchingField η) s t).1 ∈ region) :
    let T := linkedPhysicalClock region η exterior keep start
    R ≤ n ∧ ∀ k ≤ R, T (n-k) = T n-k := by
  intro T
  let L := physicalExteriorLinksWithin region exterior keep
  have hl : (linkedState L start η n).isSome = true := by simp [L,ha]
  have hstrict {i j : ℕ} (h : i < j) (hj : j ≤ n) : T i < T j :=
    linkedPhysicalClock_strict_before_live region η exterior keep start n hl h hj
  have hspec := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart n a ha).2
  change R ≤ T n at hR
  change ∀ t, T n-R ≤ t → t ≤ T n →
    (nextIncoming (matchingField η) s t).1 ∈ region at hinside
  change ∀ t < T n, (nextIncoming (matchingField η) s t).1 ∈ region →
    ∃ j < n, T j = t at hspec
  have step (k : ℕ) (hk : k ≤ R) : k ≤ n ∧ T (n-k) = T n-k := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hkn,hclock⟩ := ih (by omega)
      obtain ⟨j,hjn,hj⟩ := hspec (T n-(k+1)) (by omega)
        (hinside _ (by omega) (by omega))
      change T j = T n-(k+1) at hj
      have hjlt : j < n-k := by
        by_contra! h
        rcases h.lt_or_eq with h | h
        · have := hstrict h hjn.le
          omega
        · rw [h] at hclock
          omega
      have he : j+1 = n-k := by
        by_contra! h
        have hm := hstrict (show j+1 < n-k by omega) (Nat.sub_le _ _)
        have hs : T j < T (j+1) := hstrict (Nat.lt_succ_self j) (show j+1 ≤ n by omega)
        omega
      exact ⟨by omega,by simpa only [show n-(k+1) = j by omega] using hj⟩
  exact ⟨(step R le_rfl).1,fun k hk => (step k hk).2⟩

end LorentzMirror.Escape.RootLate
