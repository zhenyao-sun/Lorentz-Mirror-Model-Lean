import LorentzMirror.Escape.RootLate.SharpAttemptBlock
import LorentzMirror.Escape.RootLate.TrialOldHit

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} (region : Finset (Site d))

/-- While the actual physical decisions stay interior, each linked
step is one physical step in the same fixed exterior. -/
theorem linkedState_interior_advance (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (hkeep : ∀ z ∈ region, z ∈ keep)
    (start a : GridState region) (s : State d) (N t n : ℕ)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η N = some a)
    (ht : outState region a = nextIncoming (matchingField η) s t)
    (hinside : ∀ k ≤ n, (nextIncoming (matchingField η) s (t+k)).1 ∈ region) :
    ∃ b, linkedState (physicalExteriorLinksWithin region exterior keep) start η (N+n) = some b ∧
      outState region b = nextIncoming (matchingField η) s (t+n) := by
  let L := physicalExteriorLinksWithin region exterior keep
  induction n with
  | zero => exact ⟨a,by simpa using ha,by simpa using ht⟩
  | succ k ih =>
    obtain ⟨b,hb,hpos⟩ := ih (fun j hj => hinside j (hj.trans (Nat.le_succ _)))
    let c : GridState region := (b.1,(η b.1.val).2 b.2)
    have hc : outState region c = stateAt (matchingField η) s (t+k+1) := by
      rw [stateAt_succ]
      exact congrArg (fun r : State d => (r.1,(η r.1).2 r.2)) hpos
    have hc' : nextIncoming exterior (outState region c) 0 =
        nextIncoming (matchingField η) s (t+(k+1)) := by
      simp [nextIncoming,hc,Nat.add_assoc]
    have hm : (nextIncoming exterior (outState region c) 0).1 ∈ region := by
      rw [hc']
      exact hinside _ le_rfl
    let y : GridState region :=
      (⟨(nextIncoming exterior (outState region c) 0).1,hm⟩,(nextIncoming exterior (outState region c) 0).2)
    refine ⟨y,?_,hc'⟩
    change linkedState L start η (N+k+1) = some y
    rw [linkedState,hb,Option.bind_some]
    exact physicalRouteWithin_interior region exterior keep hkeep c hm

theorem seedEndpoint_eq_corner (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (len : Fin d → ℕ) (h : ∀ j, 0 < len j) :
    seedEndpoint x axis forward len = (seedOfLengths axis x forward len h).corner d := by
  funext i
  obtain ⟨j,rfl⟩ := axis.surjective i
  let q := seedOfLengths axis x forward len h
  change seedEndpoint x axis forward len (axis j) = q.corner d (q.axis j)
  rw [SeedTrial.corner_axis,ite_eq_left j.isLt]
  cases hj : forward j <;> simp [seedEndpoint,q,seedOfLengths,signedOffset,hj]

/-- A success in the selected cylinder takes exactly the sum of its
prescribed leg lengths plus the initial turn on the linked decision
clock. It delivers the actual incoming port and site of the
continuation used in the weighted seed atom law. -/
theorem linkedTrialSuccessAt_physical (hd : 2 ≤ d) (η : MarkedEnvironment d) (hη : ValidMarks η)
    (exterior : Environment d) (keep : Set (Site d)) (hkeep : ∀ z ∈ region, z ∈ keep)
    (start : GridState region) (s : State d) (N : ℕ) (low high : ℤ) (p : ℝ)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ high-low) :
    let L := physicalExteriorLinksWithin region exterior keep
    η ∈ linkedTrialSuccessAt hd L start N low high p →
    ∃ (a b : GridState region) (axis : Fin d ≃ Fin d) (len : Fin d → ℕ) (hpos : ∀ j, 0 < len j),
      linkedState L start η N = some a ∧
      axis = Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1 ∧
      (∀ j, len j ≤ 2*seedScale p) ∧
      cumulativeLength len d+1 ≤ 2*d*seedScale p+1 ∧
      linkedState L start η (N+(cumulativeLength len d+1)) = some b ∧
      let forward := fartherAxisSigns axis low high a.1.val
      let v := trialPort axis forward ⟨0,by omega⟩
      (∀ j, len j ∈ actualSeedLengths axis a.1.val forward (linkedOldLinePairs L start η N)
        (insert 0 (linkedKnownMarks L start η N)) p j) ∧
      η ∈ trialEvent axis a.1.val forward a.2.opposite ⟨0,by omega⟩ len hpos ∧
      b.1.val = seedEndpoint a.1.val axis forward len + v.displacement ∧ b.2 = v.opposite ∧
      ∀ j k, k ≤ len j → ∃ z, linkedState L start η (N+(cumulativeLength len j.val+k)) = some z ∧
        z.1.val = alongTrial axis a.1.val forward len hpos j k := by
  intro L he
  let T := linkedPhysicalClock region η exterior keep start
  obtain ⟨a,ha,len,hlen,hpos,htrial⟩ := he
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let x := a.1.val
  let forward := fartherAxisSigns axis low high x
  let first : Fin d := ⟨0,by omega⟩
  let v := trialPort axis forward first
  let ω := matchingField η
  let u : State d := (x - a.2.opposite.displacement,a.2.opposite)
  have hlen' (j : Fin d) : len j ≤ 2*seedScale p :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hlen j)).1).2
  have hx := (hregion _).mp a.1.property
  have hpre : outState region a = nextIncoming ω s (T N) :=
    (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart N a ha).1
  have hu : stateAt ω s (T N) = u := by
    have hp := congrArg reverseState hpre
    rw [nextIncoming,reverseState_reverseState] at hp
    exact hp.symm.trans (by simp [u,x,outState,reverseState,sub_eq_add_neg])
  have hroom := trialContinuation_room (by omega : 0 < d) axis low high x hx (seedScale p)
    hwidth len hpos hlen'
  have hend : stateAt ω u (1+cumulativeLength len d) =
      (seedEndpoint x axis forward len,v) := by
    rw [seedEndpoint_eq_corner axis x forward len hpos]
    exact trial_frozenEndpoint (by omega) axis x forward a.2.opposite len hpos η htrial
      (fun z hb => hη z hb)
  have hi (k : ℕ) (hk : k ≤ cumulativeLength len d+1) :
      (nextIncoming ω s (T N+k)).1 ∈ region := by
    rw [nextIncoming,Retention.stateAt_add,hu]
    cases k with
    | zero =>
      change (nextIncoming ω u 0).1 ∈ region
      simpa [nextIncoming,u,reverseState,x] using a.1.property
    | succ k =>
      by_cases hlt : k < cumulativeLength len d
      · obtain ⟨j,r,hr,hr',he'⟩ := cumulativeLength_cover len (show 0 < k+1 by omega)
          (show k+1 ≤ cumulativeLength len d by omega)
        have hf := trial_frozenFlight (by omega : 0 < d) axis x forward a.2.opposite
          len hpos η htrial hη j r hr'
        change (nextIncoming ω u (k+1)).1 ∈ region
        rw [nextIncoming_physical_site]
        have ht : k+1+1 = 1+cumulativeLength len j.val+r := by omega
        rw [ht,hf]
        exact (hregion _).mpr (trialQueries_inBox axis low high x hx (seedScale p)
          hwidth len hpos hlen' j r hr')
      · have hke : k = cumulativeLength len d := by omega
        rw [hke,show cumulativeLength len d+1 = 1+cumulativeLength len d by omega,hend]
        change (seedEndpoint x axis forward len+v.displacement) ∈ region
        rw [seedEndpoint_eq_corner axis x forward len hpos]
        exact (hregion _).mpr hroom.1
  obtain ⟨b,hb,hb'⟩ := linkedState_interior_advance region η exterior keep hkeep start a s N
    (T N) (cumulativeLength len d+1) ha hpre hi
  have hlenSum : cumulativeLength len d+1 ≤ 2*d*seedScale p+1 := by
    have hsum : cumulativeLength len d ≤ ∑ _ ∈ Finset.range d, 2*seedScale p := by
      unfold cumulativeLength
      exact Finset.sum_le_sum (fun j hj => by
        have hl := hlen' ⟨j,Finset.mem_range.mp hj⟩
        simpa [Finset.mem_range.mp hj] using hl)
    have hsum' : (∑ _ ∈ Finset.range d,2*seedScale p) = 2*d*seedScale p := by
      simp
      ring
    rw [hsum'] at hsum
    omega
  refine ⟨a,b,axis,len,hpos,ha,rfl,hlen',hlenSum,hb,hlen,htrial,?_,?_,?_⟩
  · rw [nextIncoming,Retention.stateAt_add,hu,show cumulativeLength len d+1 = 1+cumulativeLength len d by omega,
      hend] at hb'
    exact congrArg Prod.fst hb'
  · rw [nextIncoming,Retention.stateAt_add,hu,show cumulativeLength len d+1 = 1+cumulativeLength len d by omega,
      hend] at hb'
    exact congrArg Prod.snd hb'
  · intro j k hk
    have hstep : cumulativeLength len j.val+k ≤ cumulativeLength len d := by
      have h := cumulativeLength_succ len j
      have hm : cumulativeLength len (j.val+1) ≤ cumulativeLength len d := by
        unfold cumulativeLength
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.isLt)
          (fun _ _ _ => Nat.zero_le _)
      omega
    obtain ⟨z,hz,hz'⟩ := linkedState_interior_advance region η exterior keep hkeep start a s N (T N)
      (cumulativeLength len j.val+k) ha hpre (fun r hr => hi r (by omega))
    refine ⟨z,hz,?_⟩
    have hsite := congrArg Prod.fst hz'
    rw [nextIncoming_physical_site,
      show T N+(cumulativeLength len j.val+k)+1 = T N+(1+cumulativeLength len j.val+k) by omega,
      Retention.stateAt_add,hu,
      trial_frozenFlight (by omega : 0 < d) axis x forward a.2.opposite len hpos η htrial hη j k hk] at hsite
    exact hsite

/-- The completed trial fits in the short block, and a prescribed
additional continuation fits in a long block of width twice its cap.
The bounds use the same clock and the same successful trial length. -/
theorem selectedTrial_fits_both_blocks (d start selected duration L M : ℕ)
    (hL : 0 < L) (hsel : selected < start+L) (hduration : duration ≤ 2*d*L+1)
    (hM : (2*d+3)*L ≤ M) :
    selected+duration < start+(2*d+4)*L ∧
      selected+duration+M < start+2*M := by
  rw [show (2*d+4)*L = 2*d*L+4*L by ring]
  rw [show (2*d+3)*L = 2*d*L+3*L by ring] at hM
  omega

/-- The successful trial is testable within its allotted block time.
On valid physical environments, its seed, blanks and marked endpoints
are read in the linked history by the prescribed deadline. -/
theorem linkedTrialSuccessAt_replay (hd : 2 ≤ d) (η ξ : MarkedEnvironment d) (hη : ValidMarks η)
    (exterior : Environment d) (keep : Set (Site d)) (hkeep : ∀ z ∈ region, z ∈ keep)
    (start : GridState region) (s : State d) (N : ℕ) (low high : ℤ) (p : ℝ)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox low high z)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ high-low) :
    let L := physicalExteriorLinksWithin region exterior keep
    linkedHistory L start η ξ (N+(2*d*seedScale p+1)) →
    η ∈ linkedTrialSuccessAt hd L start N low high p →
    ξ ∈ linkedTrialSuccessAt hd L start N low high p := by
  intro L hh hs
  obtain ⟨a,b,axis,len,hpos,ha,rfl,hlen,hbound,_,hallowed,htrial,_,_,hvisits⟩ :=
    linkedTrialSuccessAt_physical region hd η hη exterior keep hkeep start s N low high p
      hregion hexterior hstart hwidth hs
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let forward := fartherAxisSigns axis low high a.1.val
  have his (k : ℕ) (hk : k < N+(2*d*seedScale p+1)) (z : GridState region)
      (hz : linkedState L start η k = some z) :
      linkedState L start ξ k = some z ∧ η z.1.val = ξ z.1.val := by
    have hz' := (linkedState_history_eq L start hh hk.le).symm.trans hz
    have hanswer := hh k hk
    rw [linkedAnswer,linkedAnswer,hz,hz'] at hanswer
    exact ⟨hz',hanswer⟩
  obtain ⟨ha',hseed⟩ := his N (by omega) a ha
  refine ⟨a,ha',?_⟩
  rw [← linkedTrialFamily_history_eq hd L start a N low high p (fun k hk => hh k (by omega))]
  refine ⟨len,hallowed,hpos,?_⟩
  have hsite (j : Fin d) (k : ℕ) (hk : k ≤ len j) :
      η (alongTrial axis a.1.val forward len hpos j k) =
        ξ (alongTrial axis a.1.val forward len hpos j k) := by
    obtain ⟨z,hz,hz'⟩ := hvisits j k hk
    have hsum : cumulativeLength len j.val+k ≤ cumulativeLength len d := by
      have h := cumulativeLength_succ len j
      have hh' : cumulativeLength len (j.val+1) ≤ cumulativeLength len d := by
        unfold cumulativeLength
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.isLt)
          (fun _ _ _ => Nat.zero_le _)
      omega
    have he := (his _ (by omega) z hz).2
    rwa [hz'] at he
  exact ⟨hseed ▸ htrial.1,(fun j => hsite j (len j) le_rfl ▸ htrial.2.1 j),
    fun j k hk hk' => hsite j k hk'.le ▸ htrial.2.2 j k hk hk'⟩

end LorentzMirror.Escape.RootLate
