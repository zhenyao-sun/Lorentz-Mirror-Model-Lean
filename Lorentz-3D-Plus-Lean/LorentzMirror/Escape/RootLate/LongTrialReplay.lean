import LorentzMirror.Escape.RootLate.LongTrialContraction
import LorentzMirror.Escape.RootLate.ShortRootPhysicalBlock

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}

/-- A live suffix of the same linked walk is an exact port execution. -/
theorem linkedState_live_suffix_execute (L : ExteriorLinks ↥region d)
    (start a b : GridState region) (η : MarkedEnvironment d) (N n : ℕ)
    (ha : linkedState L start η N = some a) (hb : linkedState L start η (N+n) = some b) :
    ∃ w : List (Port d), w.length = n ∧ execute Subtype.val L η a w = some b := by
  induction n generalizing N a with
  | zero =>
    rw [Nat.add_zero,ha,Option.some.injEq] at hb
    subst b
    exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    have hl : (linkedState L start η (N+(n+1))).isSome = true := by simp [hb]
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp
      (linkedState_live_earlier region L start η (show N+1 ≤ N+(n+1) by omega) hl)
    have hmove : L.move (a.1,(η a.1.val).2 a.2) = some c := by
      simpa only [linkedState,ha,Option.bind_some] using hc
    have hb' : linkedState L start η (N+1+n) = some b := by
      rwa [show N+1+n = N+(n+1) by omega]
    obtain ⟨w,hw,he⟩ := ih c (N+1) hc hb'
    let r := (η a.1.val).2 a.2
    exact ⟨r::w,by simp [hw],by simp [execute,r,hmove,he]⟩

/-- A certified successful trial followed by continued linked liveness
through the long deadline lies in the frozen survivor event of the
original selected cylinder. Only a finite prefix is read. -/
theorem certifiedTrial_live_long_survives (hd : 2 ≤ d) (exterior : Environment d)
    (keep : Set (Site d)) (hkeep : ∀ z ∈ region, z ∈ keep)
    (start a : GridState region) (s : State d) (N n deadline : ℕ) (lo hi : ℤ) (p : ℝ)
    (hregion : ∀ z, z ∈ region ↔ inCoordinateBox lo hi z)
    (hstart : outState region start = reverseState s)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ hi-lo)
    (hdeadline : N+(2*d*seedScale p+1)+n ≤ deadline)
    (η ξ : MarkedEnvironment d) :
    let L := physicalExteriorLinksWithin region exterior keep
    ξ ∈ linkedRecord L start (linkedAnswer L start η) N →
    linkedState L start η N = some a →
    ξ ∈ certifiedTrialSuccessAt region hd exterior keep start N lo hi p →
    (linkedState L start ξ deadline).isSome = true →
    ξ ∈ linkedSuccessfulSurvivor hd L start a η N lo hi p n := by
  intro L hrecord ha hcert hlive
  obtain ⟨ζ,hv,he,hh,hs⟩ := hcert
  obtain ⟨a',b,axis,len,hpos,hζ,rfl,hlen,hbound,hb,hallowed,htrial,hsite,hport,hvisits⟩ :=
    linkedTrialSuccessAt_physical region hd ζ hv exterior keep hkeep start s N lo hi p
      hregion he hstart hwidth hs
  have hξh := (linkedActualRecord_iff_history L start η ξ N).mp hrecord
  have hζη : linkedHistory L start ζ η N :=
    fun k hk => (hh k (hk.trans_le (Nat.le_add_right _ _))).trans (hξh k hk)
  have hζ' := (linkedState_history_eq L start hζη le_rfl).symm.trans hζ
  have hae := Option.some.inj (ha.symm.trans hζ')
  subst a'
  have hξb := (linkedState_history_eq L start hh (by omega :
    N+(cumulativeLength len d+1) ≤ N+(2*d*seedScale p+1))).symm.trans hb
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (linkedState_live_earlier region L start ξ
    (show N+(cumulativeLength len d+1)+n ≤ deadline by omega) hlive)
  obtain ⟨w,hw,hExec⟩ := linkedState_live_suffix_execute L start b c ξ _ _ hξb hc
  let axis := Equiv.swap (⟨d-1,by omega⟩ : Fin d) a.2.1
  let forward := fartherAxisSigns axis lo hi a.1.val
  have ht : ξ ∈ trialEvent axis a.1.val forward a.2.opposite ⟨0,by omega⟩ len hpos := by
    have hanswer (m : ℕ) (hm : m < N+(2*d*seedScale p+1)) (y : GridState region)
        (hy : linkedState L start ζ m = some y) : ζ y.1.val = ξ y.1.val := by
      have hEq := hh m hm
      have hy' := (linkedState_history_eq L start hh hm.le).symm.trans hy
      change (linkedState L start ζ m).elim _ _ = (linkedState L start ξ m).elim _ _ at hEq
      rwa [hy,hy'] at hEq
    have hz := hanswer N (by omega) a hζ
    have hleg (j : Fin d) (k : ℕ) (hk : k ≤ len j) :
      ζ (alongTrial axis a.1.val forward len hpos j k) =
        ξ (alongTrial axis a.1.val forward len hpos j k) := by
      obtain ⟨z,hz',hzloc⟩ := hvisits j k hk
      have hsum : cumulativeLength len j.val+k ≤ cumulativeLength len d := by
        have h := cumulativeLength_succ len j
        have hh' : cumulativeLength len (j.val+1) ≤ cumulativeLength len d := by
          unfold cumulativeLength
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.isLt)
            (fun _ _ _ => Nat.zero_le _)
        omega
      have heq := hanswer _ (by omega) z hz'
      rwa [hzloc] at heq
    exact ⟨hz ▸ htrial.1,(fun j => hleg j (len j) le_rfl ▸ htrial.2.1 j),
      fun j k hk hk' => hleg j k hk'.le ▸ htrial.2.2 j k hk hk'⟩
  have hallowed' (j : Fin d) : len j ∈ actualSeedLengths axis a.1.val forward
      (linkedOldLinePairs L start η N) (insert 0 (linkedKnownMarks L start η N)) p j := by
    have h := hallowed j
    change len j ∈ actualSeedLengths axis a.1.val forward
      (linkedOldLinePairs L start ζ N) (insert 0 (linkedKnownMarks L start ζ N)) p j at h
    simpa only [linkedOldLinePairs,linkedUsedRows_history_eq L start hζη,
      linkedKnownMarks_history_eq L start hζη] using h
  refine ⟨len,hpos,b,hallowed',hsite,hport,?_⟩
  refine ⟨?_,w,hw,by simpa [hExec]⟩
  rw [successfulSeedRecord_event,linkedDepartureCylinder_event]
  exact ⟨hrecord,ht⟩

end LorentzMirror.Escape.RootLate
