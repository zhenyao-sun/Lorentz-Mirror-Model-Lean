import LorentzMirror.Escape.RootLate.SelectedTrialPhysical

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} (region : Finset (Site d))

private theorem outState_injective : Function.Injective (outState region) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun r : State d => r.2) h)

/-- Before a live linked decision, the physical trajectory has made a
directed return precisely when a positive linked query has returned to
the original incoming root bond. Any physical root return lies at an
interior query, including one at the current linked clock. -/
theorem linkedRootReturn_iff_physical (η : MarkedEnvironment d) (exterior : Environment d)
    (keep : Set (Site d)) (start a : GridState region) (s : State d) (N : ℕ)
    (hexterior : ∀ z ∉ region, exterior z = matchingField η z)
    (hstart : outState region start = nextIncoming (matchingField η) s 0)
    (ha : linkedState (physicalExteriorLinksWithin region exterior keep) start η N = some a) :
    let L := physicalExteriorLinksWithin region exterior keep
    let T := linkedPhysicalClock region η exterior keep start
    (∃ j, 0 < j ∧ j ≤ N ∧ linkedState L start η j = some start) ↔
    ∃ k, 0 < k ∧ k ≤ T N ∧ stateAt (matchingField η) s k = s := by
  intro L T
  let ω := matchingField η
  have hspec := linkedPhysicalClock_spec region η exterior keep start s hexterior hstart N a ha
  have hl : (linkedState L start η N).isSome = true := by simp [L,ha]
  have hr (k : ℕ) : nextIncoming ω s k = outState region start ↔ stateAt ω s k = s := by
    rw [hstart,nextIncoming,nextIncoming,stateAt_zero]
    constructor
    · intro he
      have hh := congrArg reverseState he
      simpa only [reverseState_reverseState] using hh
    · exact congrArg reverseState
  have hident (j : ℕ) (hj : j ≤ N) (h : nextIncoming ω s (T j) = outState region start) :
      linkedState L start η j = some start := by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (linkedState_live_earlier region L start η hj hl)
    have hb' := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j b hb).1
    have he := outState_injective region (hb'.trans h)
    rwa [he] at hb
  constructor
  · rintro ⟨j,hj,hjN,hrj⟩
    have hh := (linkedPhysicalClock_spec region η exterior keep start s hexterior hstart j start hrj).1
    have hpos : 0 < T j := by
      have h := linkedPhysicalClock_strict_before_live region η exterior keep start N hl hj hjN
      exact h
    have hle : T j ≤ T N := by
      rcases hjN.lt_or_eq with h | rfl
      · exact (linkedPhysicalClock_strict_before_live region η exterior keep start N hl h le_rfl).le
      · exact le_rfl
    exact ⟨T j,hpos,hle,(hr _).mp hh.symm⟩
  · rintro ⟨k,hk,hkN,hreturn⟩
    have hh := (hr k).mpr hreturn
    rcases hkN.lt_or_eq with hlt | he
    · have hsite : (nextIncoming ω s k).1 ∈ region := hh.symm ▸ start.1.property
      obtain ⟨j,hj,hT⟩ := hspec.2 k hlt hsite
      have hjpos : 0 < j := by
        by_contra! hz
        have he : j = 0 := Nat.eq_zero_of_le_zero hz
        subst j
        exact hk.ne' hT.symm
      exact ⟨j,hjpos,hj.le,hident j hj.le (by change T j = k at hT; simpa only [hT] using hh)⟩
    · have hn : 0 < N := by
        by_contra! hzero
        have hN : N = 0 := Nat.eq_zero_of_le_zero hzero
        subst N
        exact hk.ne' he
      exact ⟨N,hn,le_rfl,hident N le_rfl (he ▸ hh)⟩

/-- The actual search stop can be read at the linked decision
horizon: the links are still live, the initial incoming bond has
not returned, and the count of discovered marks obeys its cap. -/
def cappedRootLive (L : ExteriorLinks ↥region d) (start : GridState region)
    (N markCap : ℕ) : Set (MarkedEnvironment d) :=
  {η | (linkedState L start η N).isSome = true ∧
    (∀ j, 0 < j → j ≤ N → linkedState L start η j ≠ some start) ∧
    (linkedKnownMarks L start η N).card ≤ markCap}

theorem cappedRootLive_history (L : ExteriorLinks ↥region d) (start : GridState region)
    (N markCap : ℕ) : linkedHistoryEvent L start N (cappedRootLive region L start N markCap) := by
  intro η ξ h
  unfold cappedRootLive
  simp only [Set.mem_setOf_eq]
  rw [linkedState_history_eq L start h le_rfl,linkedKnownMarks_history_eq L start h]
  exact and_congr_right (fun _ => and_congr_left' (by
    refine forall_congr' fun j => ?_
    refine imp_congr_right fun _ => ?_
    exact imp_congr_right fun hj => by rw [linkedState_history_eq L start h hj]))

end LorentzMirror.Escape.RootLate
