import LorentzMirror.Escape.RootLate.TrialSites
import LorentzMirror.Escape.RootLate.PhysicalSeedAxes
import LorentzMirror.Escape.RootLate.OldHitDeficit

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

/-- Every positive trial time belongs to one of the prescribed legs. -/
theorem cumulativeLength_cover {d : ℕ} (len : Fin d → ℕ) {t : ℕ}
    (ht : 0 < t) (hbound : t ≤ cumulativeLength len d) :
    ∃ j : Fin d, ∃ k : ℕ, 0 < k ∧ k ≤ len j ∧ t = cumulativeLength len j.val + k := by
  let P := fun n => t ≤ cumulativeLength len n
  have he : ∃ n, P n := ⟨d,hbound⟩
  have hbound' := Nat.find_min' he hbound
  have hspec := Nat.find_spec he
  have hpos : 0 < Nat.find he := by
    by_contra! h
    have hn : Nat.find he = 0 := by omega
    change t ≤ cumulativeLength len (Nat.find he) at hspec
    rw [hn] at hspec
    have hh : t ≤ 0 := by simpa [cumulativeLength] using hspec
    omega
  let j : Fin d := ⟨Nat.find he-1,by omega⟩
  have hJ : j.val + 1 = Nat.find he := by dsimp [j]; omega
  have hlo : cumulativeLength len j.val < t :=
    lt_of_not_ge (Nat.find_min he (by dsimp [j]; omega))
  have hhi : t ≤ cumulativeLength len j.val + len j := by
    rw [← cumulativeLength_succ,hJ]
    exact hspec
  exact ⟨j,t-cumulativeLength len j.val,by omega,by omega,by omega⟩

theorem cumulativeLength_leg_lt {d : ℕ} (len : Fin d → ℕ) (h : ∀ j, 0 < len j)
    (j : Fin d) : cumulativeLength len j.val < cumulativeLength len d := by
  have hm : cumulativeLength len (j.val+1) ≤ cumulativeLength len d := by
    unfold cumulativeLength
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.isLt)
      (fun _ _ _ => Nat.zero_le _)
  rw [cumulativeLength_succ] at hm
  have hj := h j
  omega

/-- Seed eligibility and the first new coordinate prevent a hit of
the old set throughout the entire actual frozen trial. -/
theorem trial_walk_avoids_old {d : ℕ} (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (incoming : Port d) (len : Fin d → ℕ)
    (h : ∀ j, 0 < len j) (η : MarkedEnvironment d) (hη : ValidMarks η)
    (htrial : η ∈ trialEvent axis x forward incoming ⟨0,hd⟩ len h)
    (old : Set (Site d))
    (hfirst : ∀ z ∈ old, (∀ i ≠ axis ⟨0,hd⟩, z i = x i) → z = x)
    (hcoord : ∀ z ∈ old, z (axis ⟨0,hd⟩) ≠ seedEndpoint x axis forward len (axis ⟨0,hd⟩))
    (t : ℕ) (ht : 0 < t) (hbound : t ≤ cumulativeLength len d) :
    (walk (x,trialPort axis forward ⟨0,hd⟩) η t).1 ∉ old := by
  obtain ⟨j,k,hk,hkl,rfl⟩ := cumulativeLength_cover len ht hbound
  let q : FlightQuery len := ⟨j,⟨k-1,by omega⟩⟩
  have hq := trial_positive_queries_avoid_old hd axis x forward len h old hfirst hcoord q
  have hstate := trial_frozenFlight hd axis x forward incoming len h η htrial hη j k hkl
  have hstart : stateAt (matchingField η) (x-incoming.displacement,incoming) 1 =
      (x,trialPort axis forward ⟨0,hd⟩) := by
    change step (matchingField η) (x-incoming.displacement,incoming) = _
    simp only [step,sub_add_cancel]
    exact Prod.ext rfl htrial.1.2
  rw [Nat.add_assoc,Retention.stateAt_add,hstart] at hstate
  have hsite := congrArg (fun a : State d => a.1) hstate
  rw [show (walk (x,trialPort axis forward ⟨0,hd⟩) η (cumulativeLength len j.val+k)).1 = _
    from hsite]
  simpa [querySite,q,show k-1+1 = k by omega] using hq


/-- A successful physical trial followed by its first hit of the old
set forces a deficit of two in dimension at least three. -/
theorem trial_firstOldHit_deficit {d N : ℕ} (hd : 3 ≤ d) (axis : Fin d ≃ Fin d)
    (x : Site d) (forward : Fin d → Bool) (incoming : Port d) (len : Fin d → ℕ)
    (h : ∀ j, 0 < len j) (η : MarkedEnvironment d) (hη : ValidMarks η)
    (htrial : η ∈ trialEvent axis x forward incoming ⟨0,by omega⟩ len h)
    (A : Finset (Site d))
    (hxA : x ∈ A) (hN : 0 < N)
    (hline : ∀ z ∈ A, (∀ i ≠ axis ⟨0,by omega⟩, z i = x i) → z = x)
    (hcoord : ∀ z ∈ A, z (axis ⟨0,by omega⟩) ≠
      seedEndpoint x axis forward len (axis ⟨0,by omega⟩)) :
    let s : State d := (x,trialPort axis forward ⟨0,by omega⟩)
    (∀ t, 0 < t → t < N → (walk s η t).1 ∉ A) →
    (walk s η N).1 ∈ A →
    deficit (recorded A (compressedPoint s η N) (compressedLength s η N)) ≥ deficit A + 2 := by
  intro s hold hend
  have hlen : cumulativeLength len d < N := by
    by_contra! he
    exact trial_walk_avoids_old (by omega) axis x forward incoming len h η hη htrial A
      hline hcoord N hN he hend
  have hfirst (t : ℕ) (ht : 0 < t) (htN : t < N) : walk s η t ≠ s := by
    intro he
    exact hold t ht htN ((congrArg Prod.fst he).symm ▸ hxA)
  have hu : compressedPoint s η N 0 = x := by rw [compressedPoint,compressedTime_zero]; rfl
  have hv : compressedPoint s η N (compressedLength s η N) = (walk s η N).1 := by
    rw [compressedPoint,compressedTime_last]
  have ha : compressedAxis s η N 0 = axis ⟨0,by omega⟩ := by
    rw [compressedAxis,compressedTime_zero]
    rfl
  have haxes := successful_trial_axes_all (by omega) axis x forward incoming len h η hη htrial
    (fun j => (cumulativeLength_leg_lt len h j).trans hlen)
  refine compressed_firstOldHit_deficit (by omega) hη hN hfirst A (hu.symm ▸ hxA)
    (hv.symm ▸ hend) ?_ ?_ ?_
  · intro j hj hK
    have h0 := compressedTime_lt s η N hj hK.le
    have h1 := compressedTime_lt s η N hK le_rfl
    rw [compressedTime_zero] at h0
    rw [compressedTime_last] at h1
    exact hold _ h0 h1
  · rw [hu,ha,hv]
    by_cases he : x = (walk s η N).1
    · exact Or.inl he
    · right
      intro hm
      exact he ((hline _ hend (fun i hi => hm i (by simpa using hi))).symm)
  · rw [show axesOf (compressedWalk s η N hη) (compressedGraph_axisAligned hη) _ = _ from haxes,
      Finset.card_univ,Fintype.card_fin]
    exact hd

end LorentzMirror.Escape.RootLate
