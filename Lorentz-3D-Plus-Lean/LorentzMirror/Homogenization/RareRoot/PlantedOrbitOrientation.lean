import LorentzMirror.Homogenization.ZeroCutOrbitSigns
import LorentzMirror.Homogenization.RareRoot.SplitRootSigns

open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- The two genuine source rays depart from the root cut. All other
physical trajectories keep their original fair orbit sign. -/
noncomputable def plantedOrbitForward (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root a : State d) : Bool :=
  if ∃ j : ℤ, 0 < j ∧ (stateAtInt ω root j = a ∨ stateAtInt ω (reverseState root) j = a)
    then true
    else if physicalBond a ∈ trajectoryBonds ω root then false else zeroPathForward rank bits ω a

theorem plantedOrbitForward_reverse_root (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root a : State d) :
    plantedOrbitForward rank bits ω (reverseState root) a = plantedOrbitForward rank bits ω root a := by
  unfold plantedOrbitForward
  simp only [reverseState_reverseState, trajectoryBonds_reverse, or_comm]

private theorem oppositeOrbits_disjoint (ω : Environment d) (root : State d) (i j : ℤ) :
    stateAtInt ω root i ≠ stateAtInt ω (reverseState root) j := by
  intro h
  have he := congrArg (fun a => stateAtInt ω a (-j)) h
  rw [stateAtInt_add, stateAtInt_add, neg_add_cancel, stateAtInt_zero] at he
  exact stateAtInt_ne_reverse ω root _ he

theorem plantedOrbitForward_on_root (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root : State d) (hroot : Nonreturning ω root) (n : ℤ) :
    plantedOrbitForward rank bits ω root (stateAtInt ω root n) = decide (0 < n) := by
  unfold plantedOrbitForward
  by_cases hn : 0 < n
  · rw [if_pos ⟨n,hn,Or.inl rfl⟩, decide_eq_true hn]
  · rw [if_neg, if_pos ⟨n,rfl⟩, decide_eq_false hn]
    rintro ⟨j,hj,he | he⟩
    · exact hn ((stateAtInt_injective ω root hroot he) ▸ hj)
    · exact oppositeOrbits_disjoint ω root n j he.symm

theorem plantedOrbitForward_on_reverse (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root : State d) (hroot : Nonreturning ω (reverseState root)) (n : ℤ) :
    plantedOrbitForward rank bits ω root (stateAtInt ω (reverseState root) n) = decide (0 < n) := by
  rw [← plantedOrbitForward_reverse_root rank bits ω root]
  exact plantedOrbitForward_on_root rank bits ω _ hroot n

theorem mem_rootTrajectory_iff_orbit (ω : Environment d) (root a : State d) :
    physicalBond a ∈ trajectoryBonds ω root ↔ ∃ j : ℤ,
      stateAtInt ω root j = a ∨ stateAtInt ω (reverseState root) j = a := by
  constructor
  · rintro ⟨j,hj⟩
    rcases physicalBond_eq_iff.mp hj with he | he
    · exact ⟨j,Or.inl he.symm⟩
    · exact ⟨-j,Or.inr (by rw [← reverseState_stateAtInt]; exact he.symm)⟩
  · rintro ⟨j,he | he⟩
    · exact ⟨j,congrArg physicalBond he⟩
    · rw [← trajectoryBonds_reverse]
      exact ⟨j,congrArg physicalBond he⟩

theorem plantedOrbitForward_off_root (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root a : State d) (ha : physicalBond a ∉ trajectoryBonds ω root) :
    plantedOrbitForward rank bits ω root a = zeroPathForward rank bits ω a := by
  unfold plantedOrbitForward
  rw [if_neg (fun ⟨j,_,hj⟩ => ha ((mem_rootTrajectory_iff_orbit ω root a).mpr ⟨j,hj⟩)),if_neg ha]

theorem stateAtInt_matchPort (ω : Environment d) (a : State d) :
    (a.1,ω a.1 a.2) = reverseState (stateAtInt ω a (-1)) := by
  change _ = reverseState (previous ω a)
  simp [previous,reverseState,Port.opposite_opposite]

theorem plantedOrbitForward_matching_flip (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (root a : State d)
    (hroot : Nonreturning ω root) (hrev : Nonreturning ω (reverseState root)) :
    plantedOrbitForward rank bits ω root (a.1,ω a.1 a.2) = !plantedOrbitForward rank bits ω root a := by
  rw [stateAtInt_matchPort]
  by_cases ha : physicalBond a ∈ trajectoryBonds ω root
  · obtain ⟨j,hj | hj⟩ := (mem_rootTrajectory_iff_orbit ω root a).mp ha
    · rw [← hj,stateAtInt_add,reverseState_stateAtInt,plantedOrbitForward_on_reverse _ _ _ _ hrev,
        plantedOrbitForward_on_root _ _ _ _ hroot]
      by_cases hh : 0 < j <;> simp [hh, show 0 < -(-1+j) ↔ ¬ 0 < j by omega, show ¬0 < j → j ≤ 0 by omega]
    · rw [← hj,stateAtInt_add,reverseState_stateAtInt,reverseState_reverseState,
        plantedOrbitForward_on_root _ _ _ _ hroot,plantedOrbitForward_on_reverse _ _ _ _ hrev]
      by_cases hh : 0 < j <;> simp [hh, show 0 < -(-1+j) ↔ ¬ 0 < j by omega, show ¬0 < j → j ≤ 0 by omega]
  · have hn : physicalBond (reverseState (stateAtInt ω a (-1))) ∉ trajectoryBonds ω root := by
      intro hp
      rw [physicalBond_reverseState] at hp
      exact ha ((mem_rootTrajectory_iff_orbit ω root a).mpr (by
        obtain ⟨j,hj | hj⟩ := (mem_rootTrajectory_iff_orbit ω root _).mp hp
        · exact ⟨j+1,Or.inl (by
            have e := congrArg (fun x => stateAtInt ω x 1) hj
            simpa only [stateAtInt_add,show 1+(-1:ℤ)=0 by norm_num,stateAtInt_zero,add_comm] using e)⟩
        · exact ⟨j+1,Or.inr (by
            have e := congrArg (fun x => stateAtInt ω x 1) hj
            simpa only [stateAtInt_add,show 1+(-1:ℤ)=0 by norm_num,stateAtInt_zero,add_comm] using e)⟩))
    rw [plantedOrbitForward_off_root _ _ _ _ _ ha,plantedOrbitForward_off_root _ _ _ _ _ hn,
      zeroPathForward_reverse rank hr,zeroPathForward_shift rank hr]

/-- The sign persists through an unbroken piece of a ray. It can
change on a root trajectory only when the deleted bond is traversed. -/
theorem plantedOrbitForward_uncut_shift (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (ω : Environment d) (root a : State d)
    (hroot : Nonreturning ω root) (hrev : Nonreturning ω (reverseState root))
    (n : ℤ) (hn : 0 ≤ n)
    (hkeep : ∀ k : ℤ, 0 ≤ k → k < n → physicalBond (stateAtInt ω a k) ≠ physicalBond root) :
    plantedOrbitForward rank bits ω root (stateAtInt ω a n) =
      plantedOrbitForward rank bits ω root a := by
  have hinterval (s : State d) (j : ℤ) (hs : physicalBond s = physicalBond root)
      (ha : stateAtInt ω s j = a) : (0 < n+j) ↔ (0 < j) := by
    refine ⟨?_,by omega⟩
    intro h
    by_contra! hj
    apply hkeep (-j) (by omega) (by omega)
    rw [← ha,stateAtInt_add,neg_add_cancel,stateAtInt_zero,hs]
  by_cases ha : physicalBond a ∈ trajectoryBonds ω root
  · obtain ⟨j,hj | hj⟩ := (mem_rootTrajectory_iff_orbit ω root a).mp ha
    · have ht := hinterval root j rfl hj
      subst a
      rw [stateAtInt_add, plantedOrbitForward_on_root _ _ _ _ hroot,
        plantedOrbitForward_on_root _ _ _ _ hroot]
      by_cases hj : 0 < j
      · simp [hj,ht.mpr hj]
      · simp [hj,show ¬0 < n+j from fun h => hj (ht.mp h)]
    · have ht := hinterval (reverseState root) j (physicalBond_reverseState root) hj
      subst a
      rw [stateAtInt_add, plantedOrbitForward_on_reverse _ _ _ _ hrev,
        plantedOrbitForward_on_reverse _ _ _ _ hrev]
      by_cases hj : 0 < j
      · simp [hj,ht.mpr hj]
      · simp [hj,show ¬0 < n+j from fun h => hj (ht.mp h)]
  · have hnext : physicalBond (stateAtInt ω a n) ∉ trajectoryBonds ω root := by
      intro h
      obtain ⟨j,hj | hj⟩ := (mem_rootTrajectory_iff_orbit ω root _).mp h
      · have e := congrArg (fun v => stateAtInt ω v (-n)) hj
        exact ha ((mem_rootTrajectory_iff_orbit ω root a).mpr
          ⟨-n+j,Or.inl (by simpa only [stateAtInt_add,neg_add_cancel,stateAtInt_zero] using e)⟩)
      · have e := congrArg (fun v => stateAtInt ω v (-n)) hj
        exact ha ((mem_rootTrajectory_iff_orbit ω root a).mpr
          ⟨-n+j,Or.inr (by simpa only [stateAtInt_add,neg_add_cancel,stateAtInt_zero] using e)⟩)
    rw [plantedOrbitForward_off_root _ _ _ _ _ hnext,plantedOrbitForward_off_root _ _ _ _ _ ha,
      zeroPathForward_shift rank hr]

/-- On either half the sign is fixed away from the planted root.
This is the same sign forced by the two-source Palm event. -/
theorem plantedOrbitForward_root_prefix (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (root r : State d)
    (hroot : Nonreturning ω root) (hrev : Nonreturning ω (reverseState root))
    (hr : r = root ∨ r = reverseState root) (n : ℕ) (hn : 0 < n) :
    plantedOrbitForward rank bits ω root (stateAt ω r n) = true := by
  change plantedOrbitForward rank bits ω root (stateAtInt ω r (n:ℤ)) = true
  rcases hr with rfl | rfl
  · rw [plantedOrbitForward_on_root _ _ _ _ hroot,decide_eq_true (by exact_mod_cast hn)]
  · rw [plantedOrbitForward_on_reverse _ _ _ _ hrev,decide_eq_true (by exact_mod_cast hn)]

theorem plantedOrbitForward_reverse_uncut
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (ω : Environment d) (root a : State d)
    (hroot : Nonreturning ω root) (hrev : Nonreturning ω (reverseState root))
    (hkeep : physicalBond a ≠ physicalBond root) :
    plantedOrbitForward rank bits ω root (reverseState a) =
      !plantedOrbitForward rank bits ω root a := by
  have hflip (j : ℤ) (hj : j ≠ 0) : decide (0 < -j) = !decide (0 < j) := by
    by_cases h : 0 < j
    · rw [decide_eq_true h,decide_eq_false (show ¬ 0 < -j by omega)]
      rfl
    · rw [decide_eq_false h,decide_eq_true (show 0 < -j by omega)]
      rfl
  by_cases ha : physicalBond a ∈ trajectoryBonds ω root
  · obtain ⟨j,hj | hj⟩ := (mem_rootTrajectory_iff_orbit ω root a).mp ha
    · have hn : j ≠ 0 := fun h => hkeep (by simpa [h] using (congrArg physicalBond hj).symm)
      subst a
      rw [reverseState_stateAtInt,plantedOrbitForward_on_reverse _ _ _ _ hrev,
        plantedOrbitForward_on_root _ _ _ _ hroot,hflip j hn]
    · have hn : j ≠ 0 := fun h => hkeep (by simpa [h,physicalBond_reverseState] using (congrArg physicalBond hj).symm)
      subst a
      rw [reverseState_stateAtInt,reverseState_reverseState,plantedOrbitForward_on_root _ _ _ _ hroot,
        plantedOrbitForward_on_reverse _ _ _ _ hrev,hflip j hn]
  · have hn : physicalBond (reverseState a) ∉ trajectoryBonds ω root := by simpa [physicalBond_reverseState] using ha
    rw [plantedOrbitForward_off_root _ _ _ _ _ ha,plantedOrbitForward_off_root _ _ _ _ _ hn,
      zeroPathForward_reverse rank hr]

theorem plantedOrbitForward_root_ports_false
    (rank : State d → ℕ) (bits : State d → Bool) (ω : Environment d)
    (root a : State d) (hroot : Nonreturning ω root) (hrev : Nonreturning ω (reverseState root))
    (ha : physicalBond a = physicalBond root) :
    plantedOrbitForward rank bits ω root a = false := by
  rcases physicalBond_eq_iff.mp (ha.symm) with he | he
  · subst a
    simpa using plantedOrbitForward_on_root rank bits ω root hroot 0
  · rw [he]
    simpa using plantedOrbitForward_on_reverse rank bits ω root hrev 0

end LorentzMirror.Homogenization
