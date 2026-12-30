import LorentzMirror.Homogenization.RareRoot.PlantedInfiniteWindow

open Filter MeasureTheory Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b : ℕ} [NeZero b]

/-- At every observed bond on a source ray, the rooted sign and its
reverse are forced by the actual two-source section. -/
theorem plantedRoot_prefix_signs (rank : State d → ℕ) (hr : Function.Injective rank)
    (s : RootedSignedSample b d) (root r : State d)
    (hroot : Nonreturning (sampleMatching s.1) root)
    (hside : r = root ∨ r = reverseState root)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (k : ℕ) (hk : 0 < k)
    (hkeep : ∀ j, 0 < j → j ≤ k →
      sampleCut s.1 (physicalBond (stateAt (sampleMatching s.1) (reverseState r) j)) = false)
    (hsource : rootedOutgoingCutSource rank r s)
    {m : ℕ} {t : State d}
    (hread : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1))
      (reverseState r) = some (m,t))
    (a : State d) (ha : a = stateAt (sampleMatching s.1) (reverseState r) k)
    (hactive : Active (sampleMatching s.1) (infiniteKept (sampleCut s.1)) a)
    (hrev : Active (sampleMatching s.1) (infiniteKept (sampleCut s.1)) (reverseState a)) :
    (hasOutgoingPathWitness rank a s ↔
      plantedOrbitForward rank s.2 (sampleMatching s.1) root a = true) ∧
    (hasOutgoingPathWitness rank (reverseState a) s ↔
      plantedOrbitForward rank s.2 (sampleMatching s.1) root (reverseState a) = true) := by
  subst a
  let a := stateAt (sampleMatching s.1) (reverseState r) k
  have hdir : reverseState r = root ∨ reverseState r = reverseState root := by
    rcases hside with h | h
    · exact Or.inr (congrArg reverseState h)
    · exact Or.inl ((congrArg reverseState h).trans (reverseState_reverseState root))
  have hroot' := (nonreturning_reverse_iff (sampleMatching s.1) root).mpr hroot
  have htrue := plantedOrbitForward_root_prefix rank s.2 (sampleMatching s.1) root
    (reverseState r) hroot hroot' hdir k hk
  have hout := rootedSource_forces_prefix_sign rank hr s boxes hex r hk hsource
    (fun j hj hj' => hkeep j hj hj'.le) hread
  refine ⟨iff_of_true hout htrue,?_⟩
  have ha₀ : physicalBond a ≠ physicalBond root := by
    let ω := sampleMatching s.1
    have hnon : Nonreturning ω (reverseState r) := by
      rcases hdir with hh | hh
      · exact hh ▸ hroot
      · exact hh ▸ hroot'
    have h₀ : physicalBond (stateAtInt ω (reverseState r) 0) = physicalBond root := by
      rw [stateAtInt_zero]
      rcases hdir with hh | hh
      · rw [hh]
      · rw [hh,physicalBond_reverseState]
    intro hbad
    have he : (k : ℤ) = 0 :=
      physicalBond_stateAtInt_injective ω (reverseState r) hnon (hbad.trans h₀.symm)
    omega
  have hw := hout
  obtain ⟨w,_⟩ := hw
  rw [outgoingWitness_reverse_iff_not rank hr s boxes hex a hactive hrev (hkeep k hk le_rfl) w,
    plantedOrbitForward_reverse_uncut rank hr s.2 (sampleMatching s.1) root a hroot hroot' ha₀,htrue]
  have h : hasOutgoingPathWitness rank a s := hout
  simp [h]

/-- Every directed observation on the frozen root orbit is either at
the planted bond or is one of the two readings of an outward prefix. -/
theorem plantedRoot_orbit_cases (ω : Environment d) (root a : State d)
    (ha : physicalBond a ∈ trajectoryBonds ω root) :
    (a = root ∨ a = reverseState root) ∨
      ∃ r : State d, (r = root ∨ r = reverseState root) ∧ ∃ k : ℕ, 0 < k ∧
        (a = stateAt ω (reverseState r) k ∨ a = reverseState (stateAt ω (reverseState r) k)) := by
  obtain ⟨j,hj⟩ := (mem_rootTrajectory_iff_orbit ω root a).mp ha
  obtain ⟨r,hr,hra⟩ : ∃ r : State d, (r = root ∨ r = reverseState root) ∧
      stateAtInt ω (reverseState r) j = a := by
    rcases hj with h | h
    · exact ⟨reverseState root,Or.inr rfl,by simpa using h⟩
    · exact ⟨root,Or.inl rfl,h⟩
  by_cases hz : j = 0
  · subst j
    rw [stateAtInt_zero] at hra
    rcases hr with h | h
    · exact Or.inl (Or.inr (hra.symm.trans (congrArg reverseState h)))
    · exact Or.inl (Or.inl (hra.symm.trans ((congrArg reverseState h).trans (reverseState_reverseState _))))
  · right
    by_cases hp : 0 < j
    · exact ⟨r,hr,j.toNat,by omega,Or.inl (by
        change a = stateAtInt ω (reverseState r) (j.toNat : ℤ)
        rw [Int.toNat_of_nonneg hp.le,hra])⟩
    · refine ⟨reverseState r,?_,(-j).toNat,by omega,Or.inr ?_⟩
      · rcases hr with h | h
        · exact Or.inr (congrArg reverseState h)
        · exact Or.inl ((congrArg reverseState h).trans (reverseState_reverseState _))
      · change a = reverseState (stateAtInt ω (reverseState (reverseState r)) ((-j).toNat : ℤ))
        rw [Int.toNat_of_nonneg (by omega),reverseState_reverseState,reverseState_stateAtInt,neg_neg,hra]

/-- Conditional on either fixed marked geometry, the source section
forces the exact planted sign of a tested root-orbit dart eventually.
The conclusion is pointwise in the entire bit tape in that section. -/
theorem plantedThreshold_rootOrbit_sign_eventually
    (g : AnchorGeometrySample b d) (root a : State d)
    (hroot : Nonreturning (fun x => (g.2 x).2) root)
    (ha : physicalBond a ∈ trajectoryBonds (fun x => (g.2 x).2) root)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ᶠ n in atTop, ∀ bits : State d → Bool,
      let s : RootedSignedSample b d := ((g.1,g.2,
        forceRootCut (physicalBond root) (thresholdCuts (rates n) u)),bits)
      rootedOutgoingCutSource rank root s ∧ rootedOutgoingCutSource rank (reverseState root) s →
      (hasOutgoingPathWitness rank a s ↔
        plantedOrbitForward rank bits (fun x => (g.2 x).2) root a = true) := by
  let ω : Environment d := fun x => (g.2 x).2
  have hrev := (nonreturning_reverse_iff ω root).mpr hroot
  rcases plantedRoot_orbit_cases ω root a ha with (h | h) | ⟨r,hr',k,hk,hobs⟩
  · subst a
    exact ae_of_all _ fun _ => Eventually.of_forall fun _ bits hs => by
      have he := plantedOrbitForward_on_root rank bits ω root hroot 0
      rw [stateAtInt_zero] at he
      have he' : plantedOrbitForward rank bits (fun x => (g.2 x).2) root root = false := by simpa using he
      simp [he',hs.1.2]
  · subst a
    exact ae_of_all _ fun _ => Eventually.of_forall fun _ bits hs => by
      have he := plantedOrbitForward_on_reverse rank bits ω root hrev 0
      rw [stateAtInt_zero] at he
      have he' : plantedOrbitForward rank bits (fun x => (g.2 x).2) root (reverseState root) = false := by simpa using he
      simp [he',hs.2.2]
  · filter_upwards [ae_thresholdCuts_eventually_false d rates hrates,
        plantedThreshold_active_ae ω root rates hpos,plantedThreshold_rootReadouts_ae ω root rates hpos]
       with u hcuts hactive hread
    let cut n := forceRootCut (physicalBond root) (thresholdCuts (rates n) u)
    let v := stateAt ω (reverseState r) k
    have hdir : reverseState r = root ∨ reverseState r = reverseState root := by
      rcases hr' with h | h
      · exact Or.inr (congrArg reverseState h)
      · exact Or.inl ((congrArg reverseState h).trans (reverseState_reverseState _))
    have hnon : Nonreturning ω (reverseState r) := by
      rcases hdir with h | h
      · exact h ▸ hroot
      · exact h ▸ hrev
    have hNR : Nonreturning ω v := (nonreturning_stateAt_iff ω (reverseState r) k).mpr hnon
    let J := Finset.Icc 1 k
    have hh : ∀ᶠ n in atTop, ∀ j ∈ J, cut n (physicalBond (stateAt ω (reverseState r) j)) = false := by
      apply (eventually_all_finite J.finite_toSet).mpr
      intro j hj
      have h₀ : physicalBond (stateAtInt ω (reverseState r) 0) = physicalBond root := by
        rw [stateAtInt_zero]
        rcases hdir with h | h
        · rw [h]
        · rw [h,physicalBond_reverseState]
      have hd : physicalBond (stateAt ω (reverseState r) j) ≠ physicalBond root := by
        intro he
        have hz : (j : ℤ) = 0 := physicalBond_stateAtInt_injective ω (reverseState r) hnon
          (he.trans h₀.symm)
        have hj' := (Finset.mem_Icc.mp hj).1
        omega
      filter_upwards [hcuts (physicalBond (stateAt ω (reverseState r) j))] with n hn
      simp [cut,forceRootCut,hd,hn]
    filter_upwards [hh] with n hn
    intro bits
    dsimp only
    intro hsource
    let s : RootedSignedSample b d := ((g.1,g.2,cut n),bits)
    have hv := hactive n v hNR
    have hv' := hactive n (reverseState v) ((nonreturning_reverse_iff ω v).mpr hNR)
    obtain ⟨m,m',t,t',ht,ht'⟩ := hread n
    have hS : rootedOutgoingCutSource rank r s ∧
        ∃ m t, terminalReadout ω (infiniteKept (cut n)) (reverseState r) = some (m,t) := by
      rcases hr' with h | h
      · rw [h]
        exact ⟨hsource.1,m',t',ht'⟩
      · rw [h,reverseState_reverseState]
        exact ⟨hsource.2,m,t,ht⟩
    obtain ⟨hs,m'',t'',htr⟩ := hS
    have hp := plantedRoot_prefix_signs rank hr s root r hroot hr' boxes hex k hk
      (fun j hj hj' => hn j (Finset.mem_Icc.mpr ⟨hj,hj'⟩)) hs htr v rfl hv hv'
    rcases hobs with h | h
    · rw [h]
      exact hp.1
    · rw [h]
      exact hp.2

end LorentzMirror.Homogenization
