import LorentzMirror.Foundation.Law
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Semiconj.Basic

open MeasureTheory Set

namespace LorentzMirror

/-- The two-sided trajectory through a directed state, using the unique predecessor. -/
def stateAtInt (ω : Environment d) (s : State d) : ℤ → State d
  | .ofNat n => stateAt ω s n
  | .negSucc n => (previous ω)^[n + 1] s

theorem stateAtInt_eq_zpow (ω : Environment d) (s : State d) (n : ℤ) :
    stateAtInt ω s n = ((stepEquiv ω : Equiv.Perm (State d)) ^ n) s := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; rfl
  | negSucc n => rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl

theorem stateAtInt_add (ω : Environment d) (s : State d) (m n : ℤ) :
    stateAtInt ω (stateAtInt ω s m) n = stateAtInt ω s (n + m) := by
  simp only [stateAtInt_eq_zpow, zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]

@[simp] theorem stateAtInt_zero (ω : Environment d) (s : State d) :
    stateAtInt ω s 0 = s := rfl

theorem stateAtInt_injective (ω : Environment d) (s : State d)
    (h : Nonreturning ω s) : Function.Injective (stateAtInt ω s) := by
  suffices hlt : ∀ m n : ℤ, m < n → stateAtInt ω s m ≠ stateAtInt ω s n by
    intro m n he
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · exact (hlt m n hmn he).elim
    · exact hmn
    · exact (hlt n m hmn he.symm).elim
  intro m n hmn he
  have zr : s = stateAtInt ω s (n - m) := by
    have hr := congrArg (fun t => stateAtInt ω t (-m)) he
    simpa [stateAtInt_add, sub_eq_add_neg, add_comm] using hr
  have hp : 0 < n - m := sub_pos.mpr hmn
  have hc : ((n - m).toNat : ℤ) = n - m := Int.toNat_of_nonneg hp.le
  have ht : 0 < (n - m).toNat := by exact_mod_cast (show (0 : ℤ) < ((n - m).toNat : ℤ) by rw [hc]; exact hp)
  exact h _ ht (by rw [← hc] at zr; exact zr.symm)

theorem reverseState_stateAtInt (ω : Environment d) (s : State d) (n : ℤ) :
    reverseState (stateAtInt ω s n) = stateAtInt ω (reverseState s) (-n) := by
  let r : Equiv.Perm (State d) :=
    ⟨reverseState, reverseState, reverseState_reverseState, reverseState_reverseState⟩
  let e : Equiv.Perm (State d) := stepEquiv ω
  have h : SemiconjBy r e e⁻¹ := by
    apply Equiv.ext
    intro t
    exact reverseState_step ω t
  have hn := h.zpow_right n
  rw [inv_zpow'] at hn
  simp only [stateAtInt_eq_zpow]
  change (r * e ^ n) s = (e ^ (-n) * r) s
  exact congrArg (fun g : Equiv.Perm (State d) => g s) hn

theorem reverseState_ne (s : State d) : reverseState s ≠ s := by
  intro h
  exact Port.opposite_ne s.2 (congrArg Prod.snd h)

theorem step_ne_reverseState (ω : Environment d) (s : State d) :
    step ω s ≠ reverseState s := by
  intro h
  exact Matching.apply_ne _ _ (congrArg Prod.snd h)

theorem stateAtInt_ne_reverse (ω : Environment d) (s : State d) (n : ℤ) :
    stateAtInt ω s n ≠ reverseState s := by
  intro h
  have flip (k : ℤ) : reverseState (stateAtInt ω s k) = stateAtInt ω s (n - k) := by
    rw [reverseState_stateAtInt, ← h, stateAtInt_add]
    congr 1
    omega
  let k := n / 2
  rcases (show n = k + k ∨ n = k + k + 1 by dsimp [k]; omega) with he | ho
  · apply reverseState_ne (stateAtInt ω s k)
    have hk : n - k = k := by omega
    simpa only [hk] using flip k
  · apply step_ne_reverseState ω (stateAtInt ω s k)
    have hk : n - k = 1 + k := by omega
    have hf := flip k
    rw [hk, ← stateAtInt_add] at hf
    exact hf.symm

/-- The unordered physical bonds in the entire two-sided orbit. -/
def trajectoryBonds (ω : Environment d) (s : State d) : Set (PhysicalBond d) :=
  range (fun n : ℤ => physicalBond (stateAtInt ω s n))

theorem trajectoryBonds_shift (ω : Environment d) (s : State d) (m : ℤ) :
    trajectoryBonds ω (stateAtInt ω s m) = trajectoryBonds ω s := by
  ext b
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n + m, by simp only [stateAtInt_add]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n - m, by simp only [stateAtInt_add, sub_add_cancel]⟩

theorem trajectoryBonds_reverse (ω : Environment d) (s : State d) :
    trajectoryBonds ω (reverseState s) = trajectoryBonds ω s := by
  ext b
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    change physicalBond (stateAtInt ω s (-n)) = physicalBond (stateAtInt ω (reverseState s) n)
    have h := reverseState_stateAtInt ω s (-n)
    rw [neg_neg] at h
    rw [← h, physicalBond_reverseState]
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    change physicalBond (stateAtInt ω (reverseState s) (-n)) = physicalBond (stateAtInt ω s n)
    rw [← reverseState_stateAtInt, physicalBond_reverseState]

theorem physicalBond_stateAtInt_injective (ω : Environment d) (s : State d)
    (h : Nonreturning ω s) :
    Function.Injective (fun n : ℤ => physicalBond (stateAtInt ω s n)) := by
  intro m n he
  rcases physicalBond_eq_iff.mp he with hn | hn
  · exact (stateAtInt_injective ω s h hn).symm
  · have hr : stateAtInt ω (stateAtInt ω s m) (n - m) =
        reverseState (stateAtInt ω s m) := by
      simpa only [stateAtInt_add, sub_add_cancel] using hn
    exact (stateAtInt_ne_reverse ω (stateAtInt ω s m) (n - m) hr).elim

theorem trajectoryBonds_of_common_bond (ω : Environment d) (s t : State d)
    {b : PhysicalBond d} (hs : b ∈ trajectoryBonds ω s) (ht : b ∈ trajectoryBonds ω t) :
    trajectoryBonds ω s = trajectoryBonds ω t := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := ht
  rw [← trajectoryBonds_shift ω s m, ← trajectoryBonds_shift ω t n]
  have h : physicalBond (stateAtInt ω s m) = physicalBond (stateAtInt ω t n) :=
    hm.trans hn.symm
  rcases physicalBond_eq_iff.mp h with he | he
  · rw [he]
  · rw [he, trajectoryBonds_reverse]

/-- Infinite trajectories as sets of physical bonds, removing the initial time and orientation. -/
def infiniteTrajectories (ω : Environment d) : Set (Set (PhysicalBond d)) :=
  (trajectoryBonds ω) '' {s | Nonreturning ω s}

theorem measurable_previous_in_environment (s : State d) :
    Measurable (fun ω : Environment d => previous ω s) :=
  (measurable_of_countable (fun m : Matching d =>
    let v := Port.opposite (m s.2)
    (s.1 - v.displacement, v))).comp (measurable_pi_apply _)

theorem measurable_previous (d : ℕ) :
    Measurable (fun z : Environment d × State d => previous z.1 z.2) :=
  measurable_from_prod_countable_left measurable_previous_in_environment

theorem measurable_previous_iterate (s : State d) (n : ℕ) :
    Measurable (fun ω : Environment d => (previous ω)^[n] s) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (measurable_previous d).comp (measurable_id.prodMk ih)

theorem measurable_stateAtInt (s : State d) (n : ℤ) :
    Measurable (fun ω : Environment d => stateAtInt ω s n) := by
  cases n with
  | ofNat n => exact measurable_stateAt s n
  | negSucc n => exact measurable_previous_iterate s (n + 1)

theorem trajectoryBonds_eq_iff_mem (ω : Environment d) (s t : State d) :
    trajectoryBonds ω s = trajectoryBonds ω t ↔ physicalBond t ∈ trajectoryBonds ω s := by
  have ht : physicalBond t ∈ trajectoryBonds ω t := ⟨0, rfl⟩
  exact ⟨fun h => h ▸ ht, fun h => trajectoryBonds_of_common_bond ω s t h ht⟩

theorem measurableSet_trajectoryBonds_eq (s t : State d) :
    MeasurableSet {ω : Environment d | trajectoryBonds ω s = trajectoryBonds ω t} := by
  classical
  have he : {ω : Environment d | trajectoryBonds ω s = trajectoryBonds ω t} =
      ⋃ n : ℤ, ((fun ω : Environment d => stateAtInt ω s n) ⁻¹' {t}) ∪
        ((fun ω : Environment d => stateAtInt ω s n) ⁻¹' {reverseState t}) := by
    ext ω
    change (trajectoryBonds ω s = trajectoryBonds ω t) ↔ _
    rw [trajectoryBonds_eq_iff_mem]
    simp only [trajectoryBonds, mem_range, mem_iUnion, mem_union, mem_preimage, mem_singleton_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm (a := physicalBond (stateAtInt ω s n)), physicalBond_eq_iff]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    ((measurable_stateAtInt s n) (measurableSet_singleton t)).union
      ((measurable_stateAtInt s n) (measurableSet_singleton (reverseState t)))

theorem infiniteTrajectories_iff (ω : Environment d) :
    (infiniteTrajectories ω).Infinite ↔
      ∀ F : Finset (State d), ∃ s : State d, Nonreturning ω s ∧
        ∀ t ∈ F, trajectoryBonds ω s ≠ trajectoryBonds ω t := by
  classical
  constructor
  · intro hinf F
    obtain ⟨B, ⟨s, hs, rfl⟩, hout⟩ := hinf.exists_notMem_finset (F.image (trajectoryBonds ω))
    exact ⟨s, hs, fun t ht he => hout (Finset.mem_image.mpr ⟨t, ht, he.symm⟩)⟩
  · intro h hfin
    let rep : infiniteTrajectories ω → State d := fun B => Classical.choose B.property
    have hrep (B : infiniteTrajectories ω) : trajectoryBonds ω (rep B) = B.1 :=
      (Classical.choose_spec B.property).2
    let F : Finset (State d) := hfin.toFinset.attach.image
      (fun B => rep ⟨B.1, hfin.mem_toFinset.mp B.2⟩)
    obtain ⟨s, hs, hout⟩ := h F
    have hB : trajectoryBonds ω s ∈ infiniteTrajectories ω := ⟨s, hs, rfl⟩
    let B : infiniteTrajectories ω := ⟨trajectoryBonds ω s, hB⟩
    have hF : rep B ∈ F := by
      refine Finset.mem_image.mpr ⟨⟨B.1, hfin.mem_toFinset.mpr B.2⟩, ?_, rfl⟩
      exact Finset.mem_attach _ _
    exact hout (rep B) hF (hrep B).symm

theorem measurableSet_infiniteTrajectories (d : ℕ) :
    MeasurableSet {ω : Environment d | (infiniteTrajectories ω).Infinite} := by
  have he : {ω : Environment d | (infiniteTrajectories ω).Infinite} =
      ⋂ F : Finset (State d), ⋃ s : State d,
        {ω | Nonreturning ω s} ∩
          ⋂ t ∈ F, {ω | trajectoryBonds ω s = trajectoryBonds ω t}ᶜ := by
    ext ω
    simp [infiniteTrajectories_iff]
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun s =>
    (measurableSet_nonreturning s).inter (MeasurableSet.iInter fun t =>
      MeasurableSet.iInter fun _ => (measurableSet_trajectoryBonds_eq s t).compl)

end LorentzMirror
