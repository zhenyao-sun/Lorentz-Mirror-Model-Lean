import LorentzMirror.Homogenization.RareRoot.PlantedPalmGeometry
import LorentzMirror.Homogenization.RareRoot.InfiniteGroundedCharge
import LorentzMirror.Homogenization.RareRoot.OffRootSigns

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- A complete physical witness follows the frozen orbit on its
interior darts, independently of the terminal sign. -/
theorem FullNamedPathWitness.frozen_interior {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a : State d} (w : FullNamedPathWitness ω cut a) (j : ℕ)
    (hj : 0 < j) (hjl : j < w.length) :
    (namedStep ω cut ∅)^[j] (.inr w.first) =
      .inl (stateAt ω (reverseState w.first) j) := by
  induction j with
  | zero => omega
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      by_cases hz : j = 0
      · subst j
        simp [namedStep,namedCross,namedTurn,stateAt_succ,stateAt_zero,step,reverseState]
      · have hu := ih (by omega) (by omega)
        rw [hu]
        have hcut : cut (physicalBond (stateAt ω (reverseState w.first) j)) = false := by
          apply Bool.eq_false_iff.mpr
          intro he
          have hh := w.noEarlier (j+1) (by omega) hjl
          rw [Function.iterate_succ_apply',hu] at hh
          simp [namedStep,namedCross,namedTurn,he] at hh
        simp only [namedStep,Function.comp_apply,namedCross,hcut,Bool.false_eq_true,ite_false,stateAt_succ]
        simp [namedTurn,step,reverseState]

theorem FullNamedPathWitness.frozen_endpoints {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a : State d} (w : FullNamedPathWitness ω cut a) :
    physicalBond w.first ∈ trajectoryBonds ω a ∧ physicalBond w.last ∈ trajectoryBonds ω a := by
  have hidx : 0 < w.index := by
    by_contra! hz
    have hv := w.visit
    rw [show w.index = 0 by omega,Function.iterate_zero_apply] at hv
    cases hv
  have he : stateAtInt ω (reverseState w.first) (w.index:ℤ) = a :=
    Sum.inl.inj ((w.frozen_interior w.index hidx w.onPath).symm.trans w.visit)
  have ht : trajectoryBonds ω a = trajectoryBonds ω w.first := by
    calc
      _ = trajectoryBonds ω (stateAtInt ω (reverseState w.first) (w.index:ℤ)) :=
        congrArg (trajectoryBonds ω) he.symm
      _ = _ := (trajectoryBonds_shift ω _ _).trans (trajectoryBonds_reverse ω _)
  have hj : 0 < w.length-1 := by have := w.onPath; omega
  have hl : w.length-1 < w.length := by omega
  have hp := w.frozen_interior (w.length-1) hj hl
  have hlast := w.finish
  rw [show w.length = (w.length-1)+1 by omega,Function.iterate_succ_apply',hp] at hlast
  have hl' : stateAt ω (reverseState w.first) (w.length-1) = w.last := by
    by_cases hc : cut (physicalBond (stateAt ω (reverseState w.first) (w.length-1))) = true
    · simpa [namedStep,namedCross,namedTurn,hc] using hlast
    · simp [namedStep,namedCross,namedTurn,hc] at hlast
  rw [ht]
  refine ⟨⟨0,rfl⟩,?_⟩
  rw [← trajectoryBonds_reverse]
  exact ⟨((w.length-1:ℕ):ℤ),congrArg physicalBond hl'⟩

private theorem FullNamedPathWitness.offRoot_key_mem {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a : State d} (w : FullNamedPathWitness ω cut a) (rank : State d → ℕ) :
    physicalBond (outgoingBitKey rank w.first w.last) ∈ trajectoryBonds ω a := by
  unfold outgoingBitKey
  split
  · exact w.frozen_endpoints.1
  · exact w.frozen_endpoints.2

/-- On actual, distinct off-root trajectories the terminal keys retain
the independent fair sign law after forcing the two Palm source signs.
The comparison is with the same original uncut orbit-bit chart. -/
theorem plantedPalm_offRoot_representative_pattern {R : Type*} [Fintype R]
    (ω : Environment d) (cut : PhysicalBond d → Bool) (root : State d)
    (hroot : Nonreturning ω root) (rank : State d → ℕ) (hr : Function.Injective rank)
    (rep : R → State d) (hrep : Function.Injective (trajectoryBonds ω ∘ rep))
    (hoff : ∀ i, physicalBond (rep i) ∉ trajectoryBonds ω root)
    (w : ∀ i, FullNamedPathWitness ω cut (rep i)) (v : R → Bool)
    {a b : State d} {n m : ℕ}
    (ha : terminalReadout ω (infiniteKept cut) root = some (n,a))
    (hb : terminalReadout ω (infiniteKept cut) (reverseState root) = some (m,b)) :
    (commonSignLaw d)[{bits | ∀ i, sharedPathForward rank bits (w i).first (w i).last = v i} |
      {bits | sharedPathForward rank bits (reverseState root) a = true ∧
        sharedPathForward rank bits root b = true}] =
      commonSignLaw d {bits | ∀ i, plantedOrbitForward rank bits ω root (rep i) = v i} := by
  let key₀ (i : R) := outgoingBitKey rank (w i).first (w i).last
  have hkey₀ (i : R) : physicalBond (key₀ i) ∈ trajectoryBonds ω (rep i) := (w i).offRoot_key_mem rank
  let key : R ↪ State d := ⟨key₀, fun i j he => hrep
    (trajectoryBonds_of_common_bond ω _ _ (hkey₀ i) (he.symm ▸ hkey₀ j))⟩
  have hroot_mem (t : State d) (k : ℕ) (ht : t = stateAt ω root k) :
      physicalBond t ∈ trajectoryBonds ω root := by exact ⟨(k:ℤ),congrArg physicalBond ht.symm⟩
  obtain ⟨hna,hna'⟩ := terminalReadout_eq_some_iff.mp ha
  obtain ⟨_,hnb'⟩ := terminalReadout_eq_some_iff.mp hb
  have hsep : a ≠ root := fun he => hroot n hna.positive (hna'.trans he)
  have har := hroot_mem a n hna'.symm
  have hbr : physicalBond b ∈ trajectoryBonds ω root := by
    rw [← trajectoryBonds_reverse]
    exact ⟨(m:ℤ),congrArg physicalBond hnb'⟩
  have hkey_left : physicalBond (outgoingBitKey rank (reverseState root) a) ∈ trajectoryBonds ω root := by
    unfold outgoingBitKey
    split
    · rw [physicalBond_reverseState]; exact ⟨0,rfl⟩
    · exact har
  have hkey_right : physicalBond (outgoingBitKey rank root b) ∈ trajectoryBonds ω root := by
    unfold outgoingBitKey
    split
    · exact ⟨0,rfl⟩
    · exact hbr
  have hne (i : R) (t : State d) (ht : physicalBond t ∈ trajectoryBonds ω root) : key i ≠ t := by
    intro h
    have ht' : physicalBond (key₀ i) ∈ trajectoryBonds ω root := by
      change key₀ i = t at h
      rwa [h]
    have he := trajectoryBonds_of_common_bond ω (rep i) root (hkey₀ i) ht'
    exact hoff i (he ▸ ⟨0,rfl⟩)
  let value (i : R) :=
    if rank (w i).first < rank (w i).last then v i else !v i
  have hpattern : {bits | ∀ i, sharedPathForward rank bits (w i).first (w i).last = v i} =
      {bits | ∀ i, bits (key i) = value i} := by
    ext bits
    apply forall_congr'
    intro i
    by_cases hlt : rank (w i).first < rank (w i).last <;> simp [key,key₀,value,outgoingBitKey,sharedPathForward,hlt]
  have hcanonical : {bits | ∀ i, plantedOrbitForward rank bits ω root (rep i) = v i} =
      {bits | ∀ i, zeroPathForward rank bits ω (rep i) = v i} := by
    ext bits
    apply forall_congr'
    intro i
    rw [plantedOrbitForward_off_root _ _ _ _ _ (hoff i)]
  rw [hpattern,hcanonical,separatedRoot_cond_offRootSignPattern ω cut rank ha hb hsep
    key value (fun i => hne i _ hkey_left) (fun i => hne i _ hkey_right)]
  exact (zeroPathForward_pattern rank hr ω rep hrep v).symm

theorem FullNamedPathWitness.index_pos_of_visit {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a : State d} (w : FullNamedPathWitness ω cut a) : 0 < w.index := by
  by_contra! hz
  have hv := w.visit
  rw [show w.index = 0 by omega,Function.iterate_zero_apply] at hv
  cases hv

theorem FullNamedPathWitness.last_frozen {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a : State d} (w : FullNamedPathWitness ω cut a) :
    stateAt ω (reverseState w.first) (w.length-1) = w.last := by
  have hj : 0 < w.length-1 := by have := w.onPath; have := w.index_pos_of_visit; omega
  have hl : w.length-1 < w.length := by omega
  have hlast := w.finish
  have hidx : w.length = (w.length-1)+1 := by omega
  conv at hlast => lhs; rw [hidx,Function.iterate_succ_apply',w.frozen_interior _ hj hl]
  by_cases hc : cut (physicalBond (stateAt ω (reverseState w.first) (w.length-1))) = true
  · simpa [namedStep,namedCross,namedTurn,hc] using hlast
  · simp [namedStep,namedCross,namedTurn,hc] at hlast

/-- Move the observed slot along a witnessed piece of the frozen
trajectory without changing either terminal key. The guard refers
only to the finitely many intervening physical bonds. -/
noncomputable def FullNamedPathWitness.shiftOffCuts {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a : State d} (w : FullNamedPathWitness ω cut a) (j : ℤ)
    (hkeep : ∀ i : ℤ, min 0 j ≤ i → i < max 0 j →
      cut (physicalBond (stateAtInt ω a i)) = false) :
    FullNamedPathWitness ω cut (stateAtInt ω a j) := by
  have ha : stateAtInt ω (reverseState w.first) (w.index:ℤ) = a :=
    Sum.inl.inj ((w.frozen_interior _ w.index_pos_of_visit w.onPath).symm.trans w.visit)
  let k : ℤ := (w.index:ℤ)+j
  have hk₀ : 0 < k := by
    by_contra! h
    let i : ℤ := -(w.index:ℤ)
    have hi₀ : min 0 j ≤ i := by dsimp [i,k] at *; omega
    have hi₁ : i < max 0 j := by
      have hpos := w.index_pos_of_visit
      dsimp [i]
      omega
    have hx : stateAtInt ω a i = reverseState w.first := by
      calc
        _ = stateAtInt ω (stateAtInt ω (reverseState w.first) (w.index:ℤ)) i :=
          congrArg (fun x => stateAtInt ω x i) ha.symm
        _ = _ := by rw [stateAtInt_add]; simp [i]
    have hbad := hkeep i hi₀ hi₁
    rw [hx,physicalBond_reverseState,w.firstCut] at hbad
    cases hbad
  have hkl : k < (w.length:ℤ) := by
    by_contra! h
    let i : ℤ := (w.length-1:ℕ)-(w.index:ℕ)
    have hj := w.onPath
    have hi₀ : min 0 j ≤ i := by dsimp [i,k] at *; omega
    have hi₁ : i < max 0 j := by dsimp [i,k] at *; omega
    have hx : stateAtInt ω a i = w.last := by
      calc
        _ = stateAtInt ω (stateAtInt ω (reverseState w.first) (w.index:ℤ)) i :=
          congrArg (fun x => stateAtInt ω x i) ha.symm
        _ = _ := by
          rw [stateAtInt_add,show i + (w.index:ℤ) = ((w.length-1:ℕ):ℤ) by dsimp [i]; omega]
          exact w.last_frozen
    have hbad := hkeep i hi₀ hi₁
    rw [hx,w.lastCut] at hbad
    cases hbad
  refine ⟨w.first,w.last,w.firstCut,w.lastCut,w.length,k.toNat,w.positive,
    by omega,?_,w.finish,w.noEarlier⟩
  rw [w.frozen_interior _ (by omega) (by omega)]
  apply congrArg Sum.inl
  change stateAtInt ω (reverseState w.first) (k.toNat:ℤ) = stateAtInt ω a j
  calc
    _ = stateAtInt ω (stateAtInt ω (reverseState w.first) (w.index:ℤ)) j := by
      rw [stateAtInt_add,Int.toNat_of_nonneg hk₀.le]
      congr 1
      dsimp [k]
      omega
    _ = _ := congrArg (fun x => stateAtInt ω x j) ha

/-- For either of the two source rays the actual signed Palm prefix
equals the deterministic reorientation on its unbroken observation
window. This uses the genuine two-source conditioning event. -/
theorem rootedDoubleSource_planted_prefix_sign_ae {b : ℕ} [NeZero b]
    (p : ℝ) (rate : unitInterval) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (root : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ boxes n) :
    ∀ᵐ s ∂rootedSignedLaw b d p rate,
      rootedDoubleSourceProjection s ∈ doubleSourceEvent root rank →
      Nonreturning (sampleMatching s.1) root →
      ∀ r : State d, (r = root ∨ r = reverseState root) → ∀ k, 0 < k →
      (∀ j, 0 < j → j < k →
        sampleCut s.1 (physicalBond (stateAt (sampleMatching s.1) (reverseState r) j)) = false) →
      (hasOutgoingPathWitness rank (stateAt (sampleMatching s.1) (reverseState r) k) s ↔
        plantedOrbitForward rank s.2 (sampleMatching s.1) root
          (stateAt (sampleMatching s.1) (reverseState r) k) = true) := by
  filter_upwards [rootedDoubleSource_forces_two_prefix_signs_ae p rate hpos rank hr root boxes hex]
    with s hs hd hn r hside k hk hkeep
  have hrev := (nonreturning_reverse_iff (sampleMatching s.1) root).mpr hn
  have hr' : reverseState r = root ∨ reverseState r = reverseState root := by
    rcases hside with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (reverseState_reverseState root)
  exact iff_of_true (hs hd r hside k hk hkeep)
    (plantedOrbitForward_root_prefix rank _ _ _ _ hn hrev hr' k hk)

/-- The physically matched departure reads a full witness in the
opposite direction, with exactly the original terminal names swapped. -/
noncomputable def FullNamedPathWitness.reverseMatching {ω : Environment d}
    {cut : PhysicalBond d → Bool} {a : State d} (w : FullNamedPathWitness ω cut a) :
    FullNamedPathWitness ω cut (a.1,ω a.1 a.2) := by
  have hpos : 0 < w.index := w.index_pos_of_visit
  have hlt := w.onPath
  refine ⟨w.last,w.first,w.lastCut,w.firstCut,w.length,w.length-w.index,w.positive,
    by omega,?_,?_,?_⟩
  · rw [w.reverse_iterate _ (by omega), show w.length-(w.length-w.index)=w.index by omega,
      w.visit]
    simp [namedTurn]
  · rw [w.reverse_iterate _ le_rfl,Nat.sub_self,Function.iterate_zero_apply]
    rfl
  · intro k hk hkl he
    rw [w.reverse_iterate _ hkl.le] at he
    have hturn : Function.Involutive (namedTurn ω ∅) := by
      intro a
      cases a with
      | inl p => simp [namedTurn,(ω p.1).property.1 p.2]
      | inr p => rfl
    rw [hturn] at he
    exact w.noEarlier _ (by omega) (by omega) he.symm

/-- Across an uncut physical bond, the reverse outward name is
witnessed by shifting once and reversing the matching pair. -/
noncomputable def FullNamedPathWitness.reverseAcross {ω : Environment d}
    {cut : PhysicalBond d → Bool} {a : State d} (w : FullNamedPathWitness ω cut a)
    (ha : cut (physicalBond a) = false) : FullNamedPathWitness ω cut (reverseState a) := by
  have hs (i : ℤ) (hi : min 0 1 ≤ i) (hi' : i < max 0 1) :
      cut (physicalBond (stateAtInt ω a i)) = false := by
    rw [show i = 0 by omega,stateAtInt_zero]
    exact ha
  let w' := w.shiftOffCuts 1 hs
  have he : ((stateAtInt ω a 1).1,ω (stateAtInt ω a 1).1 (stateAtInt ω a 1).2) =
      reverseState a := by
    change (((step ω a).1,ω (step ω a).1 (step ω a).2)) = reverseState a
    rcases a with ⟨x,p⟩
    simp [step,reverseState,Matching.apply_apply]
  exact he ▸ w'.reverseMatching

private theorem witness_cast_first {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a t : State d} (h : a = t) (w : FullNamedPathWitness ω cut a) :
    (h ▸ w : FullNamedPathWitness ω cut t).first = w.first := by cases h; rfl

private theorem witness_cast_last {ω : Environment d} {cut : PhysicalBond d → Bool}
    {a t : State d} (h : a = t) (w : FullNamedPathWitness ω cut a) :
    (h ▸ w : FullNamedPathWitness ω cut t).last = w.last := by cases h; rfl

theorem FullNamedPathWitness.reverseAcross_first {ω : Environment d}
    {cut : PhysicalBond d → Bool} {a : State d} (w : FullNamedPathWitness ω cut a)
    (ha : cut (physicalBond a) = false) :
    (w.reverseAcross ha).first = w.last := by unfold reverseAcross; rw [witness_cast_first]; rfl

theorem FullNamedPathWitness.reverseAcross_last {ω : Environment d}
    {cut : PhysicalBond d → Bool} {a : State d} (w : FullNamedPathWitness ω cut a)
    (ha : cut (physicalBond a) = false) :
    (w.reverseAcross ha).last = w.first := by unfold reverseAcross; rw [witness_cast_last]; rfl

/-- Finite observations on the same unbroken off-root path use a
single terminal pair, with the actual reversed terminal names when
the observation reads the opposite direction. -/
theorem offRoot_repeat_witness (ω : Environment d) (cut : PhysicalBond d → Bool)
    (a : State d) (w : FullNamedPathWitness ω cut a) (j : ℤ) (flip : Bool)
    (hkeep : ∀ i : ℤ, min 0 j ≤ i → i < max 0 j →
      cut (physicalBond (stateAtInt ω a i)) = false)
    (hcross : flip = true → cut (physicalBond (stateAtInt ω a j)) = false) :
    ∃ v : FullNamedPathWitness ω cut
      (if flip then reverseState (stateAtInt ω a j) else stateAtInt ω a j),
      v.first = (if flip then w.last else w.first) ∧
      v.last = (if flip then w.first else w.last) := by
  cases flip
  · exact ⟨w.shiftOffCuts j hkeep,rfl,rfl⟩
  · simp only [ite_true]
    refine ⟨(w.shiftOffCuts j hkeep).reverseAcross (hcross rfl), ?_, ?_⟩
    · rw [FullNamedPathWitness.reverseAcross_first]; rfl
    · rw [FullNamedPathWitness.reverseAcross_last]; rfl

/-- Finite repeated and reversed observations of intact off-root path
pieces have exactly the joint pattern of the original orbit tape,
under conditioning on both actual Palm source signs. -/
theorem plantedPalm_offRoot_joint_pattern {R I : Type*} [Fintype R] [Finite I]
    (ω : Environment d) (cut : PhysicalBond d → Bool) (root : State d)
    (hroot : Nonreturning ω root) (hrootCut : cut (physicalBond root) = true)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (rep : R → State d) (hrep : Function.Injective (trajectoryBonds ω ∘ rep))
    (hoff : ∀ i, physicalBond (rep i) ∉ trajectoryBonds ω root)
    (w : ∀ i, FullNamedPathWitness ω cut (rep i))
    (which : I → R) (j : I → ℤ) (flip : I → Bool)
    (hkeep : ∀ i k, min 0 (j i) ≤ k → k < max 0 (j i) →
      cut (physicalBond (stateAtInt ω (rep (which i)) k)) = false)
    (hcross : ∀ i, flip i = true → cut (physicalBond (stateAtInt ω (rep (which i)) (j i))) = false)
    {a b : State d} {n m : ℕ}
    (ha : terminalReadout ω (infiniteKept cut) root = some (n,a))
    (hb : terminalReadout ω (infiniteKept cut) (reverseState root) = some (m,b)) :
    let obs i := if flip i then reverseState (stateAtInt ω (rep (which i)) (j i))
      else stateAtInt ω (rep (which i)) (j i)
    ∃ w' : ∀ i, FullNamedPathWitness ω cut (obs i), ∀ v : I → Bool,
      (commonSignLaw d)[{bits | ∀ i, sharedPathForward rank bits (w' i).first (w' i).last = v i} |
        {bits | sharedPathForward rank bits (reverseState root) a = true ∧
          sharedPathForward rank bits root b = true}] =
        commonSignLaw d {bits | ∀ i, plantedOrbitForward rank bits ω root (obs i) = v i} := by
  classical
  intro obs
  have hp (i : I) := offRoot_repeat_witness ω cut _ (w (which i)) (j i) (flip i) (hkeep i) (hcross i)
  choose w' hw' using hp
  refine ⟨w',fun v => ?_⟩
  let source : Set (State d → Bool) := {bits |
    sharedPathForward rank bits (reverseState root) a = true ∧ sharedPathForward rank bits root b = true}
  let raw := commonSignLaw d
  let left (bits : State d → Bool) (r : R) :=
    sharedPathForward rank bits (w r).first (w r).last
  let right (bits : State d → Bool) (r : R) :=
    plantedOrbitForward rank bits ω root (rep r)
  let test (bits : R → Bool) : Prop := ∀ i,
    (if flip i then !bits (which i) else bits (which i)) = v i
  have hl : Measurable left := by
    apply measurable_pi_iff.mpr
    intro r
    by_cases hlt : rank (w r).first < rank (w r).last
    · simpa [left,sharedPathForward,hlt] using
        (measurable_pi_apply (w r).first : Measurable fun bits : State d → Bool => bits (w r).first)
    · simpa [left,sharedPathForward,hlt,Function.comp_def] using
        (measurable_of_countable Bool.not).comp (measurable_pi_apply (w r).last)
  have hright : Measurable right := by
    apply measurable_pi_iff.mpr
    intro r
    have hmeas : Measurable (fun bits : State d → Bool => zeroPathForward rank bits ω (rep r)) :=
      (measurable_zeroPathForward rank hr (rep r)).comp (measurable_const.prodMk measurable_id)
    convert hmeas using 1
    funext bits
    exact plantedOrbitForward_off_root _ _ _ _ _ (hoff r)
  have hmaps : (raw[|source]).map left = raw.map right := by
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.map_apply hl (measurableSet_singleton _),Measure.map_apply hright (measurableSet_singleton _)]
    have hl' : left ⁻¹' {y} = {bits | ∀ r, left bits r = y r} := by
      ext bits
      simp [funext_iff]
    have hr' : right ⁻¹' {y} = {bits | ∀ r, right bits r = y r} := by
      ext bits
      simp [funext_iff]
    rw [hl',hr']
    exact plantedPalm_offRoot_representative_pattern ω cut root hroot rank hr rep hrep hoff w y ha hb
  have hc (r : R) : (w r).first ≠ (w r).last := by
    intro he
    let n := (w r).length-1
    have h := (w r).last_frozen
    have he' : stateAtInt ω (reverseState (w r).first) (n:ℤ) = reverseState (reverseState (w r).first) := by
      change stateAt ω (reverseState (w r).first) n = _
      exact h.trans (he.symm.trans (reverseState_reverseState (w r).first).symm)
    exact stateAtInt_ne_reverse ω _ _ he'
  have heL : {bits | ∀ i, sharedPathForward rank bits (w' i).first (w' i).last = v i} =
      left ⁻¹' {x | test x} := by
    ext bits
    apply forall_congr'
    intro i
    rw [(hw' i).1,(hw' i).2]
    cases hi : flip i
    · simp [hi,left]
    · simp [hi,left,sharedPathForward_reverse rank bits hr (hc (which i))]
  have heR : {bits | ∀ i, plantedOrbitForward rank bits ω root (obs i) = v i} =
      right ⁻¹' {x | test x} := by
    ext bits
    apply forall_congr'
    intro i
    let a₀ := rep (which i)
    let t := stateAtInt ω a₀ (j i)
    have ht : physicalBond t ∉ trajectoryBonds ω root := by
      intro ht'
      have htraj : trajectoryBonds ω t = trajectoryBonds ω root :=
        (trajectoryBonds_of_common_bond ω root t ht' ⟨0,rfl⟩).symm
      rw [show trajectoryBonds ω t = trajectoryBonds ω a₀ from trajectoryBonds_shift _ _ _] at htraj
      apply hoff (which i)
      change physicalBond a₀ ∈ trajectoryBonds ω root
      rw [← htraj]
      exact ⟨0,rfl⟩
    have hshift : plantedOrbitForward rank bits ω root t = plantedOrbitForward rank bits ω root a₀ := by
      rw [plantedOrbitForward_off_root _ _ _ _ _ ht,plantedOrbitForward_off_root _ _ _ _ _ (hoff _),
        zeroPathForward_shift rank hr]
    cases hi : flip i
    · simp only [obs,hi, Bool.false_eq_true,if_false]
      rw [hshift]
    · simp only [obs,hi,if_true]
      have hne : physicalBond t ≠ physicalBond root := fun he => ht (he ▸ ⟨0,rfl⟩)
      rw [plantedOrbitForward_reverse_uncut rank hr bits ω root t hroot
        ((nonreturning_reverse_iff ω root).mpr hroot) hne,hshift]
  have htest : MeasurableSet {x | test x} := (Set.to_countable _).measurableSet
  rw [heL,heR,← Measure.map_apply hl htest,← Measure.map_apply hright htest,hmaps]

/-- A specific complete witness determines the outgoing flag of the actual
infinite chart. All possible witnesses read the same physical finite-box jump. -/
theorem outgoingWitness_iff_given_fullWitness {b : ℕ} [NeZero b]
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (z : RootedSignedSample b d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ boxes n) (a : State d)
    (ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a)
    (w : FullNamedPathWitness (sampleMatching z.1) (sampleCut z.1) a) :
    hasOutgoingPathWitness rank a z ↔ sharedPathForward rank z.2 w.first w.last = true := by
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  constructor
  · rintro ⟨v,hv⟩
    have hw₀ := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a w
    have hv₀ := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a v
    have he : ∀ᶠ n : ℕ in Filter.atTop, sharedPathForward rank z.2 w.first w.last = true := by
      filter_upwards [hw₀,hv₀,hex a.1] with n hw hv' hn
      let V := CutVolume.mk (boxes n) cut
      obtain ⟨e,he⟩ := active_siteJump_name V ω {a.1} a hn (Finset.mem_singleton_self _)
        (active_of_fewer_kept (boxKept_subset_infinite cut (boxes n)) ha)
      exact ((hw {a.1} e he).symm.trans (hv' {a.1} e he)).trans hv
    exact he.exists.choose_spec
  · exact fun h => ⟨w,h⟩

/-- Reversing a kept physical bond reverses its observed path bit.
The reversal uses the two actual ends of the same full path. -/
theorem outgoingWitness_reverse_iff_not {b : ℕ} [NeZero b]
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (z : RootedSignedSample b d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ boxes n) (a : State d)
    (ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a)
    (ha' : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) (reverseState a))
    (hc : sampleCut z.1 (physicalBond a) = false)
    (w : FullNamedPathWitness (sampleMatching z.1) (sampleCut z.1) a) :
    hasOutgoingPathWitness rank (reverseState a) z ↔ ¬ hasOutgoingPathWitness rank a z := by
  let v := w.reverseAcross hc
  have hne : w.first ≠ w.last := by
    intro he
    have hf := w.last_frozen
    rw [← he] at hf
    apply stateAtInt_ne_reverse (sampleMatching z.1) (reverseState w.first) ((w.length - 1 : ℕ) : ℤ)
    change stateAt (sampleMatching z.1) (reverseState w.first) (w.length - 1) =
      reverseState (reverseState w.first)
    simpa only [reverseState_reverseState] using hf
  rw [outgoingWitness_iff_given_fullWitness rank hr z boxes hex _ ha' v,
    outgoingWitness_iff_given_fullWitness rank hr z boxes hex _ ha w]
  have hf : v.first = w.last := FullNamedPathWitness.reverseAcross_first w hc
  have hl : v.last = w.first := FullNamedPathWitness.reverseAcross_last w hc
  rw [hf,hl,sharedPathForward_reverse rank z.2 hr hne]
  cases sharedPathForward rank z.2 w.first w.last <;> decide

/-- On the two source prefixes, the outward and inward readings both
agree with the planted orbit tape. The terminal itself is tested by
the actual source gate and the other tested bonds are kept. -/
theorem rootedDoubleSource_planted_prefix_bothOrientations_ae {b : ℕ} [NeZero b]
    (p : ℝ) (rate : unitInterval) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (root : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ boxes n) :
    ∀ᵐ s ∂rootedSignedLaw b d p rate,
      rootedDoubleSourceProjection s ∈ doubleSourceEvent root rank →
      Nonreturning (sampleMatching s.1) root →
      ∀ r : State d, (r = root ∨ r = reverseState root) → ∀ k, 0 < k →
      (∀ j, 0 < j → j ≤ k →
        sampleCut s.1 (physicalBond (stateAt (sampleMatching s.1) (reverseState r) j)) = false) →
      let a := stateAt (sampleMatching s.1) (reverseState r) k
      Active (sampleMatching s.1) (infiniteKept (sampleCut s.1)) a →
      Active (sampleMatching s.1) (infiniteKept (sampleCut s.1)) (reverseState a) →
      (hasOutgoingPathWitness rank a s ↔ plantedOrbitForward rank s.2 (sampleMatching s.1) root a = true) ∧
      (hasOutgoingPathWitness rank (reverseState a) s ↔
        plantedOrbitForward rank s.2 (sampleMatching s.1) root (reverseState a) = true) := by
  filter_upwards [rootedDoubleSource_forces_two_prefix_signs_ae p rate hpos rank hr root boxes hex,
    rootedDoubleSource_planted_prefix_sign_ae p rate hpos rank hr root boxes hex]
    with s hforce hsign hd he r hr' k hk hkeep a ha ha'
  have hf : hasOutgoingPathWitness rank a s :=
    hforce hd r hr' k hk (fun j hj hlt => hkeep j hj hlt.le)
  have hs : hasOutgoingPathWitness rank a s ↔
      plantedOrbitForward rank s.2 (sampleMatching s.1) root a = true :=
    hsign hd he r hr' k hk (fun j hj hlt => hkeep j hj hlt.le)
  have hne : physicalBond a ≠ physicalBond root := by
    let ω := sampleMatching s.1
    have hside : reverseState r = root ∨ reverseState r = reverseState root := by
      rcases hr' with hr₁ | hr₂
      · exact Or.inr (congrArg reverseState hr₁)
      · exact Or.inl ((congrArg reverseState hr₂).trans (reverseState_reverseState _))
    have hn : Nonreturning ω (reverseState r) := by
      rcases hside with hh | hh
      · exact hh ▸ he
      · exact hh ▸ ((nonreturning_reverse_iff ω root).mpr he)
    intro hbad
    have hzero : physicalBond (stateAtInt ω (reverseState r) 0) = physicalBond root := by
      rw [stateAtInt_zero]
      rcases hside with hh | hh
      · rw [hh]
      · rw [hh,physicalBond_reverseState]
    have heq : (k : ℤ) = 0 := physicalBond_stateAtInt_injective ω (reverseState r) hn
      (hbad.trans hzero.symm)
    omega
  have hw := hf
  obtain ⟨w,_⟩ := hw
  refine ⟨hs,?_⟩
  rw [outgoingWitness_reverse_iff_not rank hr s boxes hex a ha ha' (hkeep k hk le_rfl) w,
    plantedOrbitForward_reverse_uncut rank hr s.2 (sampleMatching s.1) root a he
      ((nonreturning_reverse_iff (sampleMatching s.1) root).mpr he) hne,hs.mp hf]
  simp [hf]

/-- The same-pattern law reads the actual active-core outgoing flags in 03l's
chart. The two conditioning flags are its physical cut source flags. -/
theorem plantedPalm_offRoot_chart_pattern {B b : ℕ} [NeZero B] [NeZero b]
    {R J : Type*} [Fintype R] [Finite J]
    (L M K h : ℝ) (s : RootedGridSample b d) (root : State d)
    (hroot : Nonreturning (sampleMatching s) root)
    (hrootCut : sampleCut s (physicalBond root) = true)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ boxes n)
    (rep : R → State d) (hrep : Function.Injective (trajectoryBonds (sampleMatching s) ∘ rep))
    (hoff : ∀ i, physicalBond (rep i) ∉ trajectoryBonds (sampleMatching s) root)
    (w : ∀ i, FullNamedPathWitness (sampleMatching s) (sampleCut s) (rep i))
    (which : J → R) (j : J → ℤ) (flip : J → Bool)
    (hkeep : ∀ i k, min 0 (j i) ≤ k → k < max 0 (j i) →
      sampleCut s (physicalBond (stateAtInt (sampleMatching s) (rep (which i)) k)) = false)
    (hcross : ∀ i, flip i = true →
      sampleCut s (physicalBond (stateAtInt (sampleMatching s) (rep (which i)) (j i))) = false)
    {a b' : State d} {n m : ℕ}
    (ha : terminalReadout (sampleMatching s) (infiniteKept (sampleCut s)) root = some (n,a))
    (hb : terminalReadout (sampleMatching s) (infiniteKept (sampleCut s)) (reverseState root) = some (m,b'))
    (obs : J → State d)
    (hobs : ∀ i, obs i = if flip i then reverseState (stateAtInt (sampleMatching s) (rep (which i)) (j i))
      else stateAtInt (sampleMatching s) (rep (which i)) (j i))
    (hcore : ∀ i, (obs i).1 ∈ rootedInfiniteCore (B := B) L M K h (s,fun _ => false))
    (hactive : ∀ i, Active (sampleMatching s) (infiniteKept (sampleCut s)) (obs i))
    (pattern : J → Bool) :
    (commonSignLaw d)[{bits | ∀ i, rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (obs i)) ↔
        pattern i = true} |
      {bits | rootedOutgoingCutSource rank root (s,bits) ∧
        rootedOutgoingCutSource rank (reverseState root) (s,bits)}] =
      commonSignLaw d {bits | ∀ i, plantedOrbitForward rank bits (sampleMatching s) root (obs i) = pattern i} := by
  classical
  have ho : obs = _ := funext hobs
  subst obs
  let obs i := if flip i then reverseState (stateAtInt (sampleMatching s) (rep (which i)) (j i))
    else stateAtInt (sampleMatching s) (rep (which i)) (j i)
  obtain ⟨w',hpat⟩ := plantedPalm_offRoot_joint_pattern (sampleMatching s) (sampleCut s) root
    hroot hrootCut rank hr rep hrep hoff w which j flip hkeep hcross ha hb
  rw [show {bits | rootedOutgoingCutSource rank root (s,bits) ∧
      rootedOutgoingCutSource rank (reverseState root) (s,bits)} =
      {bits | sharedPathForward rank bits (reverseState root) a = true ∧
        sharedPathForward rank bits root b' = true} by
    ext bits
    have h₁ := rootedOutgoingCutSource_iff_terminalForward rank hr (s,bits) boxes hex hb
    have ht : terminalReadout (sampleMatching s) (infiniteKept (sampleCut s))
        (reverseState (reverseState root)) = some (n,a) := by simpa using ha
    have h₂ := rootedOutgoingCutSource_iff_terminalForward rank hr (s,bits) boxes hex ht
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [h₁,h₂,and_comm]]
  rw [← hpat pattern]
  congr 1
  ext bits
  apply forall_congr'
  intro i
  have hm : rootedInfiniteArrowName (B := B) L M K h rank (s,bits) (.inl (obs i)) ↔
      hasOutgoingPathWitness rank (obs i) (s,bits) := by
    simp only [rootedInfiniteArrowName,rootedInfiniteChart,mem_infinitePhysicalOutgoingPorts_iff,decide_eq_true_eq]
    exact ⟨fun H => H.2.2,fun H => ⟨hcore i,hactive i,H⟩⟩
  rw [hm,outgoingWitness_iff_given_fullWitness rank hr (s,bits) boxes hex (obs i) (hactive i) (w' i)]
  cases pattern i <;> cases sharedPathForward rank bits (w' i).first (w' i).last <;> decide

/-- A finite family of actual physical observations has one fixed
representative per frozen trajectory, with integer offsets and possible
reversals. The representatives are themselves observed darts. -/
theorem offRoot_trajectory_representatives {J : Type*} [Fintype J]
    (ω : Environment d) (root : State d) (obs : J → State d)
    (hoff : ∀ i, physicalBond (obs i) ∉ trajectoryBonds ω root) :
    ∃ R : Type, ∃ _ : Fintype R, ∃ base : R → J, ∃ which : J → R,
      ∃ j : J → ℤ, ∃ flip : J → Bool,
      Function.Injective (trajectoryBonds ω ∘ obs ∘ base) ∧
      (∀ r, physicalBond (obs (base r)) ∉ trajectoryBonds ω root) ∧
      ∀ i, obs i = if flip i then reverseState (stateAtInt ω (obs (base (which i))) (j i))
        else stateAtInt ω (obs (base (which i))) (j i) := by
  classical
  let classes := Finset.univ.image (trajectoryBonds ω ∘ obs)
  let R := {v : Set (PhysicalBond d) // v ∈ classes}
  have chooseBase (r : R) : ∃ i, trajectoryBonds ω (obs i) = r.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp r.property
    exact ⟨i,hi⟩
  choose base hbase using chooseBase
  let which (i : J) : R := ⟨trajectoryBonds ω (obs i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hobs i : ∃ (j : ℤ) (flip : Bool), obs i =
      if flip then reverseState (stateAtInt ω (obs (base (which i))) j)
        else stateAtInt ω (obs (base (which i))) j := by
    have he : physicalBond (obs i) ∈ trajectoryBonds ω (obs (base (which i))) := by
      rw [hbase (which i)]
      exact ⟨0,rfl⟩
    obtain ⟨k,hk⟩ := he
    rcases physicalBond_eq_iff.mp hk with h | h
    · exact ⟨k,false,by simpa using h⟩
    · exact ⟨k,true,by simp [h]⟩
  choose j flip hj using hobs
  refine ⟨R,inferInstance,base,which,j,flip,?_,fun r => hoff (base r),hj⟩
  intro r r' he
  exact Subtype.ext ((hbase r).symm.trans (he.trans (hbase r')))

end LorentzMirror.Homogenization
