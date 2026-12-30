import LorentzMirror.Escape.Retention.ActivityMask
import LorentzMirror.Escape.Retention.TerminalOrientations
import LorentzMirror.Escape.Retention.PhysicalArrows

namespace LorentzMirror.Retention

open scoped Classical

variable {d : ℕ} (ω : Environment d) (region : Finset (Site d)) (cuts : Set (PhysicalBond d))

local notation "K" => keptBonds region cuts

/-- Actual active half-incidences at sites of a finite box. -/
abbrev ActiveHalf := {a : State d // a.1 ∈ region ∧ Active ω K a}

namespace ActiveHalf

noncomputable def exitTime (a : ActiveHalf ω region cuts) : ℕ :=
  Nat.find ((active_iff_forward_exit ω (keptBonds_finite region cuts) a.val).mp a.property.2)

theorem exitTime_exit (a : ActiveHalf ω region cuts) :
    physicalBond (stateAt ω a.val (exitTime ω region cuts a)) ∉ K :=
  Nat.find_spec ((active_iff_forward_exit ω (keptBonds_finite region cuts) a.val).mp a.property.2)

theorem exitTime_kept (a : ActiveHalf ω region cuts) {i : ℕ} (hi : i < exitTime ω region cuts a) :
    physicalBond (stateAt ω a.val i) ∈ K := by
  by_contra he
  exact (Nat.find_min' ((active_iff_forward_exit ω (keptBonds_finite region cuts) a.val).mp
    a.property.2) he).not_gt hi

theorem exitTime_unique (a : ActiveHalf ω region cuts) (i : ℕ)
    (he : physicalBond (stateAt ω a.val i) ∉ K)
    (hkeep : ∀ k < i, physicalBond (stateAt ω a.val k) ∈ K) :
    exitTime ω region cuts a = i := by
  exact le_antisymm
    (Nat.find_min' ((active_iff_forward_exit ω (keptBonds_finite region cuts) a.val).mp
      a.property.2) he)
    (Nat.le_of_not_gt fun hlt => exitTime_exit ω region cuts a (hkeep _ hlt))

theorem stateAt_inside (a : ActiveHalf ω region cuts) {i : ℕ} (hi : i ≤ exitTime ω region cuts a) :
    (stateAt ω a.val i).1 ∈ region := by
  cases i with
  | zero => exact a.property.1
  | succ i =>
    rw [stateAt_succ]
    change (reverseState (stateAt ω a.val i)).1 ∈ region
    exact (physicalBond_mem_keptBonds.mp
      (exitTime_kept ω region cuts a (lt_of_lt_of_le (Nat.lt_succ_self i) hi))).2.2

/-- Terminal encountered by following an actual active half-incidence
in its outward travel direction, including a cut at step zero. -/
noncomputable def forwardTerminal (a : ActiveHalf ω region cuts) : BoxTerminal region cuts :=
  ⟨⟨reverseState (stateAt ω a.val (exitTime ω region cuts a)),by
    rw [physicalBond_reverseState]
    exact exitTime_exit ω region cuts a⟩,by
    rw [reverseState_reverseState]
    exact stateAt_inside ω region cuts a le_rfl⟩

def terminalHalf (a : BoxTerminal region cuts) : ActiveHalf ω region cuts :=
  ⟨reverseState a.val.val, a.property, Or.inl ⟨0,by
    simpa only [stateAt_zero,physicalBond_reverseState] using a.val.property⟩⟩

def reverseKept (a : ActiveHalf ω region cuts) (h : physicalBond a.val ∈ K) :
    ActiveHalf ω region cuts :=
  ⟨reverseState a.val,(physicalBond_mem_keptBonds.mp h).2.2,
    (active_reverseState ω K a.val).mpr a.property.2⟩

def scatter (a : ActiveHalf ω region cuts) : ActiveHalf ω region cuts :=
  ⟨localMate ω a.val,a.property.1, by
    rw [← step_reverseState_eq_localMate, active_step_iff ω (keptBonds_finite region cuts),
      active_reverseState]
    exact a.property.2⟩

theorem forwardTerminal_terminalHalf (a : BoxTerminal region cuts) :
    forwardTerminal ω region cuts (terminalHalf ω region cuts a) = a := by
  have hzero : exitTime ω region cuts (terminalHalf ω region cuts a) = 0 :=
    exitTime_unique ω region cuts _ 0 (by simpa [terminalHalf] using a.val.property)
      (fun k hk => (Nat.not_lt_zero k hk).elim)
  apply Subtype.ext
  apply Subtype.ext
  change reverseState (stateAt ω (reverseState a.val.val)
    (exitTime ω region cuts (terminalHalf ω region cuts a))) = a.val.val
  rw [hzero,stateAt_zero,reverseState_reverseState]

private theorem reverse_stateAt_sub (s : State d) {m k : ℕ} (hk : k ≤ m) :
    stateAt ω (reverseState (stateAt ω s m)) k = reverseState (stateAt ω s (m-k)) := by
  have h := stateAt_reverse_end ω (stateAt ω s (m-k)) k
  rwa [← stateAt_add, Nat.sub_add_cancel hk] at h

/-- Crossing an uncut active bond switches the terminal approached by
the physical travel direction. -/
theorem forwardTerminal_reverseKept (a : ActiveHalf ω region cuts)
    (h : physicalBond a.val ∈ K) :
    forwardTerminal ω region cuts (reverseKept ω region cuts a h) =
      boxPartner ω (forwardTerminal ω region cuts a) := by
  let b := reverseKept ω region cuts a h
  let l := exitTime ω region cuts a
  let r := exitTime ω region cuts b
  have hl : 0 < l := Nat.pos_of_ne_zero fun hz => exitTime_exit ω region cuts a
    (by change physicalBond (stateAt ω a.val l) ∈ K; rwa [hz,stateAt_zero])
  have hr : 0 < r := Nat.pos_of_ne_zero fun hz => exitTime_exit ω region cuts b
    (by change physicalBond (stateAt ω (reverseState a.val) r) ∈ K; rwa [hz,stateAt_zero,physicalBond_reverseState])
  let t := forwardTerminal ω region cuts a
  have hmid : stateAt ω t.val.val l = reverseState a.val := stateAt_reverse_end ω a.val l
  have hlast : stateAt ω t.val.val (l+r) = stateAt ω b.val r := by rw [stateAt_add,hmid]; rfl
  have ht : TerminalTraversal ω K t.val.val (l+r) := by
    refine ⟨t.val.property,by omega,hlast ▸ exitTime_exit ω region cuts b,?_⟩
    intro i hi hib
    by_cases hil : i < l
    · change physicalBond (stateAt ω (reverseState (stateAt ω a.val l)) i) ∈ K
      rw [reverse_stateAt_sub ω a.val hil.le,physicalBond_reverseState]
      exact exitTime_kept ω region cuts a (show l-i < l by omega)
    · have hdec : i = l + (i-l) := by omega
      rw [hdec,stateAt_add,hmid]
      exact exitTime_kept ω region cuts b (show i-l < r by omega)
  have hlen := (terminalLength_spec ω (keptBonds_finite region cuts) t.val).length_unique ht
  apply Subtype.ext
  apply Subtype.ext
  change reverseState (stateAt ω b.val r) =
    reverseState (stateAt ω t.val.val (terminalLength ω (keptBonds_finite region cuts) t.val))
  rw [hlen,hlast]

private theorem forwardTerminal_after_step (a b : ActiveHalf ω region cuts)
    (h : physicalBond a.val ∈ K) (hb : b.val = step ω a.val) :
    forwardTerminal ω region cuts b = forwardTerminal ω region cuts a := by
  let l := exitTime ω region cuts a
  have hl : 0 < l := Nat.pos_of_ne_zero fun hz => exitTime_exit ω region cuts a
    (by change physicalBond (stateAt ω a.val l) ∈ K; rwa [hz,stateAt_zero])
  have hstate (i : ℕ) : stateAt ω b.val i = stateAt ω a.val (1+i) := by
    rw [stateAt_add,hb]
    rfl
  have hn := exitTime_unique ω region cuts b (l-1)
    (by rw [hstate,show 1+(l-1)=l by omega]; exact exitTime_exit ω region cuts a)
    (fun k hk => by rw [hstate]; exact exitTime_kept ω region cuts a (show 1+k<l by omega))
  apply Subtype.ext
  apply Subtype.ext
  change reverseState (stateAt ω b.val (exitTime ω region cuts b)) =
    reverseState (stateAt ω a.val l)
  rw [hn,hstate,show 1+(l-1)=l by omega]

/-- The two locally matched outward half-incidences approach opposite
terminals of the same actual path. -/
theorem forwardTerminal_scatter (a : ActiveHalf ω region cuts) :
    forwardTerminal ω region cuts (scatter ω region cuts a) =
      boxPartner ω (forwardTerminal ω region cuts a) := by
  by_cases h : physicalBond a.val ∈ K
  · rw [← forwardTerminal_reverseKept ω region cuts a h]
    exact forwardTerminal_after_step ω region cuts (reverseKept ω region cuts a h) _
      (by simpa only [reverseKept,physicalBond_reverseState] using h) (step_reverseState_eq_localMate ω a.val).symm
  · let t : BoxTerminal region cuts := ⟨⟨reverseState a.val,by simpa using h⟩,by simpa using a.property.1⟩
    have ht : terminalHalf ω region cuts t = a := Subtype.ext (reverseState_reverseState _)
    have hf : forwardTerminal ω region cuts a = t := ht ▸ forwardTerminal_terminalHalf ω region cuts t
    rw [hf]
    let l := terminalLength ω (keptBonds_finite region cuts) t.val
    let b := scatter ω region cuts a
    have hT := terminalLength_spec ω (keptBonds_finite region cuts) t.val
    have hl : 0 < l := hT.positive
    have hstate (i : ℕ) : stateAt ω b.val i = stateAt ω t.val.val (1+i) := by
      rw [stateAt_add]
      change stateAt ω (localMate ω a.val) i = stateAt ω (step ω (reverseState a.val)) i
      rw [step_reverseState_eq_localMate]
    have hn := exitTime_unique ω region cuts b (l-1)
      (by rw [hstate,show 1+(l-1)=l by omega]; exact hT.exit)
      (fun k hk => by rw [hstate]; exact hT.interior _ (by omega) (by omega))
    apply Subtype.ext
    apply Subtype.ext
    change reverseState (stateAt ω b.val (exitTime ω region cuts b)) =
      reverseState (stateAt ω t.val.val l)
    rw [hn,hstate,show 1+(l-1)=l by omega]


/-- Every point of the forward segment up to its first cut is an active
half-incidence of the box. -/
def ray (a : ActiveHalf ω region cuts) (i : ℕ) (hi : i ≤ exitTime ω region cuts a) :
    ActiveHalf ω region cuts := by
  refine ⟨stateAt ω a.val i,stateAt_inside ω region cuts a hi,?_⟩
  clear hi
  induction i with
  | zero => exact a.property.2
  | succ i ih =>
    rw [stateAt_succ,active_step_iff ω (keptBonds_finite region cuts)]
    exact ih

theorem ray_succ (a : ActiveHalf ω region cuts) {i : ℕ} (hi : i+1 ≤ exitTime ω region cuts a) :
    ray ω region cuts a (i+1) hi =
      scatter ω region cuts (reverseKept ω region cuts (ray ω region cuts a i (by omega))
        (exitTime_kept ω region cuts a (by omega))) := by
  apply Subtype.ext
  change stateAt ω a.val (i+1) = localMate ω (reverseState (stateAt ω a.val i))
  rw [stateAt_succ,← step_reverseState_eq_localMate,reverseState_reverseState]

theorem terminalHalf_forwardTerminal (a : ActiveHalf ω region cuts) :
    terminalHalf ω region cuts (forwardTerminal ω region cuts a) =
      ray ω region cuts a (exitTime ω region cuts a) le_rfl :=
  Subtype.ext (reverseState_reverseState _)

end ActiveHalf


/-- A sign on each actual active half-incidence. Signs reverse along an
internal bond and also across the local matching, so a directed path
carries a single independent sign. -/
structure HalfSigns where
  sign : ActiveHalf ω region cuts → Bool
  reverse_sign : ∀ a (h : physicalBond a.val ∈ K),
    sign (ActiveHalf.reverseKept ω region cuts a h) = !(sign a)
  scatter_sign : ∀ a, sign (ActiveHalf.scatter ω region cuts a) = !(sign a)

namespace HalfSigns

open ActiveHalf

theorem sign_forwardTerminal (s : HalfSigns ω region cuts) (a : ActiveHalf ω region cuts) :
    s.sign (terminalHalf ω region cuts (forwardTerminal ω region cuts a)) = s.sign a := by
  rw [terminalHalf_forwardTerminal]
  suffices aux : ∀ i (hi : i ≤ exitTime ω region cuts a), s.sign (ray ω region cuts a i hi) = s.sign a
    from aux _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ => congrArg s.sign (Subtype.ext rfl)
  | succ i ih =>
    intro hi
    let b := ray ω region cuts a i (by omega)
    have hb : physicalBond b.val ∈ K := exitTime_kept ω region cuts a (by omega)
    rw [ray_succ]
    change s.sign (scatter ω region cuts (reverseKept ω region cuts b hb)) = _
    exact (s.scatter_sign (reverseKept ω region cuts b hb)).trans
      ((congrArg Bool.not (s.reverse_sign b hb)).trans ((Bool.not_not _).trans (ih _)))


/-- The signs on actual active half-incidences are precisely a choice
of opposite endpoint signs for each actual terminal path. -/
noncomputable def terminalSignEquiv :
    HalfSigns ω region cuts ≃
      PathOrientation (boxPartner ω (region := region) (cuts := cuts)) where
  toFun s := ⟨fun t => s.sign (terminalHalf ω region cuts t),fun t => by
    let a := terminalHalf ω region cuts t
    have h := sign_forwardTerminal ω region cuts s (scatter ω region cuts a)
    rw [forwardTerminal_scatter, forwardTerminal_terminalHalf] at h
    exact h.trans (s.scatter_sign a)⟩
  invFun c :=
    { sign := fun a => c.val (forwardTerminal ω region cuts a)
      reverse_sign a h := by rw [forwardTerminal_reverseKept, c.property]
      scatter_sign a := by rw [forwardTerminal_scatter, c.property] }
  left_inv s := by
    have h : (fun a => s.sign (terminalHalf ω region cuts (forwardTerminal ω region cuts a))) =
        s.sign := funext (sign_forwardTerminal ω region cuts s)
    cases s
    simp_all
  right_inv c := by
    apply Subtype.ext
    funext t
    change c.val (forwardTerminal ω region cuts (terminalHalf ω region cuts t)) = c.val t
    rw [forwardTerminal_terminalHalf]

/-- Extend the sign to the active box data. Outside the box and on
inactive ports the orientation predicate is false. -/
noncomputable def boxOrientation (s : HalfSigns ω region cuts) : BoxOrientation region cuts where
  active a := a.1 ∈ region ∧ Active ω K a
  outward a := ∃ h : a.1 ∈ region ∧ Active ω K a, s.sign ⟨a,h⟩ = true
  terminal a ha he := ⟨ha,Or.inl ⟨0,he⟩⟩
  active_bond a he := by
    have h := (physicalBond_mem_keptBonds.mp he).2
    simp only [h.1,h.2,active_reverseState,true_and]
  flip a he ha := by
    have hr : (reverseState a).1 ∈ region ∧ Active ω K (reverseState a) :=
      (reverseKept ω region cuts ⟨a,ha⟩ he).property
    have eqS (b : State d) (hb : b.1 ∈ region ∧ Active ω K b) :
        (∃ h : b.1 ∈ region ∧ Active ω K b, s.sign ⟨b,h⟩ = true) ↔
          s.sign ⟨b,hb⟩ = true :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨hb,h⟩⟩
    rw [eqS _ hr,eqS _ ha]
    change (s.sign (reverseKept ω region cuts ⟨a,ha⟩ he) = true) ↔ ¬ s.sign ⟨a,ha⟩ = true
    rw [s.reverse_sign]
    simp

end HalfSigns

end LorentzMirror.Retention
