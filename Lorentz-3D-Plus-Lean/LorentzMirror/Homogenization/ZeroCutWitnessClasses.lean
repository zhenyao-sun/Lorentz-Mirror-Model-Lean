import LorentzMirror.Homogenization.ZeroCutOrbitSigns
import LorentzMirror.Homogenization.ZeroCutReturn

open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

private theorem namedStep_trajectory (ω : Environment d) (cuts : PhysicalBond d → Bool)
    (a : PhysicalDart d) :
    trajectoryBonds ω (namedDartState (namedStep ω cuts ∅ a)) =
      trajectoryBonds ω (namedDartState a) := by
  cases a with
  | inl t =>
    cases h : cuts (physicalBond t) with
    | false =>
      change trajectoryBonds ω _ = trajectoryBonds ω t
      have hs : namedStep ω cuts ∅ (.inl t) = .inl (step ω t) := by
        simp [namedStep,namedCross,namedTurn,h,step,reverseState]
      rw [hs]
      exact trajectoryBonds_shift ω t 1
    | true => simp [namedStep,namedCross,namedTurn,h,namedDartState]
  | inr t =>
    have hs : namedStep ω cuts ∅ (.inr t) = .inl (step ω (reverseState t)) := by
      simp [namedStep,namedCross,namedTurn,step,reverseState]
    rw [hs]
    exact (trajectoryBonds_shift ω (reverseState t) 1).trans (trajectoryBonds_reverse ω t)

private theorem namedIterate_trajectory (ω : Environment d) (cuts : PhysicalBond d → Bool)
    (a : PhysicalDart d) (n : ℕ) :
    trajectoryBonds ω (namedDartState ((namedStep ω cuts ∅)^[n] a)) =
      trajectoryBonds ω (namedDartState a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', namedStep_trajectory, ih]

/-- The finite full path containing an incidence belongs to the same
uncut trajectory. Boundary and actual cut terminals cannot join
distinct uncut trajectories. -/
theorem pathEntry_trajectory (V : CutVolume d) (ω : Environment d) (a : V.ActiveDart ω) :
    trajectoryBonds ω (fullJumpTerminalName V ω (V.pathEntry ω a)) =
      trajectoryBonds ω (namedDartState (finiteDartName V a.val)) := by
  obtain ⟨k,_,hk⟩ := V.pathEntry_spec ω a
  have h := finiteDartName_iterate_boxCut V ω ∅ (V.pathEntry ω a).val k
  rw [hk, Finset.coe_empty] at h
  exact ((congrArg (trajectoryBonds ω ∘ namedDartState) h).trans
    (namedIterate_trajectory ω (finiteBoxCut V) _ k)).symm

theorem reverseJump_trajectory (V : CutVolume d) (ω : Environment d) (e : V.Jump ω ∅) :
    trajectoryBonds ω (fullJumpTerminalName V ω (V.reverseJump ω ∅ e)) =
      trajectoryBonds ω (fullJumpTerminalName V ω e) := by
  have h := finiteDartName_iterate_boxCut V ω ∅ e.val ((V.alternating ω ∅).length e)
  rw [Finset.coe_empty] at h
  exact (congrArg (trajectoryBonds ω ∘ namedDartState) h).trans
    (namedIterate_trajectory ω (finiteBoxCut V) _ _)

/-- Distinct uncut trajectories can share neither a finite directed
terminal path nor its reversal, in any box and with any cuts. -/
theorem pathEntry_distinct_of_trajectory_ne (V : CutVolume d) (ω : Environment d)
    (a b : V.ActiveDart ω)
    (h : trajectoryBonds ω (namedDartState (finiteDartName V a.val)) ≠
      trajectoryBonds ω (namedDartState (finiteDartName V b.val))) :
    V.pathEntry ω a ≠ V.pathEntry ω b ∧
      V.pathEntry ω a ≠ V.reverseJump ω ∅ (V.pathEntry ω b) := by
  constructor
  · intro he
    exact h ((pathEntry_trajectory V ω a).symm.trans
      ((congrArg (trajectoryBonds ω ∘ fullJumpTerminalName V ω) he).trans
        (pathEntry_trajectory V ω b)))
  · intro he
    exact h ((pathEntry_trajectory V ω a).symm.trans
      ((congrArg (trajectoryBonds ω ∘ fullJumpTerminalName V ω) he).trans
        ((reverseJump_trajectory V ω (V.pathEntry ω b)).trans
          (pathEntry_trajectory V ω b))))

private theorem pathEntry_step_inl (V : CutVolume d) (ω : Environment d)
    (a : V.ActiveDart ω) (t : State d)
    (ht : finiteDartName V (((V.alternating ω ∅).step a).val) = .inl t) :
    V.pathEntry ω ((V.alternating ω ∅).step a) = V.pathEntry ω a := by
  let A := V.alternating ω (∅ : Finset (Site d))
  let e := V.pathEntry ω a
  obtain ⟨k,hk,hr⟩ := V.pathEntry_spec ω a
  change k < A.length e at hk
  have hstep : A.step^[k+1] e.val = A.step a := by
    rw [Function.iterate_succ_apply',hr]
  have hless : k + 1 < A.length e := by
    by_contra! h
    have he : k + 1 = A.length e := by omega
    rw [he] at hstep
    obtain ⟨b,hb⟩ := V.emptyCore_jump_is_terminal ω (V.reverseJump ω ∅ e)
    change (A.opposite e).val = A.step a at hstep
    have hraw : (A.opposite e).val.val = .inr b :=
      congrArg (fun q : V.Jump ω ∅ => q.val.val) hb
    have ht' := congrArg Subtype.val hstep
    change (A.opposite e).val.val = (A.step a).val at ht'
    rw [← ht', hraw] at ht
    cases ht
  exact V.pathEntry_eq_of_route ω _ e hless hstep

private theorem namedStep_uncut_no_core (ω : Environment d) (c : PhysicalBond d → Bool)
    (a : State d) (ha : c (physicalBond a) = false) :
    namedStep ω c ∅ (.inl a) = .inl (step ω a) := by
  simp [namedStep,namedCross,namedTurn,ha,step,reverseState]

private theorem pathEntry_of_frozen_prefix (V : CutVolume d) (ω : Environment d)
    (a b : V.ActiveDart ω) (s : State d) (m : ℕ)
    (ha : finiteDartName V a.val = .inl s)
    (hb : finiteDartName V b.val = .inl (stateAt ω s m))
    (hcut : ∀ k < m, finiteBoxCut V (physicalBond (stateAt ω s k)) = false) :
    V.pathEntry ω b = V.pathEntry ω a := by
  let A := V.alternating ω (∅ : Finset (Site d))
  have h (k : ℕ) (hk : k ≤ m) :
      finiteDartName V (A.step^[k] a).val = .inl (stateAt ω s k) ∧
        V.pathEntry ω (A.step^[k] a) = V.pathEntry ω a := by
    induction k with
    | zero => exact ⟨ha,rfl⟩
    | succ k ih =>
      obtain ⟨hn,he⟩ := ih (by omega)
      have hs : finiteDartName V (A.step^[k+1] a).val = .inl (stateAt ω s (k+1)) := by
        have hk' := finiteDartName_iterate_boxCut V ω ∅ a k
        rw [Finset.coe_empty] at hk'
        change finiteDartName V (A.step^[k] a).val = _ at hk'
        rw [finiteDartName_iterate_boxCut,Finset.coe_empty,Function.iterate_succ_apply',
          ← hk',hn,stateAt_succ]
        exact namedStep_uncut_no_core ω (finiteBoxCut V) _ (hcut k (by omega))
      refine ⟨hs,?_⟩
      rw [Function.iterate_succ_apply'] at hs ⊢
      exact (pathEntry_step_inl V ω _ _ hs).trans he
  have he := Subtype.ext (finiteDartName_injective V (hb.trans (h m le_rfl).1.symm))
  rw [he]
  exact (h m le_rfl).2

theorem eventual_finiteBoxCut_eq_false (boxes : ℕ → Finset (Site d))
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (s : State d) :
    ∀ᶠ n in atTop, finiteBoxCut (CutVolume.mk (boxes n) (cuts n)) (physicalBond s) = false := by
  filter_upwards [hex s.1,hex (reverseState s).1,hcuts (physicalBond s)] with n hx hy hcut
  have hall : ∀ x ∈ physicalBond s, x ∈ boxes n := by
    intro x h
    rcases Sym2.mem_iff.mp h with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
  simpa only [finiteBoxCut, ite_eq_left hall] using hcut

/-- Finite witnessed frozen advances eventually preserve the exact
directed finite full path, independently of all retention choices. -/
theorem eventually_pathEntry_forward (ω : Environment d) (boxes : ℕ → Finset (Site d))
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (s : State d) (m : ℕ) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) (cuts n)
      ∀ a b : V.ActiveDart ω, finiteDartName V a.val = .inl s →
        finiteDartName V b.val = .inl (stateAt ω s m) → V.pathEntry ω b = V.pathEntry ω a := by
  have hc (k : Fin m) := eventual_finiteBoxCut_eq_false boxes cuts hex hcuts (stateAt ω s k)
  filter_upwards [eventually_all.mpr hc] with n hn
  dsimp only
  intro a b ha hb
  exact pathEntry_of_frozen_prefix _ ω a b s m ha hb (fun k hk => hn ⟨k,hk⟩)

/-- Directed two-sided finite witnesses preserve the finite full path
for any fixed integer advance along the original frozen trajectory. -/
theorem eventually_pathEntry_shift (ω : Environment d) (boxes : ℕ → Finset (Site d))
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (s : State d) (m : ℤ) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) (cuts n)
      ∀ a b : V.ActiveDart ω, finiteDartName V a.val = .inl s →
        finiteDartName V b.val = .inl (stateAtInt ω s m) → V.pathEntry ω b = V.pathEntry ω a := by
  by_cases hm : 0 ≤ m
  · rw [← Int.toNat_of_nonneg hm]
    exact eventually_pathEntry_forward ω boxes cuts hex hcuts s m.toNat
  · let k := (-m).toNat
    have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hback : stateAt ω (stateAtInt ω s m) k = s := by
      change stateAtInt ω (stateAtInt ω s m) (k : ℤ) = s
      rw [stateAtInt_add,hk,neg_add_cancel,stateAtInt_zero]
    filter_upwards [eventually_pathEntry_forward ω boxes cuts hex hcuts (stateAtInt ω s m) k]
      with n hn
    dsimp only
    intro a b ha hb
    exact (hn b a hb (hback.symm ▸ ha)).symm

/-- Locally uncut crossing reverses the directed finite full path at
the physical opposite half-port. -/
theorem eventually_pathEntry_reverse (ω : Environment d) (boxes : ℕ → Finset (Site d))
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (s : State d) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) (cuts n)
      ∀ a b : V.ActiveDart ω, finiteDartName V a.val = .inl s →
        finiteDartName V b.val = .inl (reverseState s) →
          V.pathEntry ω b = V.reverseJump ω ∅ (V.pathEntry ω a) := by
  filter_upwards [eventual_finiteBoxCut_eq_false boxes cuts hex hcuts s] with n hn
  dsimp only
  intro a b ha hb
  let V := CutVolume.mk (boxes n) (cuts n)
  let A := V.alternating ω (∅ : Finset (Site d))
  have he : A.cross a = b := by
    apply Subtype.ext
    apply finiteDartName_injective
    change finiteDartName V (V.cross a.val) = finiteDartName V b.val
    rw [finiteDartName_cross_boxCut,ha,hb]
    have hc : finiteBoxCut V (physicalBond s) = false := hn
    simp [namedCross,hc]
  rw [← he]
  exact V.pathEntry_cross ω a

end LorentzMirror.Homogenization
