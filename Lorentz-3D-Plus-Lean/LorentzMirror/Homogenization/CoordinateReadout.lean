import LorentzMirror.Homogenization.RootedEnergy
import LorentzMirror.Homogenization.BoxRestriction
import LorentzMirror.Homogenization.TransportCoefficient

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

local instance coordinateReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance coordinateReadoutSingleton : MeasurableSingletonClass (Option (ℕ × State d)) :=
  ⟨fun _ => trivial⟩

/-- Squared physical displacement along the specified coordinate. -/
noncomputable def readoutCoordinateEnergy (i : Fin d) (a : State d) :
    Option (ℕ × State d) → ℝ
  | none => 0
  | some (_, b) => ((bondMidpoint b - bondMidpoint a) i) ^ 2

theorem readoutCoordinateEnergy_nonneg (i : Fin d) (a : State d) (e : Option (ℕ × State d)) :
    0 ≤ readoutCoordinateEnergy i a e := by
  cases e <;> simp [readoutCoordinateEnergy, sq_nonneg]

theorem readoutCoordinateEnergy_le (i : Fin d) (a : State d) (e : Option (ℕ × State d)) :
    readoutCoordinateEnergy i a e ≤ readoutEnergy a e := by
  cases e with
  | none => rfl
  | some k =>
    have h := PiLp.norm_apply_le (bondMidpoint k.2 - bondMidpoint a) i
    change ((bondMidpoint k.2 - bondMidpoint a) i) ^ 2 ≤ ‖bondMidpoint k.2 - bondMidpoint a‖ ^ 2
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem norm_readoutCoordinateEnergy_le (i : Fin d) (ω : Environment d)
    (kept : Set (PhysicalBond d)) (a : State d) :
    ‖readoutCoordinateEnergy i a (terminalReadout ω kept a)‖ ≤
      (terminalTime ω kept a + 1 : ℝ) ^ 2 := by
  rw [Real.norm_of_nonneg (readoutCoordinateEnergy_nonneg _ _ _)]
  exact (readoutCoordinateEnergy_le _ _ _).trans ((le_abs_self _).trans
    (norm_readoutEnergy_le ω kept a))

theorem readoutCoordinateEnergy_cutVolume (V : CutVolume d) (ω : Environment d)
    (i : Fin d) (t : V.Terminal) :
    readoutCoordinateEnergy i (reverseState t.val.state)
      (terminalReadout ω (keptBonds V.sites V.cuts) (reverseState t.val.state)) =
      (V.terminalDisplacement ω t i) ^ 2 := by
  obtain ⟨n, hn⟩ := terminalReadout_cutVolume V ω t
  rw [hn]
  simp [readoutCoordinateEnergy, CutVolume.terminalDisplacement, bondMidpoint_terminal]

/-- A traversal entering the box across an incoming terminal observes
the frozen matching only inside the box. -/
theorem stateAt_agrees_through_terminal {V : Finset (Site d)}
    {ω ω' : Environment d} (hω : ∀ x ∈ V, ω x = ω' x)
    {a : State d} (ha : (reverseState a).1 ∈ V) {n : ℕ}
    {cut : Set (PhysicalBond d)}
    (h : TerminalTraversal ω (keptBonds V cut) a n) :
    ∀ k ≤ n, stateAt ω' a k = stateAt ω a k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateAt_succ, stateAt_succ, ih (Nat.le_of_succ_le hk)]
    have hv : (reverseState (stateAt ω a k)).1 ∈ V := by
      cases k with
      | zero => exact ha
      | succ k => exact (physicalBond_mem_keptBonds.mp
          (h.interior (k + 1) (by omega) (by omega))).2.2
    change ((stateAt ω a k).1 + (stateAt ω a k).2.displacement,
      ω' ((reverseState (stateAt ω a k)).1) (stateAt ω a k).2.opposite) =
      ((stateAt ω a k).1 + (stateAt ω a k).2.displacement,
      ω ((reverseState (stateAt ω a k)).1) (stateAt ω a k).2.opposite)
    rw [hω _ hv]

theorem terminalReadout_agrees_on_box {V : Finset (Site d)}
    {ω ω' : Environment d} (hω : ∀ x ∈ V, ω x = ω' x)
    {a : State d} (ha : (reverseState a).1 ∈ V) {cut : Set (PhysicalBond d)} :
    terminalReadout ω' (keptBonds V cut) a = terminalReadout ω (keptBonds V cut) a := by
  have he (ω₁ ω₂ : Environment d) (hω : ∀ x ∈ V, ω₁ x = ω₂ x)
      (n : ℕ) (b : State d)
      (h : terminalReadout ω₁ (keptBonds V cut) a = some (n, b)) :
      terminalReadout ω₂ (keptBonds V cut) a = some (n, b) := by
    obtain ⟨ht, hb⟩ := terminalReadout_eq_some_iff.mp h
    have hs := stateAt_agrees_through_terminal hω ha ht
    refine terminalReadout_eq_some_iff.mpr ⟨⟨ht.entry, ht.positive, ?_, ?_⟩, ?_⟩
    · simpa only [hs n le_rfl] using ht.exit
    · intro k hk hkn
      simpa only [hs k hkn.le] using ht.interior k hk hkn
    · exact (hs n le_rfl).trans hb
  cases h : terminalReadout ω (keptBonds V cut) a with
  | some z => exact he ω ω' hω z.1 z.2 h
  | none =>
    cases h' : terminalReadout ω' (keptBonds V cut) a with
    | none => rfl
    | some z =>
      rw [he ω' ω (fun x hx => (hω x hx).symm) z.1 z.2 h'] at h
      cases h

/-- Actual finite-box energy with terminal labels encoded by site and port. -/
noncomputable def boxCoordinateAt (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) (z : CutSampleSpace d) : ℝ :=
  let a := reverseState (x, v)
  readoutCoordinateEnergy i a (terminalReadout z.1 (keptBonds V (cutSet z.2)) a)

noncomputable def infiniteCoordinateAt (i : Fin d)
    (x : Site d) (v : Port d) (z : CutSampleSpace d) : ℝ :=
  let a := reverseState (x, v)
  readoutCoordinateEnergy i a (terminalReadout z.1 (infiniteKept z.2) a)

theorem measurable_boxCoordinateAt (i : Fin d) (V : Finset (Site d))
    (x : Site d) (v : Port d) : Measurable (boxCoordinateAt i V x v) :=
  (measurable_of_countable (readoutCoordinateEnergy i (reverseState (x, v)))).comp
    (measurable_boxTerminalReadout (reverseState (x, v)) V)

theorem measurable_infiniteCoordinateAt (i : Fin d) (x : Site d) (v : Port d) :
    Measurable (infiniteCoordinateAt i x v) :=
  (measurable_of_countable (readoutCoordinateEnergy i (reverseState (x, v)))).comp
    (measurable_infiniteTerminalReadout (reverseState (x, v)))

end LorentzMirror.Homogenization
