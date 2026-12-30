import LorentzMirror.Homogenization.CoordinateReadout
import LorentzMirror.Foundation.Stationary

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Translation of a physical unoriented bond. -/
def shiftBond (x : Site d) : PhysicalBond d ≃ PhysicalBond d where
  toFun := Sym2.map (x + ·)
  invFun := Sym2.map (-x + ·)
  left_inv := Sym2.ind fun a b => by simp [Sym2.map_mk, ← add_assoc]
  right_inv := Sym2.ind fun a b => by simp [Sym2.map_mk, ← add_assoc]

@[simp] theorem physicalBond_shiftState (x : Site d) (a : State d) :
    physicalBond (shiftState x a) = shiftBond x (physicalBond a) := by
  simp [shiftBond, physicalBond, shiftState, Sym2.map_mk, add_assoc]

@[simp] theorem reverseState_shiftState (x : Site d) (a : State d) :
    reverseState (shiftState x a) = shiftState x (reverseState a) := by
  simp [reverseState, shiftState, add_assoc]

/-- Move the root to zero, translating both sets of independent labels. -/
def translateCutSample (x : Site d) (z : CutSampleSpace d) : CutSampleSpace d :=
  (translate x z.1, z.2 ∘ shiftBond x)

theorem translateCutSample_preserves (p : ℝ) (rate : I) (x : Site d) :
    MeasurePreserving (translateCutSample x) (cutSampleLaw d p rate) (cutSampleLaw d p rate) := by
  have hmeas : Measurable (fun c : PhysicalBond d → Bool => c ∘ shiftBond x) :=
    measurable_pi_iff.mpr fun b => measurable_pi_apply (shiftBond x b)
  have hcut : MeasurePreserving (fun c : PhysicalBond d → Bool => c ∘ shiftBond x)
      (latticeCutLaw d rate) (latticeCutLaw d rate) := by
    refine ⟨hmeas, ?_⟩
    have he : (fun c : PhysicalBond d → Bool => c ∘ shiftBond x) =
        (MeasurableEquiv.piCongrLeft (fun _ : PhysicalBond d => Bool) (shiftBond x).symm :
          (PhysicalBond d → Bool) ≃ᵐ (PhysicalBond d → Bool)) := by
      funext c b
      symm
      change (MeasurableEquiv.piCongrLeft (fun _ : PhysicalBond d => Bool)
        (shiftBond x).symm) c b = c (shiftBond x b)
      simpa only [Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (shiftBond x).symm
          (β := fun _ : PhysicalBond d => Bool) c (shiftBond x b))
    rw [he]
    unfold latticeCutLaw
    exact Measure.infinitePi_map_piCongrLeft
      (fun _ : PhysicalBond d => ProbabilityTheory.bernoulliMeasure true false rate)
      (shiftBond x).symm
  exact (translate_preserves p x).prod hcut

/-- The recentered box contains exactly the sites whose translates are in
the original box. -/
def rebaseBox (V : Finset (Site d)) (x : Site d) : Finset (Site d) :=
  V.map ⟨fun y => -x + y, fun _ _ h => add_left_cancel h⟩

@[simp] theorem mem_rebaseBox (V : Finset (Site d)) (x y : Site d) :
    y ∈ rebaseBox V x ↔ x + y ∈ V := by
  rw [rebaseBox, Finset.mem_map]
  change (∃ z ∈ V, -x + z = y) ↔ x + y ∈ V
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [← add_assoc] using hz
  · intro hy
    exact ⟨x + y, hy, by simp [← add_assoc]⟩

theorem shiftedTerminalReadout (x : Site d) (ω : Environment d)
    (a : State d) {K L : Set (PhysicalBond d)}
    (hK : ∀ b : State d, physicalBond b ∈ K ↔ physicalBond (shiftState x b) ∈ L) :
    (terminalReadout (translate x ω) K a).map (fun b => (b.1, shiftState x b.2)) =
      terminalReadout ω L (shiftState x a) := by
  have hT (n : ℕ) :
      TerminalTraversal (translate x ω) K a n ↔ TerminalTraversal ω L (shiftState x a) n := by
    have hm (k : ℕ) : physicalBond (stateAt (translate x ω) a k) ∈ K ↔
        physicalBond (stateAt ω (shiftState x a) k) ∈ L := by
      rw [← stateAt_shiftState]
      exact hK _
    exact ⟨fun h => ⟨fun he => h.entry ((hK _).mpr he), h.positive,
      fun he => h.exit ((hm _).mpr he), fun k hk hl => (hm _).mp (h.interior k hk hl)⟩,
      fun h => ⟨fun he => h.entry ((hK _).mp he), h.positive,
      fun he => h.exit ((hm _).mp he), fun k hk hl => (hm _).mpr (h.interior k hk hl)⟩⟩
  rcases h : terminalReadout (translate x ω) K a with _ | ⟨n, b⟩
  · rcases h' : terminalReadout ω L (shiftState x a) with _ | ⟨n, b⟩
    · rfl
    · have ht := (hT n).mpr (terminalReadout_eq_some_iff.mp h').1
      rw [terminalReadout_eq_some_iff.mpr ⟨ht, rfl⟩] at h
      cases h
  · obtain ⟨ht, rfl⟩ := terminalReadout_eq_some_iff.mp h
    exact (terminalReadout_eq_some_iff.mpr ⟨(hT n).mp ht,
      (stateAt_shiftState ω x a n).symm⟩).symm

theorem bondMidpoint_shiftState (x : Site d) (a : State d) :
    bondMidpoint (shiftState x a) = realSite x + bondMidpoint a := by
  rw [bondMidpoint, bondMidpoint, reverseState_shiftState]
  change (1 / 2 : ℝ) • (realSite (x + a.1) + realSite (x + (reverseState a).1)) =
    realSite x + (1 / 2 : ℝ) • (realSite a.1 + realSite (reverseState a).1)
  rw [realSite_add, realSite_add]
  module

theorem readoutCoordinateEnergy_shift (i : Fin d) (x : Site d) (a : State d)
    (r : Option (ℕ × State d)) :
    readoutCoordinateEnergy i (shiftState x a)
      (r.map (fun b => (b.1, shiftState x b.2))) = readoutCoordinateEnergy i a r := by
  cases r with
  | none => rfl
  | some r =>
    simp only [Option.map_some, readoutCoordinateEnergy, bondMidpoint_shiftState,
      add_sub_add_left_eq_sub]

theorem boxCoordinateAt_rebase (i : Fin d) (V : Finset (Site d)) (x : Site d)
    (v : Port d) (z : CutSampleSpace d) :
    boxCoordinateAt i V x v z =
      boxCoordinateAt i (rebaseBox V x) 0 v (translateCutSample x z) := by
  let a : State d := reverseState (0, v)
  have ha : shiftState x a = reverseState (x, v) := by
    rw [← reverseState_shiftState]
    simp [shiftState]
  have he := shiftedTerminalReadout x z.1 a
    (K := keptBonds (rebaseBox V x) (cutSet (translateCutSample x z).2))
    (L := keptBonds V (cutSet z.2)) (fun b => by
      rw [physicalBond_mem_keptBonds, physicalBond_mem_keptBonds,
        reverseState_shiftState, physicalBond_shiftState]
      simp [translateCutSample, cutSet, shiftState])
  change readoutCoordinateEnergy i (reverseState (x, v))
    (terminalReadout z.1 (keptBonds V (cutSet z.2)) (reverseState (x, v))) =
      readoutCoordinateEnergy i a (terminalReadout (translate x z.1)
        (keptBonds (rebaseBox V x) (cutSet (translateCutSample x z).2)) a)
  rw [← ha, ← he, readoutCoordinateEnergy_shift]

theorem infiniteCoordinateAt_rebase (i : Fin d) (x : Site d)
    (v : Port d) (z : CutSampleSpace d) :
    infiniteCoordinateAt i x v z = infiniteCoordinateAt i 0 v (translateCutSample x z) := by
  let a : State d := reverseState (0, v)
  have ha : shiftState x a = reverseState (x, v) := by
    rw [← reverseState_shiftState]
    simp [shiftState]
  have he := shiftedTerminalReadout x z.1 a
    (K := infiniteKept (translateCutSample x z).2)
    (L := infiniteKept z.2) (fun b => by
      rw [physicalBond_mem_infiniteKept, physicalBond_mem_infiniteKept, physicalBond_shiftState]
      rfl)
  change readoutCoordinateEnergy i (reverseState (x, v))
    (terminalReadout z.1 (infiniteKept z.2) (reverseState (x, v))) =
      readoutCoordinateEnergy i a
        (terminalReadout (translate x z.1) (infiniteKept (translateCutSample x z).2) a)
  rw [← ha, ← he, readoutCoordinateEnergy_shift]

end LorentzMirror.Homogenization
