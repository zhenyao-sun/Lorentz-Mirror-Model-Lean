import LorentzMirror.Moments.PhysicalExposureBridge
import LorentzMirror.Escape.Retention.CompressedPathBound
import LorentzMirror.Escape.Retention.CompressedPhysicalExitLaw
import LorentzMirror.Escape.Retention.CompressedPrefix

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

open Classical in
/-- The actual signed outside-core report has positive mass in the
augmented experiment at every interior density. Its observed field
is a compatible atom with a genuine fair-sign outcome. -/
theorem exposureFair_positive (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (p : ℝ) (hp : 0 < density p) (hp' : density p < 1) :
    let B := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    let hW := V.exposure_feasible ω s core flags hblank
    Retention.fairProfileLaw V.sites V.cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0 := by
  intro B known hW
  let w : Retention.MarkedProfile V.sites d := fun x => (flags x, ω x.val)
  have hm : w ∈ Finset.univ.map (B.compressedPhysicalProfile flags known hW) :=
    (B.mem_compressedPhysicalProfile_iff flags known hW w).2
      (V.exposure_observedProfile ω s core flags hblank)
  obtain ⟨X, _, hX⟩ := Finset.mem_map.mp hm
  let a := B.compressedFairProfile flags known hW X
  have hw : a.1 = w := hX
  have ha : a ∈ Finset.univ.map (B.compressedFairProfile flags known hW) :=
    Finset.mem_map.mpr ⟨X, Finset.mem_univ _, rfl⟩
  have hs := Retention.markedProfileLaw_atom p (w := w) (flags := flags) (fun x => ⟨rfl, hblank x⟩)
  have hmass : Retention.markedProfileLaw V.sites d p {w} ≠ 0 := by
    rw [hs, Retention.flagProfileWeight]
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    apply ne_of_gt
    cases hx : flags x
    · simp only [hx, Bool.false_eq_true, if_false, ENNReal.ofReal_pos, sub_pos]
      exact hp'
    · simp only [hx, if_true]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne'
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hatom : 0 < Retention.fairProfileAtom V.sites V.cuts p a := by
    unfold Retention.fairProfileAtom
    rw [hw]
    exact ENNReal.mul_pos hmass (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hsingle := Measure.le_sum
    (fun b => Retention.fairProfileAtom V.sites V.cuts p b • Measure.dirac b) a
  have hμ : 0 < Retention.fairProfileLaw V.sites V.cuts p {a} := by
    refine hatom.trans_le ?_
    simpa [Retention.fairProfileLaw, Measure.smul_apply] using
      (Measure.le_iff.mp hsingle {a} (measurableSet_singleton a))
  exact (hμ.trans_le (measure_mono (Set.singleton_subset_iff.mpr ha))).ne'

open Classical in
/-- Apply the exact augmented posterior after fixing this cut volume's
outside-core report and physical path signs. -/
theorem exposureFair_cond (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (p : ℝ) (hp : 0 < density p) (hp' : density p < 1)
    (D : Finset (V.exposureCompression ω s core flags hblank).graph.AcyclicAssignments) :
    let B := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    let hW := V.exposure_feasible ω s core flags hblank
    let image := B.compressedFairProfile flags known hW
    let μ := Retention.fairProfileLaw V.sites V.cuts p
    μ[↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map image) |
      ↑(Finset.univ.map image)] =
      (D.card : ℝ≥0∞) /
        (Fintype.card (V.exposureCompression ω s core flags hblank).graph.AcyclicAssignments : ℝ≥0∞) := by
  intro B known hW image μ
  exact B.compressedFairProfile_cond_active flags known hW p D
    (V.exposureFair_positive ω s core flags hblank p hp hp')

end LorentzMirror.Moments.CutVolume
