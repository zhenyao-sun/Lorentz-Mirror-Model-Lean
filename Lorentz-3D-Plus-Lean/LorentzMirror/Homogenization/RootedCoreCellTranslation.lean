import LorentzMirror.Homogenization.GridCellTranslation
import LorentzMirror.Homogenization.RootedZeroCurrentLaw

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The physical translation determined by a whole-cell offset. -/
def cellOffset (B : ℕ) (q : Site d) : Site d := fun j => (B : ℤ) * q j

/-- Shift the original marks and frozen matching field together with
the compatible hierarchy digits. -/
def translateZeroGeometry (q : Site d) (z : RootedZeroCutSample b d) : RootedZeroCutSample b d :=
  (translateGridDigits q z.1, fun x => z.2 (cellOffset B q + x))

@[simp] theorem cellOffset_zero : cellOffset B (0 : Site d) = 0 := by
  funext i
  simp [cellOffset]

theorem cellOffset_add (q r : Site d) : cellOffset B (q+r) = cellOffset B q + cellOffset B r := by
  funext i
  simp [cellOffset,Pi.add_apply,mul_add]

@[simp] theorem translateZeroGeometry_zero (z : RootedZeroCutSample b d) :
    translateZeroGeometry (B := B) 0 z = z := by
  simp [translateZeroGeometry]

theorem translateZeroGeometry_add (q r : Site d) (z : RootedZeroCutSample b d) :
    translateZeroGeometry (B := B) q (translateZeroGeometry (B := B) r z) =
      translateZeroGeometry (B := B) (r+q) z := by
  simp only [translateZeroGeometry,translateGridDigits_add,cellOffset_add,← add_assoc]

theorem translateZeroGeometry_preserves (p : ℝ) (q : Site d) :
    MeasurePreserving (translateZeroGeometry (B := B) (b := b) q)
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  exact
  (translateGridDigits_preserves q).prod (translateMarkedEnvironment_preserves p (cellOffset B q))

private theorem finiteMarkedGridCore_translateZeroGeometry
    (L M K slope : ℝ) (q : Site d) (z : RootedZeroCutSample b d) (n : ℕ)
    (hq : cellOffset B q ∈ digitRootBox B (fun j k => z.1 (j,k)) n) :
    let z' := translateZeroGeometry (B := B) q z
    finiteMarkedGridCore (B := B) L M K slope (fun y => (z'.2 y).1) (fun y => (z'.2 y).2)
      (fun j k => z'.1 (j,k)) (fun _ => false) n =
    rebaseBox (finiteMarkedGridCore (B := B) L M K slope (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (fun j k => z.1 (j,k)) (fun _ => false) n) (cellOffset B q) := by
  intro z'
  let X := cellOffset B q
  let old := ambientCellCorner B (digitAmbientRoot (fun j k => z.1 (j,k)) n)
  let new := ambientCellCorner B (digitAmbientRoot (fun j k => z'.1 (j,k)) n)
  have hcorner : new = old + X := ambientCellCorner_translateGridDigits q z.1 n hq
  let m (x : Site d) := (z.2 (-old + x)).1
  let ω : Environment d := fun x => (z.2 (-old + x)).2
  have hold := finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K slope
    m ω (fun _ => false) (fun j k => z.1 (j,k)) n
  have hnew := finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K slope
    m ω (fun _ => false) (fun j k => z'.1 (j,k)) n
  change finiteMarkedGridCore (B := B) L M K slope
    (fun y => m (old+y)) (translate old ω) (fun j k => z.1 (j,k)) (fun _ => false) n = _ at hold
  change finiteMarkedGridCore (B := B) L M K slope
    (fun y => m (new+y)) (translate new ω) (fun j k => z'.1 (j,k)) (fun _ => false) n = _ at hnew
  have hmold : (fun y => m (old+y)) = (fun y => (z.2 y).1) := by
    funext y
    simp [m,← add_assoc]
  have hωold : translate old ω = fun y => (z.2 y).2 := by
    funext y
    simp [ω,translate,← add_assoc]
  have hmnew : (fun y => m (new+y)) = (fun y => (z'.2 y).1) := by
    funext y
    simp [m,hcorner,← add_assoc,z',translateZeroGeometry,X]
  have hωnew : translate new ω = fun y => (z'.2 y).2 := by
    funext y
    simp [ω,translate,hcorner,← add_assoc,z',translateZeroGeometry,X]
  rw [hmold,hωold] at hold
  rw [hmnew,hωnew] at hnew
  rw [hold,hnew]
  change rebaseBox _ new = rebaseBox (rebaseBox _ old) X
  rw [hcorner]
  ext y
  simp only [mem_rebaseBox]
  rw [add_assoc]

/-- The measurable uncut retained core is covariant under all
whole-cell translations on one common full-measure event. -/
theorem ae_zeroSampleCore_translate (L M K slope : ℝ) (p : ℝ) (hb : 1 < b) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      ∀ q x, x ∈ zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z) ↔
        cellOffset B q + x ∈ zeroSampleCore (B := B) L M K slope z := by
  have hbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
      (ν := markedEnvironmentLaw d p)).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  filter_upwards [hbox] with z hz
  intro q x
  change (∀ᶠ n in atTop, x ∈ _) ↔ (∀ᶠ n in atTop, cellOffset B q + x ∈ _)
  apply Filter.eventually_congr
  filter_upwards [hz (cellOffset B q)] with n hq
  rw [finiteMarkedGridCore_translateZeroGeometry L M K slope q z n hq,mem_rebaseBox]

end LorentzMirror.Homogenization
