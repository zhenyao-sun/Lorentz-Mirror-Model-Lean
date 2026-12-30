import LorentzMirror.Homogenization.PositiveObservedStationarity

open Filter MeasureTheory Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem shiftBond_comp_add (x y : Site d) (a : PhysicalBond d) :
    shiftBond x (shiftBond y a) = shiftBond (x+y) a := by
  cases a using Sym2.ind
  simp [shiftBond,Sym2.map_mk,add_assoc]

/-- Translate the marked cut lattice and the compatible grid phase. -/
def shiftPositiveGeometry (q : Site d) (z : RootedGridSample b d) : RootedGridSample b d :=
  (translateGridDigits q z.1,translateMarkedCutSample (cellOffset B q) z.2)

set_option maxHeartbeats 550000 in
private theorem finiteMarkedGridCore_translatePositiveGeometry
    (L M K slope : ℝ) (q : Site d) (z : RootedGridSample b d) (n : ℕ)
    (hq : cellOffset B q ∈ digitRootBox B (fun j k => z.1 (j,k)) n) :
    let z' := shiftPositiveGeometry (B := B) q z
    finiteMarkedGridCore (B := B) L M K slope (fun y => (z'.2.1 y).1) (fun y => (z'.2.1 y).2)
      (fun j k => z'.1 (j,k)) z'.2.2 n =
    rebaseBox (finiteMarkedGridCore (B := B) L M K slope (fun y => (z.2.1 y).1)
      (fun y => (z.2.1 y).2) (fun j k => z.1 (j,k)) z.2.2 n) (cellOffset B q) := by
  intro z'
  let X := cellOffset B q
  let old := ambientCellCorner B (digitAmbientRoot (fun j k => z.1 (j,k)) n)
  let new := ambientCellCorner B (digitAmbientRoot (fun j k => z'.1 (j,k)) n)
  have hcorner : new = old + X := ambientCellCorner_translateGridDigits q z.1 n hq
  let m (x : Site d) := (z.2.1 (-old + x)).1
  let ω : Environment d := fun x => (z.2.1 (-old + x)).2
  let cut := z.2.2 ∘ shiftBond (-old)
  have hold := finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K slope
    m ω cut (fun j k => z.1 (j,k)) n
  have hnew := finiteMarkedGridCore_eq_rebase_uncentered (B := B) L M K slope
    m ω cut (fun j k => z'.1 (j,k)) n
  change finiteMarkedGridCore (B := B) L M K slope
    (fun y => m (old+y)) (translate old ω) (fun j k => z.1 (j,k)) (cut ∘ shiftBond old) n = _ at hold
  change finiteMarkedGridCore (B := B) L M K slope
    (fun y => m (new+y)) (translate new ω) (fun j k => z'.1 (j,k)) (cut ∘ shiftBond new) n = _ at hnew
  have hmold : (fun y => m (old+y)) = (fun y => (z.2.1 y).1) := by
    funext y
    simp [m,← add_assoc]
  have hωold : translate old ω = fun y => (z.2.1 y).2 := by
    funext y
    simp [ω,translate,← add_assoc]
  have hmnew : (fun y => m (new+y)) = (fun y => (z'.2.1 y).1) := by
    funext y
    simp [m,hcorner,← add_assoc,z',shiftPositiveGeometry,translateMarkedCutSample,X]
  have hωnew : translate new ω = fun y => (z'.2.1 y).2 := by
    funext y
    simp [ω,translate,hcorner,← add_assoc,z',shiftPositiveGeometry,translateMarkedCutSample,X]
  have hcutold : cut ∘ shiftBond old = z.2.2 := by
    funext e
    exact congrArg z.2.2 ((shiftBond old).symm_apply_apply e)
  have hcutnew : cut ∘ shiftBond new = z'.2.2 := by
    funext e
    change z.2.2 (shiftBond (-old) (shiftBond new e)) = z.2.2 (shiftBond X e)
    rw [hcorner,shiftBond_comp_add,neg_add_cancel_left]
  rw [hmold,hωold,hcutold] at hold
  rw [hmnew,hωnew,hcutnew] at hnew
  rw [hold,hnew]
  change rebaseBox _ new = rebaseBox (rebaseBox _ old) X
  rw [hcorner]
  ext y
  simp only [mem_rebaseBox]
  rw [add_assoc]


/-- Positive-cut retained core represented by finite-box exhaustion. -/
def positiveSampleCore (L M K slope : ℝ) (z : RootedGridSample b d) : Set (Site d) :=
  {x | ∀ᶠ n in atTop, x ∈ finiteMarkedGridCore (B := B) L M K slope
     (sampleMark z) (sampleMatching z) (sampleDigits z) (sampleCut z) n}

theorem measurableSet_positiveSampleCore (L M K slope : ℝ) (x : Site d) :
    MeasurableSet {z : RootedGridSample b d | x ∈ positiveSampleCore (B := B) L M K slope z} := by
  rw [show {z : RootedGridSample b d | x ∈ positiveSampleCore (B := B) L M K slope z} =
    ⋃ j : ℕ, ⋂ n : ℕ, ⋂ _ : j ≤ n, {z : RootedGridSample b d | x ∈
      finiteMarkedGridCore (B := B) L M K slope (sampleMark z) (sampleMatching z)
        (sampleDigits z) (sampleCut z) n} from by ext z; simp [positiveSampleCore,eventually_atTop]]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_finiteMarkedGridCore (B := B) L M K slope n x

theorem shiftPositiveGeometry_preserves (p : ℝ) (rate : I) (q : Site d) :
    MeasurePreserving (shiftPositiveGeometry (B := B) (b := b) q)
      ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate))
      ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  exact (translateGridDigits_preserves q).prod (translateMarkedCutSample_preserves p rate (cellOffset B q))

theorem ae_positiveSampleCore_translate (L M K slope : ℝ) (p : ℝ) (rate : I) (hb : 1 < b) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate), ∀ q x,
      x ∈ positiveSampleCore (B := B) L M K slope (shiftPositiveGeometry (B := B) q z) ↔
        cellOffset B q + x ∈ positiveSampleCore (B := B) L M K slope z := by
  have hbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
      (ν := markedCutSampleLaw d p rate)).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  filter_upwards [hbox] with z hz
  intro q x
  change (∀ᶠ n in atTop, x ∈ _) ↔ (∀ᶠ n in atTop, cellOffset B q + x ∈ _)
  apply Filter.eventually_congr
  filter_upwards [hz (cellOffset B q)] with n hq
  have hh := finiteMarkedGridCore_translatePositiveGeometry L M K slope q z n hq
  change finiteMarkedGridCore (B := B) L M K slope (sampleMark (shiftPositiveGeometry (B := B) q z))
    (sampleMatching (shiftPositiveGeometry (B := B) q z)) (sampleDigits (shiftPositiveGeometry (B := B) q z))
    (sampleCut (shiftPositiveGeometry (B := B) q z)) n = _ at hh
  rw [hh,mem_rebaseBox]
  rfl

theorem ae_positiveSampleCore_eq (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hb : 1 < b) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedCutSampleLaw d p rate),
      positiveSampleCore (B := B) L M K slope z =
        infiniteMarkedGridCore (B := B) L M K slope (sampleMark z) (sampleMatching z)
          (sampleDigits z) (sampleCut z) := by
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  let κ := latticeCutLaw d rate
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  let a := measurePreserving_prodAssoc γ ν κ
  let E : Set (RootedGridSample b d) := {z |
      positiveSampleCore (B := B) L M K slope z =
        infiniteMarkedGridCore (B := B) L M K slope (sampleMark z) (sampleMatching z)
          (sampleDigits z) (sampleCut z)}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ x : Site d, {z : RootedGridSample b d |
      x ∈ positiveSampleCore (B := B) L M K slope z ↔
        x ∈ infiniteMarkedGridCore (B := B) L M K slope (sampleMark z) (sampleMatching z)
          (sampleDigits z) (sampleCut z)} from by ext z; simp [E,Set.ext_iff]]
    exact MeasurableSet.iInter fun x =>
      (measurableSet_positiveSampleCore (B := B) L M K slope x).iff
        (measurableSet_infiniteMarkedGridCore (B := B) L M K slope x)
  change ∀ᵐ z ∂γ.prod (ν.prod κ), z ∈ E
  rw [← a.map_eq]
  apply (ae_map_iff a.measurable.aemeasurable hE).mpr
  apply (Measure.ae_prod_iff_ae_ae (a.measurable hE)).mpr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := γ) (ν := ν)).ae
    (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))] with z hd
  filter_upwards [markedGridCore_eventually_ae (B := B) L M K slope
    (fun x => (z.2 x).1) (fun x => (z.2 x).2) (fun i n => z.1 (i,n)) (NeZero.pos b) rate hpos hd]
    with cut hc
  ext x
  change (∀ᶠ n in atTop, x ∈ _) ↔ _
  constructor
  · intro hh
    exact (hh.and (hc x)).exists.choose_spec.2.mp (hh.and (hc x)).exists.choose_spec.1
  · intro hh
    exact (hc x).mono fun _ hn => hn.mpr hh

end LorentzMirror.Homogenization
