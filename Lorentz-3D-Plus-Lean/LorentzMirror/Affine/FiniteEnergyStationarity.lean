import LorentzMirror.Affine.HomogenizedCoefficient
import LorentzMirror.Homogenization.SpatialEnergy
import LorentzMirror.Moments.FullBoxCoreReport

open Filter MeasureTheory Set
open scoped Classical Topology unitInterval ENNReal BigOperators

namespace LorentzMirror.Affine

open Moments Retention Homogenization

/-- Physical port sum for the terminal energy on any finite site set. -/
theorem terminalAffineEnergy_eq_box_average {d : ℕ} {p : ℝ} (hp : 0 < p) (V : Finset (Site d))
    (rate : I) (i : Fin d) :
    terminalAffineEnergy i V p rate =
      (p / 2) * ((∑ x : V, ∑ v : Port d, ∫ z,
        boxCoordinateAt i (V) x.val v z ∂cutSampleLaw d p rate) /
        (V).card) := by
  classical
  let f (z : FiniteSample V) := ∑ x : V, ∑ v : Port d, finiteCoordinateAt i V x v z
  have henergy (z : FiniteSample V) :
      (∑ t : (sampleVolume V z.2).Terminal,
        (p * ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i)) ^ 2) / 2 =
        (p ^ 2 / 2) * f z := by
    simp only [mul_pow, ← Finset.mul_sum, finiteCoordinateAt_sum, f]
    ring
  unfold terminalAffineEnergy
  dsimp only
  have heq : (∫ z : FiniteSample V,
      (∑ t : (sampleVolume V z.2).Terminal,
        (p * ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i)) ^ 2) / 2
        ∂finiteLaw V p rate) = (p ^ 2 / 2) * ∫ z, f z ∂finiteLaw V p rate := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ henergy)
  change (∫ z : FiniteSample V,
    (∑ t : (sampleVolume V z.2).Terminal,
      (p * ((sampleVolume V z.2).terminalDisplacement (extendSample V z.1) t i)) ^ 2) / 2
    ∂finiteLaw V p rate) / (p * V.card) = _
  rw [heq]
  have hsum : ∫ z, f z ∂finiteLaw V p rate =
      ∑ x : V, ∑ v : Port d, ∫ z, boxCoordinateAt i V x.val v z ∂cutSampleLaw d p rate := by
    unfold f
    have hi (x : V) (v : Port d) :
        Integrable (finiteCoordinateAt i V x.val v) (finiteLaw V p rate) :=
      (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
    rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun v _ => hi x v)]
    apply Finset.sum_congr rfl
    intro x _
    rw [integral_finset_sum _ (fun v _ => hi x v)]
    apply Finset.sum_congr rfl
    intro v _
    rw [← restrictCutSample_map, integral_map (measurable_restrictCutSample V).aemeasurable
      (measurable_of_countable (finiteCoordinateAt i V x.val v)).aestronglyMeasurable]
    simp_rw [finiteCoordinateAt_restrict i V x.property v]
  rw [hsum]
  rw [div_mul_eq_div_div]
  have he : p ^ 2 / 2 / p = p / 2 := by
    field_simp [hp.ne']
  rw [mul_comm (p ^ 2 / 2), mul_div_assoc, he]
  ring

theorem boxCoordinateAt_integral_rebase (p : ℝ) (rate : I) {d : ℕ}
    (i : Fin d) (V : Finset (Site d)) (x : Site d) (v : Port d) :
    (∫ z, boxCoordinateAt i V x v z ∂cutSampleLaw d p rate) =
    ∫ z, boxCoordinateAt i (rebaseBox V x) 0 v z ∂cutSampleLaw d p rate := by
  have h := translateCutSample_preserves p rate x
  nth_rw 2 [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable
    (measurable_boxCoordinateAt i (rebaseBox V x) 0 v).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun z => boxCoordinateAt_rebase i V x v z))

private theorem rebaseBox_comp {d : ℕ} (V : Finset (Site d)) (x y : Site d) :
    rebaseBox (rebaseBox V x) y = rebaseBox V (x+y) := by
  ext z
  simp only [mem_rebaseBox]
  rw [add_assoc]

/-- Recentring the finite affine energy preserves the original
independent physical mark and cut distribution. -/
theorem terminalAffineEnergy_rebase {d : ℕ} {p : ℝ} (hp : 0 < p)
    (axis : Fin d) (V : Finset (Site d)) (x : Site d) (rate : I) :
    terminalAffineEnergy axis (rebaseBox V x) p rate = terminalAffineEnergy axis V p rate := by
  let e : (rebaseBox V x : Finset (Site d)) ≃ V := {
    toFun := fun y => ⟨x+y.val,(mem_rebaseBox V x _).mp y.property⟩
    invFun := fun y => ⟨y.val-x,(mem_rebaseBox V x _).mpr (by simpa [add_comm x,sub_add_cancel] using y.property)⟩
    left_inv := fun y => Subtype.ext (by dsimp; abel)
    right_inv := fun y => Subtype.ext (by dsimp; abel) }
  have hc : (rebaseBox V x).card = V.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [terminalAffineEnergy_eq_box_average hp,terminalAffineEnergy_eq_box_average hp,hc]
  congr 2
  refine Fintype.sum_equiv e _ _ (fun y => ?_)
  apply Finset.sum_congr rfl
  intro v _
  change (∫ z, boxCoordinateAt axis (rebaseBox V x) y.val v z ∂cutSampleLaw d p rate) =
    ∫ z, boxCoordinateAt axis V (x+y.val) v z ∂cutSampleLaw d p rate
  rw [boxCoordinateAt_integral_rebase p rate axis (rebaseBox V x) y.val v,
    boxCoordinateAt_integral_rebase p rate axis V (x+y.val) v]
  rw [rebaseBox_comp]

theorem terminalAffineEnergy_cellSites_eq_coordinateEnergy {d : ℕ} {p : ℝ}
    (hp : 0 < p) (axis : Fin d) (anchor : Site d) (side : ℕ) (rate : I) :
    terminalAffineEnergy axis (Moments.CutVolume.cellSites anchor side) p rate =
      coordinateEnergy p side rate axis := by
  rw [← terminalAffineEnergy_cube]
  let x : Site d := (fun _ => -((side/2 : ℕ) : ℤ))-anchor
  have he : rebaseBox (cube d side) x = Moments.CutVolume.cellSites anchor side := by
    classical
    rw [cube_eq_cellSites_centered]
    ext z
    rw [mem_rebaseBox]
    unfold Moments.CutVolume.cellSites
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor <;> rintro ⟨u,hu⟩ <;> refine ⟨u,?_⟩
    · funext j
      have h := congrFun hu j
      simp only [x,Pi.sub_apply,Pi.add_apply] at h ⊢
      linarith
    · funext j
      have h := congrFun hu j
      simp only [x,Pi.sub_apply,Pi.add_apply] at h ⊢
      linarith
  rw [← he,terminalAffineEnergy_rebase hp]

end LorentzMirror.Affine
