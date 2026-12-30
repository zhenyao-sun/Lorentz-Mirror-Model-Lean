import LorentzMirror.Affine.UnsignedReportTower
import LorentzMirror.Affine.SignedTraceBound

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine
open Moments Retention Homogenization DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

namespace CutVolume.SameUnsignedExposure

variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {core : Finset (Site d)}
  (H : SameUnsignedExposure V ω η core) (R : V.Orientation ω core) (O : V.Orientation η core)

/-- Transport the signed sum of the terminal-zero endpoint means to
one fixed unsigned graph. A flipped physical jump reverses only its
signed displacement, including for direct terminal arrows. -/
theorem signed_endpoint_mean_transport (p : ℝ) (axis : Fin d)
    (t : V.Interior ω core → ℝ) :
    let G := V.directed ω core R
    let N := V.directed η core O
    let u := t ∘ H.interiorEquiv.symm
    (∑ e : V.Arrow η core O, p * V.displacement η core O axis e *
      (zeroExtend u (N.tail e) + zeroExtend u (N.head e)) / 2) =
    ∑ e : V.Arrow ω core R, (p * V.displacement ω core R axis e *
      (zeroExtend t (G.tail e) + zeroExtend t (G.head e)) / 2) *
      realSign (O.forward (H.jump e.val)) := by
  intro G N u
  let J := H.interiorEquiv
  let ref := (H.symm).pullOrientation R
  let E := (H.fixedReferenceEquiv R).trans (arrowEquiv V η core ref O)
  have hz (x : V.Interior ω core ⊕ V.Terminal) :
      zeroExtend u (x.map J id) = zeroExtend t x := by
    cases x <;> simp [u,J]
  have hc (x : V.Interior ω core ⊕ V.Terminal) :
      V.coordinate η core axis (x.map J id) = V.coordinate ω core axis x := by
    cases x <;> rfl
  symm
  apply Finset.sum_equiv E (by simp)
  intro e _
  let x := G.tail e
  let y := G.head e
  have hx : V.activeTail η core (H.jump e.val) = x.map J id := H.activeTail_jump _
  have hy : V.activeTail η core (V.reverseJump η core (H.jump e.val)) = y.map J id := by
    rw [← H.jump_reverse]
    exact H.activeTail_jump _
  by_cases hf : O.forward (H.jump e.val) = true
  · have ha : (E e).val = H.jump e.val := by
      change (changeArrow V η core ref O (H.fixedReferenceEquiv R e)).val = _
      rw [changeArrow]
      split
      · exact H.fixedReferenceEquiv_jump R e
      · rename_i hn
        exact False.elim (hn (by rwa [H.fixedReferenceEquiv_jump R]))
    have ht : N.tail (E e) = x.map J id := by
      change V.activeTail η core (E e).val = _
      rwa [ha]
    have hh : N.head (E e) = y.map J id := by
      change V.activeTail η core (V.reverseJump η core (E e).val) = _
      rwa [ha]
    have hdisp : V.displacement η core O axis (E e) = V.displacement ω core R axis e := by
      change V.coordinate η core axis (N.head (E e)) - V.coordinate η core axis (N.tail (E e)) =
        V.coordinate ω core axis y - V.coordinate ω core axis x
      rw [ht,hh,hc,hc]
    rw [hdisp,ht,hh,hz,hz,hf]
    simp [realSign,x,y]
  · have ha : (E e).val = V.reverseJump η core (H.jump e.val) := by
      change (changeArrow V η core ref O (H.fixedReferenceEquiv R e)).val = _
      rw [changeArrow]
      split
      · rename_i hp
        exact False.elim (hf (by rwa [H.fixedReferenceEquiv_jump R] at hp))
      · exact congrArg (V.reverseJump η core) (H.fixedReferenceEquiv_jump R e)
    have ht : N.tail (E e) = y.map J id := by
      change V.activeTail η core (E e).val = _
      rwa [ha]
    have hh : N.head (E e) = x.map J id := by
      change V.activeTail η core (V.reverseJump η core (E e).val) = _
      rwa [ha,V.reverseJump_reverseJump]
    have hdisp : V.displacement η core O axis (E e) = - V.displacement ω core R axis e := by
      change V.coordinate η core axis (N.head (E e)) - V.coordinate η core axis (N.tail (E e)) =
        -(V.coordinate ω core axis y - V.coordinate ω core axis x)
      rw [ht,hh,hc,hc]
      ring
    have hb := Bool.eq_false_iff.mpr hf
    rw [hdisp,ht,hh,hz,hz,hb]
    simp only [realSign,Bool.false_eq_true,if_false]
    change p * V.displacement ω core R axis e * (zeroExtend t x + zeroExtend t y) / 2 * (-1) =
      p * -V.displacement ω core R axis e * (zeroExtend t y + zeroExtend t x) / 2
    ring

end CutVolume.SameUnsignedExposure

namespace Raw

variable {d : ℕ} (V : CutVolume d) (core : Finset (Site d)) (a : VolumeFairProfile V)

set_option quotPrecheck false in
local notation "ω₀" => profileEnvironment V.sites a.1

/-- Charge representing the first projected affine residual on the
common reference graph of an actual unsigned report. -/
def unsignedProjectedCharge (R : V.Orientation ω₀ core)
    (project : (V.Interior ω₀ core → ℝ) →ₗ[ℝ] (V.Interior ω₀ core → ℝ))
    (p : ℝ) (axis : Fin d) (u : VolumeFairProfile V) (x : V.Interior ω₀ core) : ℝ :=
  ∑ e, Affine.CutVolume.oneArrowCharge V ω₀ core R project p axis e x *
    (Affine.CutVolume.referenceSign V ω₀ core e.val * unsignedReferenceSign V core a R u e)

/-- Every test of that reference charge is the corresponding test of
the first projected affine residual in the actual oriented sample. -/
theorem pair_unsignedProjectedCharge (R : V.Orientation ω₀ core)
    (project : (V.Interior ω₀ core → ℝ) →ₗ[ℝ] (V.Interior ω₀ core → ℝ))
    (p : ℝ) (axis : Fin d) (u : VolumeFairProfile V) (hu : u ∈ unsignedFibre V core a)
    (t : V.Interior ω₀ core → ℝ) :
    let η := profileEnvironment V.sites u.1
    let O := V.orientationFromSigns η core (V.pathSignsOfHalfSigns η u.2)
    let H := unsignedReport_common V core a u (Finset.mem_filter.mp hu).2.2.symm
    let N := V.directed η core O
    let v := project t ∘ H.interiorEquiv.symm
    (∑ x, t x * unsignedProjectedCharge V core a R project p axis u x) =
      ∑ e : V.Arrow η core O, p * V.displacement η core O axis e *
        (zeroExtend v (N.tail e) + zeroExtend v (N.head e)) / 2 := by
  intro η O H N v
  have hsign (e : V.Arrow ω₀ core R) :
      unsignedReferenceSign V core a R u e = realSign (O.forward (H.jump e.val)) := by
    unfold unsignedReferenceSign
    exact dif_pos H
  have h := H.signed_endpoint_mean_transport R O p axis (project t)
  rw [h]
  unfold unsignedProjectedCharge
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hsum :
      (∑ x, t x * (Affine.CutVolume.oneArrowCharge V ω₀ core R project p axis e x *
        (Affine.CutVolume.referenceSign V ω₀ core e.val * unsignedReferenceSign V core a R u e))) =
      (∑ x, t x * Affine.CutVolume.oneArrowCharge V ω₀ core R project p axis e x) *
        (Affine.CutVolume.referenceSign V ω₀ core e.val * unsignedReferenceSign V core a R u e) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he := Affine.CutVolume.pair_oneArrowCharge V ω₀ core R project p axis e t
  dsimp only at he
  have hs : (Affine.CutVolume.referenceSign V ω₀ core e.val)^2 = 1 := by
    unfold Affine.CutVolume.referenceSign
    split <;> norm_num
  rw [hsum,he,hsign e]
  calc
    _ = (Affine.CutVolume.referenceSign V ω₀ core e.val)^2 *
          (p * V.displacement ω₀ core R axis e *
            (zeroExtend (project t) ((V.directed ω₀ core R).tail e) +
              zeroExtend (project t) ((V.directed ω₀ core R).head e)) / 2) *
          realSign (O.forward (H.jump e.val)) := by ring
    _ = _ := by rw [hs,one_mul]

/-- On the physical unsigned posterior, covariance controls the true
projected trace with a single grounded reference operator. -/
theorem unsigned_projected_trace_le (R : V.Orientation ω₀ core)
    (project : (V.Interior ω₀ core → ℝ) →ₗ[ℝ] (V.Interior ω₀ core → ℝ))
    (p : ℝ) (axis : Fin d) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (mean : ∀ t x, (project t x)^2 ≤ M * (V.directed ω₀ core R).energy t)
    (cov : ∀ w : V.Arrow ω₀ core R → ℝ,
      (∫ u, (∑ e, w e * unsignedReferenceSign V core a R u e)^2
        ∂cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a)) ≤ C * ∑ e, (w e)^2) :
    (∫ u, dualEnergy (V.directed ω₀ core R) (V.reachesGround ω₀ core R)
      (unsignedProjectedCharge V core a R project p axis u)
        ∂cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a)) ≤
      C * M * ∑ e, (p * V.displacement ω₀ core R axis e)^2 := by
  let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))
  let sign (u : VolumeFairProfile V) (e : V.Arrow ω₀ core R) :=
    Affine.CutVolume.referenceSign V ω₀ core e.val * unsignedReferenceSign V core a R u e
  apply Affine.CutVolume.signed_residual_dual_le_of_sign_covariance V ω₀ core R μ sign
    project p axis C M hC hM mean
  intro w
  have hs (e : V.Arrow ω₀ core R) :
      (Affine.CutVolume.referenceSign V ω₀ core e.val)^2 = 1 := by
    unfold Affine.CutVolume.referenceSign
    split <;> norm_num
  simpa only [sign, ← mul_assoc,mul_pow,hs,mul_one] using
    cov (fun e => w e * Affine.CutVolume.referenceSign V ω₀ core e.val)

end Raw
end
end LorentzMirror.Affine
