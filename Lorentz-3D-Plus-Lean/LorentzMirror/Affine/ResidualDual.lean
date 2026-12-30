import LorentzMirror.Affine.SignedResidual

open MeasureTheory
open scoped BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

noncomputable section
open Classical

/-- The sitewise charge of the signed affine term for one reference
arrow, with a linear cell-test projection. -/
def oneArrowCharge (project : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (p : ℝ) (axis : Fin d) (e : V.Arrow ω core O) (x : V.Interior ω core) : ℝ :=
  let G := V.directed ω core O
  referenceSign V ω core e.val * (p * V.displacement ω core O axis e) *
    (zeroExtend (project (Pi.single x 1)) (G.tail e) +
     zeroExtend (project (Pi.single x 1)) (G.head e)) / 2

/-- The first affine residual term as a charge before taking the dual norm. -/
theorem signed_residual_charge_representation
    (project : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (p : ℝ) (axis : Fin d) (t : V.Interior ω core → ℝ) (coins : V.PathCoins ω) :
    let O' := V.orientationFromSigns ω core (V.signsOfCoins ω coins)
    (∑ x, t x * ∑ e, oneArrowCharge V ω core O project p axis e x *
      V.coinSign ω (fullPathLabel V ω core e.val) coins) =
    ∑ e : V.Arrow ω core O', increment V ω core (V.signsOfCoins ω coins) axis p e *
        (zeroExtend (project t) ((V.directed ω core O').tail e) +
         zeroExtend (project t) ((V.directed ω core O').head e)) / 2 := by
  let H := (extendLinear (I := V.Interior ω core) (T := V.Terminal)).comp project
  have hspan : (∑ x, t x • Pi.single x (1 : ℝ)) = t := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hne
      simp [Pi.single_eq_of_ne hne.symm]
    · simp
  have hproj (y : V.Interior ω core ⊕ V.Terminal) :
      (∑ x, t x * zeroExtend (project (Pi.single x 1)) y) = zeroExtend (project t) y := by
    have he := congrArg (fun a : V.Interior ω core → ℝ => H a y) hspan
    simp only [map_sum, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
      H, LinearMap.comp_apply] at he
    change (∑ x, t x * zeroExtend (project (Pi.single x 1)) y) = zeroExtend (project t) y at he
    exact he
  dsimp only
  rw [sign_linear_residual_eq V ω core O coins p axis (project t)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let r := referenceSign V ω core e.val * (p * V.displacement ω core O axis e)
  let a (x : V.Interior ω core) := zeroExtend (project (Pi.single x 1)) ((V.directed ω core O).tail e)
  let b (x : V.Interior ω core) := zeroExtend (project (Pi.single x 1)) ((V.directed ω core O).head e)
  let c := V.coinSign ω (fullPathLabel V ω core e.val) coins
  change (∑ x, t x * (r * (a x + b x) / 2 * c)) =
      r * (zeroExtend (project t) ((V.directed ω core O).tail e) +
        zeroExtend (project t) ((V.directed ω core O).head e)) / 2 * c
  calc
    _ = r / 2 * c * ((∑ x, t x * a x) + ∑ x, t x * b x) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      change r / 2 * c * ((∑ x, t x * zeroExtend (project (Pi.single x 1)) _) +
        ∑ x, t x * zeroExtend (project (Pi.single x 1)) _) = _
      rw [hproj, hproj]
      ring

/-- Exact conditional dual energy of the first affine residual term. Each
grouped charge uses the full physical path of the reference arrow. -/
theorem signed_residual_exact_dual_energy
    (project : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (p : ℝ) (axis : Fin d) :
    let G := V.directed ω core O
    let hg := V.reachesGround ω core O
    (∫ c, dualEnergy G hg (fun x => ∑ e, oneArrowCharge V ω core O project p axis e x *
      V.coinSign ω (fullPathLabel V ω core e.val) c) ∂V.pathCoinLaw ω) =
    ∑ k, dualEnergy G hg (fun x => ∑ e, if fullPathLabel V ω core e.val = k then
      oneArrowCharge V ω core O project p axis e x else 0) :=
  integral_dualEnergy_path_charges (V.directed ω core O) V ω
    (V.reachesGround ω core O) (fun e : V.Arrow ω core O => fullPathLabel V ω core e.val)
    (oneArrowCharge V ω core O project p axis)

end

end CutVolume

end LorentzMirror.Affine
