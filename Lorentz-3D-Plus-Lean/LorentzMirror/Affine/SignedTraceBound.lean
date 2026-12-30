import LorentzMirror.Affine.ResidualDual
import LorentzMirror.Affine.ProjectedResidual

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

/-- A cell-endpoint test represents one signed reference charge. -/
theorem pair_oneArrowCharge
    (project : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (p : ℝ) (axis : Fin d) (e : V.Arrow ω core O) (t : V.Interior ω core → ℝ) :
    let G := V.directed ω core O
    (∑ x, t x * oneArrowCharge V ω core O project p axis e x) =
      referenceSign V ω core e.val * (p * V.displacement ω core O axis e) *
        (zeroExtend (project t) (G.tail e) + zeroExtend (project t) (G.head e)) / 2 := by
  let H := (extendLinear (I := V.Interior ω core) (T := V.Terminal)).comp project
  have h (v : V.Interior ω core ⊕ V.Terminal) :
      (∑ x, t x * zeroExtend (project (Pi.single x 1)) v) = zeroExtend (project t) v := by
    have hspan : (∑ x, t x • Pi.single x (1 : ℝ)) = t := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp
    have he := congrArg (fun u : V.Interior ω core → ℝ => H u v) hspan
    simp only [map_sum, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
      H, LinearMap.comp_apply] at he
    exact he
  dsimp only [oneArrowCharge]
  have he := congrArg
    (fun z => referenceSign V ω core e.val * (p * V.displacement ω core O axis e) * z / 2)
    (congrArg₂ (· + ·) (h ((V.directed ω core O).tail e)) (h ((V.directed ω core O).head e)))
  rw [← Finset.sum_add_distrib] at he
  rw [← he, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The conditional signed trace pays only the squared reference
increments. The linearly evaluated means are fixed by the unsigned
graph, so the covariance bound applies to fixed unit-edge tests. -/
theorem signed_residual_dual_le_of_sign_covariance {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (sign : Ω → V.Arrow ω core O → ℝ)
    (project : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (p : ℝ) (axis : Fin d) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (mean_bound : ∀ t x, (project t x)^2 ≤ B * (V.directed ω core O).energy t)
    (covariance : ∀ w : V.Arrow ω core O → ℝ,
      (∫ c, (∑ e, w e * sign c e)^2 ∂μ) ≤
        C * ∑ e, (w e)^2) :
    let G := V.directed ω core O
    let hg := V.reachesGround ω core O
    (∫ c, dualEnergy G hg (fun x => ∑ e, oneArrowCharge V ω core O project p axis e x *
      sign c e) ∂μ) ≤
      C * B * ∑ e : V.Arrow ω core O, (p * V.displacement ω core O axis e)^2 := by
  let G := V.directed ω core O
  let hg := V.reachesGround ω core O
  let q := oneArrowCharge V ω core O project p axis
  let r (c : Ω) (x : V.Interior ω core) :=
    ∑ e, q e x * sign c e
  have hcov (t : V.Interior ω core → ℝ) :
      (∫ c, (∑ x, t x * r c x)^2 ∂μ) ≤ C * ∑ e, 1 * (∑ x, t x * q e x)^2 := by
    have hr (c : Ω) : (∑ x, t x * r c x) =
        ∑ e, (∑ x, t x * q e x) * sign c e := by
      simp only [r,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
      exact Finset.sum_comm
    simpa only [hr, one_mul] using covariance (fun e => ∑ x, t x * q e x)
  have htrace := integral_dualEnergy_le_of_test_variance G μ hg r q
    (fun _ => 1) C hcov
  have hq (e : V.Arrow ω core O) :
      dualEnergy G hg (q e) ≤ B * (p * V.displacement ω core O axis e)^2 := by
    apply dualEnergy_le_of_pair_sq G hg _ _ (by positivity)
    intro t
    have ht (v : V.Interior ω core ⊕ V.Terminal) :
        (zeroExtend (project t) v)^2 ≤ B * G.energy t := by
      cases v with
      | inl x => exact mean_bound t x
      | inr x => simpa using mul_nonneg hB (G.energy_nonneg t)
    change (∑ x, t x * oneArrowCharge V ω core O project p axis e x)^2 ≤ _
    rw [pair_oneArrowCharge]
    let a := p * V.displacement ω core O axis e
    let x := zeroExtend (project t) (G.tail e)
    let y := zeroExtend (project t) (G.head e)
    have hxy : ((x+y)/2)^2 ≤ B * G.energy t := by
      nlinarith only [ht (G.tail e),ht (G.head e),sq_nonneg (x-y)]
    have hsign : (referenceSign V ω core e.val)^2 = 1 := by
      unfold referenceSign
      split <;> norm_num
    change (referenceSign V ω core e.val * a * (x + y) / 2)^2 ≤ B * a^2 * G.energy t
    calc
      _ = a^2 * ((x+y)/2)^2 := by rw [mul_div_assoc,mul_pow,mul_pow,hsign,one_mul]
      _ ≤ a^2 * (B * G.energy t) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
      _ = _ := by ring
  change (∫ c, dualEnergy G hg (r c) ∂μ) ≤ _
  refine htrace.trans ?_
  simp only [one_mul]
  calc
    _ ≤ C * ∑ e : V.Arrow ω core O, B * (p * V.displacement ω core O axis e)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hq e) hC
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc]

/-- The conditional signed trace pays only the squared reference
increments. The linearly evaluated means are fixed by the unsigned
graph, so the covariance bound applies to fixed unit-edge tests. -/
theorem signed_residual_dual_le_of_covariance
    (project : (V.Interior ω core → ℝ) →ₗ[ℝ] (V.Interior ω core → ℝ))
    (p : ℝ) (axis : Fin d) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (mean_bound : ∀ t x, (project t x)^2 ≤ B * (V.directed ω core O).energy t)
    (covariance : ∀ w : V.Arrow ω core O → ℝ,
      (∫ c, (∑ e, w e * V.coinSign ω (fullPathLabel V ω core e.val) c)^2 ∂V.pathCoinLaw ω) ≤
        C * ∑ e, (w e)^2) :
    let G := V.directed ω core O
    let hg := V.reachesGround ω core O
    (∫ c, dualEnergy G hg (fun x => ∑ e, oneArrowCharge V ω core O project p axis e x *
      V.coinSign ω (fullPathLabel V ω core e.val) c) ∂V.pathCoinLaw ω) ≤
      C * B * ∑ e : V.Arrow ω core O, (p * V.displacement ω core O axis e)^2 :=
  signed_residual_dual_le_of_sign_covariance V ω core O (V.pathCoinLaw ω)
    (fun c e => V.coinSign ω (fullPathLabel V ω core e.val) c)
    project p axis C B hC hB mean_bound covariance

end LorentzMirror.Affine.CutVolume
