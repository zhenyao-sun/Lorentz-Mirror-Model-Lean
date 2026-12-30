import LorentzMirror.Affine.UnsignedCoinAverage
import LorentzMirror.Affine.ProjectedResidual
import LorentzMirror.Moments.Covariance

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

/-- A linear potential projection defines a row for the two incidences
of each unsigned edge. The terminal evaluation is zero. -/
noncomputable def incidenceCharge (P : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (e : E) (x : I) : ℝ :=
  zeroExtend (P (Pi.single x 1)) (G.tail e) + zeroExtend (P (Pi.single x 1)) (G.head e)

theorem pair_incidenceCharge (P : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (e : E) (t : I → ℝ) :
    (∑ x, t x * incidenceCharge G P e x) =
      zeroExtend (P t) (G.tail e) + zeroExtend (P t) (G.head e) := by
  let F := (extendLinear (I := I) (T := T)).comp P
  have hspan : (∑ x, t x • Pi.single x (1 : ℝ)) = t := by
    ext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp
  have he (v : I ⊕ T) :
      (∑ x, t x * zeroExtend (P (Pi.single x 1)) v) = zeroExtend (P t) v := by
    have h := congrArg (fun u : I → ℝ => F u v) hspan
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h
  simp only [incidenceCharge,mul_add,Finset.sum_add_distrib,he]

noncomputable def loadedCharge (q : E → I → ℝ) (a : E → ℝ) (x : I) : ℝ :=
  ∑ e, a e * q e x

theorem pair_loadedCharge (q : E → I → ℝ) (t : I → ℝ) (a : E → ℝ) :
    (∑ x, t x * loadedCharge q a x) = ∑ e, a e * (∑ x, t x * q e x) := by
  simp only [loadedCharge,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  exact Finset.sum_congr rfl fun x _ => by ring

theorem unsigned_gradient_loadedCharge (hg : G.ReachesGround)
    (q : E → I → ℝ) (a : E → ℝ) (j : E) :
    G.gradient (zeroExtend (groundedInverse G hg (loadedCharge q a))) j =
      ∑ e, a e * G.gradient (zeroExtend (groundedInverse G hg (q e))) j := by
  simp only [gradient_inverse_eq_pair G hg,pair_loadedCharge]

/-- Within-cell deviations pay only the squared edge coefficients.
Both incidences are counted, including at a loop. -/
theorem deviation_incidence_dual (hg : G.ReachesGround) (P : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hdegree : ∀ x, G.outDegree x + G.inDegree x ≤ D)
    (hdev : ∀ t, ∑ x, (P t x)^2 ≤ A * G.energy t) (a : E → ℝ) :
    dualEnergy G hg (loadedCharge (incidenceCharge G P) a) ≤
      (2 * D * A) * ∑ e, (a e)^2 := by
  apply dualEnergy_le_of_pair_sq G hg _ _ (by positivity)
  intro t
  let f (x : I) := (P t x)^2
  let u (e : E) := zeroExtend (P t) (G.tail e)
  let v (e : E) := zeroExtend (P t) (G.head e)
  have ht : (∑ e, (u e)^2) = ∑ x, f x * G.outDegree x := by
    change _ = ∑ x, f x * G.outFlux (fun _ => 1) x
    rw [G.sum_mul_outFlux]
    apply Finset.sum_congr rfl
    intro e _
    cases h : G.tail e <;> simp [u,f,h]
  have hh : (∑ e, (v e)^2) = ∑ x, f x * G.inDegree x := by
    change _ = ∑ x, f x * G.inFlux (fun _ => 1) x
    rw [G.sum_mul_inFlux]
    apply Finset.sum_congr rfl
    intro e _
    cases h : G.head e <;> simp [v,f,h]
  have hm : (∑ e, (u e + v e)^2) ≤ 2 * D * (A * G.energy t) := by
    calc
      _ ≤ ∑ e, 2 * ((u e)^2 + (v e)^2) :=
        Finset.sum_le_sum (fun e _ => by nlinarith only [sq_nonneg (u e - v e)])
      _ = 2 * (∑ x, f x * (G.outDegree x + G.inDegree x)) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,ht,hh]
        simp only [mul_add,Finset.sum_add_distrib]
      _ ≤ 2 * (∑ x, f x * D) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hdegree x) (sq_nonneg _))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdev t) hD)
          (by norm_num)).trans_eq (by ring)
  rw [pair_loadedCharge]
  simp only [pair_incidenceCharge]
  let h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun e => u e + v e)
  change (∑ e, a e * (u e + v e))^2 ≤ _
  exact h.trans ((mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring))

/-- Fixed grounded representers implement Gram absorption after the
reported orientations have been averaged. The supplied split bound
uses exact dual energy, rather than a test chosen after reading signs. -/
theorem covariance_absorb_fixed_representers {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hg : G.ReachesGround) (sign : Ω → E → ℝ) (hsign : ∀ o e, (sign o e)^2 = 1)
    (q : E → I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsmall : ∀ e, 2 * dualEnergy G hg (q e) ≤ 1/2)
    (hstep : ∀ w : E → ℝ,
      (∫ o, (∑ e, w e * sign o e)^2 ∂μ) ≤
        C * (∑ e, (w e)^2) + 2 * (∫ o, dualEnergy G hg
          (loadedCharge q (fun e => w e * sign o e)) ∂μ)) :
    ∀ w : E → ℝ, (∫ o, (∑ e, w e * sign o e)^2 ∂μ) ≤ 2 * C * ∑ e, (w e)^2 := by
  let Q (w : E → ℝ) := ∫ o, (∑ e, w e * sign o e)^2 ∂μ
  let U (j e : E) := √2 * G.gradient (zeroExtend (groundedInverse G hg (q e))) j
  have hint (f : Ω → ℝ) : Integrable f μ := (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hsmall' (e : E) : ∑ j, (U j e)^2 ≤ 1/2 := by
    simp only [U,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),← Finset.mul_sum]
    simpa only [dualEnergy, energy, energyPair, ← sq] using hsmall e
  have hbase (w : E → ℝ) : Q w ≤ (Fintype.card E : ℝ) * sqMass w := by
    have hh (o : Ω) : (∑ e, w e * sign o e)^2 ≤ (Fintype.card E : ℝ) * sqMass w := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (sign o)
      rw [show (∑ e, (sign o e)^2) = (Fintype.card E : ℝ) by simp [hsign],mul_comm] at h
      exact h
    exact (integral_mono (hint _) (hint _) hh).trans_eq (by simp [measureReal_def])
  have htransfer (w : E → ℝ) :
      2 * (∫ o, dualEnergy G hg (loadedCharge q (fun e => w e * sign o e)) ∂μ) =
        ∑ j, Q (fun e => w e * U j e) := by
    rw [← integral_const_mul]
    have hpoint (o : Ω) : 2 * dualEnergy G hg (loadedCharge q (fun e => w e * sign o e)) =
        ∑ j, (∑ e, (w e * U j e) * sign o e)^2 := by
      simp only [dualEnergy, energy, energyPair, ← sq]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [unsigned_gradient_loadedCharge G hg,show (∑ e, (w e * U j e) * sign o e) =
        √2 * ∑ e, (w e * sign o e) * G.gradient (zeroExtend (groundedInverse G hg (q e))) j by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun e _ => by dsimp [U]; ring),
        mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hpoint,integral_finsetSum _ (fun j _ => hint _)]
    rfl
  have hstep' (w : E → ℝ) : Q w ≤ C * sqMass w + ∑ j, Q (fun e => w e * U j e) := by
    simpa only [htransfer, Q, sqMass] using hstep w
  exact absorb_signed_covariance Q U hC (Nat.cast_nonneg _) hsmall' hbase hstep'

private theorem dualEnergy_add_bound (hg : G.ReachesGround) (r s : I → ℝ) :
    dualEnergy G hg (r + s) ≤ 2 * dualEnergy G hg r + 2 * dualEnergy G hg s := by
  have he (j : E) : G.gradient (zeroExtend (groundedInverse G hg (r+s))) j =
      G.gradient (zeroExtend (groundedInverse G hg r)) j +
      G.gradient (zeroExtend (groundedInverse G hg s)) j := by
    simp only [gradient_inverse_eq_pair G hg,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  simp only [dualEnergy,energy,energyPair,← sq,he,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (G.gradient (zeroExtend (groundedInverse G hg r)) j -
    G.gradient (zeroExtend (groundedInverse G hg s)) j)]

/-- Combine the within-cell deviation cost with Gram absorption of the
projected mean. This produces the covariance multiplier of (12) from
the signed split inequality at fixed unsigned data and the explicit
grounded cell bounds. -/
theorem unsigned_covariance_of_projected_split {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hg : G.ReachesGround) (sign : Ω → E → ℝ) (hsign : ∀ o e, (sign o e)^2 = 1)
    (P : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (A D B : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hsmall : 8 * B ≤ 1/2)
    (hdegree : ∀ x, G.outDegree x + G.inDegree x ≤ D)
    (hdev : ∀ t, ∑ x, (t x - P t x)^2 ≤ A * G.energy t)
    (hmean : ∀ t x, (P t x)^2 ≤ B * G.energy t)
    (hfirst : ∀ w : E → ℝ,
      (∫ o, (∑ e, w e * sign o e)^2 ∂μ) ≤
        (∑ e, (w e)^2) + ∫ o, dualEnergy G hg
          (loadedCharge (incidenceCharge G LinearMap.id) (fun e => w e * sign o e)) ∂μ) :
    ∀ w : E → ℝ, (∫ o, (∑ e, w e * sign o e)^2 ∂μ) ≤
      2 * (1 + 4 * D * A) * ∑ e, (w e)^2 := by
  let q := incidenceCharge G P
  let dev := incidenceCharge G (LinearMap.id - P)
  have hint (f : Ω → ℝ) : Integrable f μ := (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hsmall' (e : E) : 2 * dualEnergy G hg (q e) ≤ 1/2 := by
    have hq : dualEnergy G hg (q e) ≤ 4 * B := by
      apply dualEnergy_le_of_pair_sq G hg _ _ (by positivity)
      intro t
      have hh (v : I ⊕ T) : (zeroExtend (P t) v)^2 ≤ B * G.energy t := by
        cases v with
        | inl x => exact hmean t x
        | inr _ => simpa only [zeroExtend_inr, zero_pow (by decide : 2 ≠ 0)] using
            mul_nonneg hB (G.energy_nonneg t)
      rw [pair_incidenceCharge]
      nlinarith only [hh (G.tail e),hh (G.head e),
        sq_nonneg (zeroExtend (P t) (G.tail e) - zeroExtend (P t) (G.head e))]
    linarith only [hsmall,hq]
  have hadd (a : E → ℝ) : loadedCharge (incidenceCharge G LinearMap.id) a =
      loadedCharge dev a + loadedCharge q a := by
    funext x
    simp only [loadedCharge,Pi.add_apply,← Finset.sum_add_distrib,← mul_add]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp only [q,dev,incidenceCharge,LinearMap.id_apply,LinearMap.sub_apply]
    cases h₁ : G.tail e <;> cases h₂ : G.head e <;>
      simp only [h₁,h₂,zeroExtend,Pi.sub_apply] <;> ring
  apply covariance_absorb_fixed_representers G μ hg sign hsign q (by positivity) hsmall'
  intro w
  let a (o : Ω) (e : E) := w e * sign o e
  have hpoint (o : Ω) : dualEnergy G hg (loadedCharge (incidenceCharge G LinearMap.id) (a o)) ≤
      4 * D * A * (∑ e, (w e)^2) + 2 * dualEnergy G hg (loadedCharge q (a o)) := by
    rw [hadd]
    have h := dualEnergy_add_bound G hg (loadedCharge dev (a o)) (loadedCharge q (a o))
    have hd := deviation_incidence_dual G hg (LinearMap.id - P) A D hA hD hdegree hdev (a o)
    simp only [a,mul_pow,hsign,mul_one] at hd
    linarith only [h,hd]
  have h := (hfirst w).trans (add_le_add_right (integral_mono (hint _) (hint _) hpoint) _)
  rw [integral_add (hint _) (hint _),integral_const,integral_const_mul] at h
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  linarith only [h]

end LorentzMirror.Affine
