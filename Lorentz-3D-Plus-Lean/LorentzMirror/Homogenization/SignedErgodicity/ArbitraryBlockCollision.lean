import LorentzMirror.Homogenization.SignedErgodicity.CollisionTranslation
import Mathlib.Data.Nat.Log

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention
open Moments.CutVolume

variable {B b : ℕ} [NeZero B] [NeZero b]

/-- Arbitrary integer widths, including a fixed observation margin,
have the same vanishing collision probability. Enclosing the box
between two successive hierarchy sizes changes its normalization by
a bounded factor depending on (b,d) only. -/
theorem tendsto_zeroCoreCollision_arbitraryBlock {n : ℕ} (p slope : ℝ) (a : Fin (n+3))
    (hb : 3 ≤ b) (L K M J : ℕ) (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i) :
    Tendsto (fun R : ℕ =>
      (∫ z : RootedZeroCutSample b (n+3), (zeroCoreCollisionCount (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z)
        (cellSites (fun _ => -(B : ℤ)*(J : ℤ)) (B*(R+2*J)) ×ˢ
          (Finset.univ : Finset (Port (n+3)))) : ℝ) ∂unsignedZeroLaw b (n+3) p) /
      (((B : ℝ)*(R : ℝ))^(n+3))^2) atTop (𝓝 0) := by
  let d := n+3
  let μ := unsignedZeroLaw b d p
  let S (R : ℕ) := cellSites (fun _ : Fin d => -(B : ℤ)*(J : ℤ)) (B*(R+2*J)) ×ˢ
    (Finset.univ : Finset (Port d))
  let F (R : ℕ) (z : RootedZeroCutSample b d) : ℝ :=
    zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z) (S R)
  let vol (R : ℕ) := ((B : ℝ)*(R : ℝ))^d
  let mass (R : ℕ) := ∫ z, F R z ∂μ
  let Q (R : ℕ) := mass R/(vol R)^2
  change Tendsto Q atTop (𝓝 0)
  have hmass (R) : 0 ≤ mass R := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have hmono : Monotone mass := by
    intro R R' h
    have hS : S R ⊆ S R' := by
      intro s hs'
      have hi := (Finset.mem_product.mp hs').1
      refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
      apply mem_cellSites_iff_coordinates.mpr
      intro i
      have hp := mem_cellSites_iff_coordinates.mp hi i
      have hh : (↑(B*(R+2*J)) : ℤ) ≤ ↑(B*(R'+2*J)) := by
        exact_mod_cast Nat.mul_le_mul_left B (Nat.add_le_add_right h _)
      exact ⟨hp.1,hp.2.trans_le (by omega)⟩
    have hh : Measurable (F R') := (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      (measurable_zeroCoreCollisionCount (B := B) L K M slope (S R'))
    have hi : Integrable (F R') μ := by
      apply (integrable_const ((S R' ×ˢ S R').card : ℝ)).mono' hh.aestronglyMeasurable
      filter_upwards [] with z
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
    exact integral_mono_of_nonneg (Eventually.of_forall (fun _ => Nat.cast_nonneg _)) hi
      (Eventually.of_forall fun z => Nat.cast_le.mpr (zeroCoreCollisionCount_mono _ _ hS))
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  let next (R : ℕ) := Nat.log b R + 1
  have hnext : Tendsto next atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (b^k)] with R hR
    exact (Nat.le_log_of_pow_le (by omega : 1 < b) hR).trans (Nat.le_succ _)
  have ht := tendsto_zeroCoreCollision_enlargement (B := B) (b := b) p slope a hb
    L K M J hK hs hP hη transverse hne
  have ht' : Tendsto (fun R => Q (b^next R)) atTop (𝓝 0) := by
    simpa only [Q,mass,F,S,vol,Nat.cast_pow,Function.comp_def] using ht.comp hnext
  have hlim := tendsto_const_nhds.mul ht' (f := fun _ : ℕ => ((b : ℝ)^d)^2)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun R => div_nonneg (hmass R) (sq_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr₀ : 0 < R := by omega
  have hr : R ≤ b^next R := (Nat.lt_pow_succ_log_self (by omega : 1 < b) R).le
  have hpow : b^next R ≤ b*R := by
    dsimp [next]
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left b (Nat.pow_log_le_self b hr₀.ne')
  have hv : 0 < vol R := pow_pos (mul_pos hB (by exact_mod_cast hr₀)) _
  have hv' : 0 < vol (b^next R) := pow_pos (mul_pos hB (by positivity)) _
  have hvle : vol (b^next R) ≤ (b : ℝ)^d*vol R := by
    dsimp only [vol]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpow) hB.le
  refine (div_le_div_of_nonneg_right (hmono hr) (sq_nonneg _)).trans ?_
  dsimp only [Q]
  apply (div_le_iff₀ (pow_pos hv 2)).mpr
  have he : ((b : ℝ)^d)^2*(mass (b^next R)/(vol (b^next R))^2)*(vol R)^2 =
      mass (b^next R)*((b : ℝ)^d*vol R)^2/(vol (b^next R))^2 := by
    field_simp [hv'.ne'] <;> ring
  rw [he]
  apply (le_div_iff₀ (pow_pos hv' 2)).mpr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le hvle 2) (hmass _)

end LorentzMirror.Homogenization
