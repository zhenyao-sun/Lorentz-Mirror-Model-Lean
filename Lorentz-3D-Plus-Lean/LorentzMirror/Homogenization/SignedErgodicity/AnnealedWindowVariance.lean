import LorentzMirror.Homogenization.SignedErgodicity.CollisionTranslation
import LorentzMirror.Homogenization.SignedErgodicity.TruncationTranslation
import LorentzMirror.Homogenization.SignedErgodicity.TruncatedWindowVariance

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention
open Moments.CutVolume

variable {B b : ℕ} [NeZero B] [NeZero b]

private theorem siteBlock_card {d : ℕ} (x : Site d) (w : ℕ) :
    (cellSites x w).card = w^d := by
  rw [cellSites,Finset.card_image_of_injective]
  · simp
  · intro u v h
    funext i
    apply Fin.ext
    exact_mod_cast add_left_cancel (congrFun h i)

set_option maxHeartbeats 1200000 in
/-- The original-law variance of a block average after centring over
the fair sign tape vanishes for uniformly bounded physical local
windows. The proof first fixes a witness horizon, takes the spatial
limit and then removes the witness horizon. -/
theorem tendsto_annealed_centeredSignVariance {n : ℕ} (p slope : ℝ) (axis : Fin (n+3))
    (hb : 3 ≤ b) (L K M : ℕ) (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hmiss : ∀ a : State (n+3), unsignedZeroLaw b (n+3) p
      (rootedZeroCutMiss (B := B) (b := b) L M K slope a) = 0)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (win : Finset (State (n+3))) (margin : ℕ)
    (hwin : ∀ a ∈ win, a.1 ∈ cellSites (fun _ => -(B : ℤ)*(margin : ℤ)) (B*(2*margin+1)))
    (f : ∀ q, RootedZeroCutSample b (n+3) → (shiftSignWindow B win q → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ q z v, |f q z v| ≤ C) :
    let d := n+3
    let μ := unsignedZeroLaw b d p
    let ν := commonSignLaw d
    let g (q : Site d) (z : RootedZeroCutSample b d) (bits : State d → Bool) :=
      f q z ((shiftSignWindow B win q).restrict (zeroPathForward rank bits (fun y => (z.2 y).2)))
    let v (q : Site d) (z : RootedZeroCutSample b d) (bits : State d → Bool) :=
      g q z bits - ∫ tape, g q z tape ∂ν
    let I (k : ℕ) := cellSites (0 : Site d) (b^k)
    Tendsto (fun k : ℕ => (∫ z, ∫ bits, (∑ q ∈ I k, v q z bits)^2 ∂ν ∂μ) /
      ((I k).card : ℝ)^2) atTop (𝓝 0) := by
  intro d μ ν g v I
  let U (k : ℕ) (z : RootedZeroCutSample b d) := ∫ bits, (∑ q ∈ I k, v q z bits)^2 ∂ν
  let N (k : ℕ) : ℝ := (I k).card
  let Q (k : ℕ) := (∫ z, U k z ∂μ)/(N k)^2
  change Tendsto Q atTop (𝓝 0)
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  have hN (k : ℕ) : N k = ((b : ℝ)^k)^d := by
    dsimp [N,I]
    rw [siteBlock_card]
    push_cast
    rfl
  have hN₀ (k : ℕ) : 0 < N k := by
    rw [hN]
    exact pow_pos (pow_pos (by exact_mod_cast NeZero.pos b) _) _
  have hQ₀ (k : ℕ) : 0 ≤ Q k :=
    div_nonneg (integral_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg _)
  let E (R : ℕ) := localSignWitnessSet (B := B) (b := b) L K M slope win R
  let err (R : ℕ) := μ.real (E R)ᶜ
  have herr : Tendsto err atTop (𝓝 0) := by
    have hh := tendsto_localSignWitnessSet_compl (B := B) (b := b) (d := d)
      (by omega) p L K M slope win hmiss
    exact (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hh
  let charge (R : ℕ) : ℝ := ((win.card : ℝ)*((R : ℝ)+1))^2
  let circuit (R : ℕ) : ℝ := (win.card : ℝ)^2*R*2
  let S (R k : ℕ) := cellSites (fun _ : Fin d => -(B : ℤ)*((R+1+margin : ℕ) : ℤ))
    (B*(b^k+2*(R+1+margin))) ×ˢ (Finset.univ : Finset (Port d))
  let count (R k : ℕ) (z : RootedZeroCutSample b d) : ℝ :=
    zeroCoreCollisionCount (fun y => (z.2 y).2) (zeroSampleCore (B := B) L M K slope z) (S R k)
  let T (R k : ℕ) : ℝ := (∫ z, count R k z ∂μ)/(N k)^2
  have hT (R : ℕ) : Tendsto (T R) atTop (𝓝 0) := by
    have ht := tendsto_zeroCoreCollision_enlargement (B := B) (b := b) p slope axis hb
      L K M (R+1+margin) hK hs hP hη transverse hne
    have hscale (k : ℕ) : (((B : ℝ)*(b : ℝ)^k)^d)^2 = ((B : ℝ)^d)^2*(N k)^2 := by
      rw [hN,mul_pow,mul_pow]
    have hh := tendsto_const_nhds.mul ht (f := fun _ : ℕ => ((B : ℝ)^d)^2)
    rw [mul_zero] at hh
    apply hh.congr
    intro k
    change ((B : ℝ)^d)^2*((∫ z, count R k z ∂μ)/(((B : ℝ)*(b : ℝ)^k)^d)^2) = _
    rw [hscale]
    dsimp only [T]
    have hc : 0 < (B : ℝ)^d := pow_pos (by exact_mod_cast (NeZero.pos B)) _
    field_simp [hc.ne',(hN₀ k).ne']
  have hInv : Tendsto (fun k => (N k)⁻¹) atTop (𝓝 0) := by
    have hbase : (1 : ℝ) < (b : ℝ)^d :=
      one_lt_pow₀ (by exact_mod_cast (show 1 < b by omega)) (by dsimp [d]; omega)
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity : 0 ≤ (b : ℝ)^d))
      (inv_lt_one_of_one_lt₀ hbase)).congr
    intro k
    rw [hN,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]
  have hQ (R k : ℕ) : Q k ≤
      8*C^2*(circuit R/N k + charge R*T R k + err R) := by
    let bad (z : RootedZeroCutSample b d) : ℝ :=
      ((I k).filter (fun q => ¬ HasTruncatedSignWitness (fun y => (z.2 y).2)
        (zeroSampleCore (B := B) L M K slope z) R (shiftSignWindow B win q))).card
    have hbad : Integrable bad μ := integrable_failedSignWindows (B := B) (b := b)
      (d := d) (by omega) p L K M slope win R (I k)
    have hc : Integrable (count R k) μ := by
      have hm : Measurable (count R k) := (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
        (measurable_zeroCoreCollisionCount (B := B) L K M slope (S R k))
      apply (integrable_const ((S R k ×ˢ S R k).card : ℝ)).mono' hm.aestronglyMeasurable
      filter_upwards [] with z
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hpoint (z : RootedZeroCutSample b d) :
        U k z ≤ 8*C^2*(N k*circuit R + charge R*count R k z) + 8*C^2*N k*bad z :=
      integral_shiftWindows_centered_sum_sq_le _ _ (NeZero.pos B)
        (by simpa using Nat.le_mul_of_pos_left (R+1) (NeZero.pos B))
        win hwin (I k) (fun _ h => h) rank hrank (fun q t => f q z t) C hC (fun q t => hf q z t)
    have hcap : Integrable (fun z => 8*C^2*(N k*circuit R + charge R*count R k z) +
        8*C^2*N k*bad z) μ :=
      ((integrable_const _).add (hc.const_mul _)).const_mul _ |>.add (hbad.const_mul _)
    have hh := integral_mono_of_nonneg (Eventually.of_forall fun z => integral_nonneg
      (fun _ => sq_nonneg _)) hcap (Eventually.of_forall hpoint)
    change (∫ z, U k z ∂μ) ≤ _ at hh
    let H (z : RootedZeroCutSample b d) := N k*circuit R+charge R*count R k z
    have hHi : Integrable H μ := (integrable_const _).add (hc.const_mul _)
    have hsplit : (∫ z, 8*C^2*H z+8*C^2*N k*bad z ∂μ) =
        8*C^2*(N k*circuit R+charge R*(∫ z, count R k z ∂μ)) +
          8*C^2*N k*(∫ z, bad z ∂μ) := by
      rw [integral_add (hHi.const_mul (8*C^2)) (hbad.const_mul (8*C^2*N k)),
        integral_const_mul,integral_const_mul]
      unfold H
      rw [integral_add (integrable_const (N k*circuit R)) (hc.const_mul (charge R)),
        integral_const,probReal_univ,one_smul,integral_const_mul]
    change _ ≤ ∫ z, 8*C^2*H z+8*C^2*N k*bad z ∂μ at hh
    rw [hsplit] at hh
    have hbadEq : ∫ z, bad z ∂μ = N k*err R :=
      integral_failedSignWindows (B := B) (b := b) (d := d) (by omega) p L K M slope win R (I k)
    rw [hbadEq] at hh
    apply (div_le_iff₀ (pow_pos (hN₀ k) 2)).mpr
    dsimp only [T]
    field_simp [(hN₀ k).ne'] at hh ⊢
    nlinarith only [hh]
  have herr' := tendsto_const_nhds.mul herr (f := fun _ : ℕ => 8*C^2)
  rw [mul_zero] at herr'
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp herr') (ε/2) (by positivity)
  have hbnd : 8*C^2*err R < ε/2 := by
    have hh := hR R le_rfl
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hu := (tendsto_const_nhds.mul hInv (f := fun _ : ℕ => circuit R)).add
    (tendsto_const_nhds.mul (hT R) (f := fun _ : ℕ => charge R))
  have hv := tendsto_const_nhds.mul hu (f := fun _ : ℕ => 8*C^2)
  simp only [mul_zero,add_zero] at hv
  obtain ⟨r,hr⟩ := (Metric.tendsto_atTop.mp hv) (ε/2) (by positivity)
  refine ⟨r,fun k hk => ?_⟩
  have hε' := hr k hk
  rw [Real.dist_eq,sub_zero] at hε' ⊢
  rw [abs_of_nonneg (hQ₀ k)]
  have hh := (le_abs_self _).trans_lt hε'
  simp only [div_eq_mul_inv] at hQ
  nlinarith only [hh,hQ R k,hbnd]

end LorentzMirror.Homogenization
