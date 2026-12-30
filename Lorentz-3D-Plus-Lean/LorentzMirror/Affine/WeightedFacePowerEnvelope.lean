import LorentzMirror.Affine.PhysicalFaceFailureScale
import LorentzMirror.Affine.StrongFaceMomentScale
import LorentzMirror.Affine.FullBoxCouplingPowers

open Filter Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

private theorem weighted_face_envelope (T U V A Z p δ J I₄ : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hA : 0 ≤ A) (hZ : 1 ≤ Z) (hp : 0 ≤ p)
    (hδ : δ ≤ (A*Z)*p^(1/20 : ℝ)) (hJ : J ≤ U*Z) (hI : I₄ ≤ V*Z) :
    √(√T*√J)*√(√δ*√(2*(J+I₄))) ≤
      (√(√T*√U)*√(√A*√(2*(U+V)))) * Z * p^(1/80 : ℝ) := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  let R := √(√Z)
  have hr : 1 ≤ R := by
    dsimp [R]
    have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hZ)
    simpa only [Real.sqrt_one] using h
  have hpow : R^4 = Z := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul]
    dsimp [R]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hz]
  have hmul : R*(R*R) ≤ Z := by
    rw [← hpow,show R*(R*R) = R^3 by ring]
    exact pow_le_pow_right₀ hr (by decide)
  have hJ' := Real.sqrt_le_sqrt hJ
  have hI' : 2*(J+I₄) ≤ (2*(U+V))*Z := by linarith [add_le_add hJ hI]
  have hpre := Affine.weighted_face_failure_power (T := T) (J := J) (Q := 2*(J+I₄))
    hp (mul_nonneg hA hz) hδ
  apply hpre.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp _)
  calc
    _ ≤ √(√T*√(U*Z)) * √(√(A*Z)*√((2*(U+V))*Z)) := by
      refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_left hJ' (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI') (Real.sqrt_nonneg _)
    _ = (√(√T*√U)*√(√A*√(2*(U+V))))*(R*(R*R)) := by
      rw [Real.sqrt_mul hU,Real.sqrt_mul hA,Real.sqrt_mul (by positivity : 0 ≤ 2*(U+V))]
      rw [← mul_assoc (√T) (√U) (√Z),
        show √A*√Z*(√(2*(U+V))*√Z) = (√A*√(2*(U+V)))*(√Z*√Z) by ring]
      rw [Real.sqrt_mul (by positivity : 0 ≤ √T*√U),
        Real.sqrt_mul (by positivity : 0 ≤ √A*√(2*(U+V))),
        Real.sqrt_mul (Real.sqrt_nonneg Z)]
      dsimp [R]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- The weighted error envelope in (40) has its (p^{1/80})
factor after the dimensional face fourth moment and replay mass
are substituted. -/
theorem physicalWeightedFacePower_eventually (n b : ℕ) (s c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hdepth : (1/20 : ℝ) < 2-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (T γ : ℝ)
    (hγ : γ < 1/80-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^3)) :
    let d := n+3
    let L := (2*(d : ℝ)+1)^3
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ κ : ℝ, Real.exp (-κ) ≤ p^(21/20 : ℝ) →
      ∀ (q : I) (axis : Fin d), (q : ℝ) = p →
      let B := box p
      let K := Affine.depth c p
      let A : ℝ := 4 + (2*3^d : ℕ)*2
      let D := 2*b*B
      let F := ((2*d : ℕ) : ℝ)*(7*((K+1 : ℕ) : ℝ)*(D : ℝ))^d
      let J := 8*(((2*(K : ℝ)+1)*p*(D*b : ℕ))^4 *
        (1+2*(F*A)*(b : ℝ)^4*((b : ℝ)^d*p^(d+2))^2) +
        ∑ a : Fin d, (idealFaceMean q axis a K)^4)
      let I₄ := 32*(4 : ℝ)^4*((K : ℝ)^4+1)*5^5
      let δ := physicalFaceFailureAtZero n b K B p s κ (p^(1/20 : ℝ))
      √(√T*√J)*√(√δ*√(2*(J+I₄))) ≤
        C*L^K*(logDensity p)^(d+24)*p^(1/80 : ℝ) ∧
      √(√T*√J)*√(√δ*√(2*(J+I₄))) ≤ C*p^γ := by
  intro d L
  obtain ⟨A,hA,hδ⟩ := physicalFaceFailureAtZero_eventually n b s c hc hc1 hdepth
  let TJ := 8 * (2*(18*(b : ℝ)^2)^4 + 16*(d : ℝ))
  let TI := 64*(4 : ℝ)^4*5^5
  have hTJ : 0 ≤ TJ := by dsimp [TJ]; positivity
  have hTI : 0 ≤ TI := by dsimp [TI]; positivity
  let C := √(√T*√TJ)*√(√A*√(2*(TJ+TI)))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hD : 0 ≤ (d : ℝ) := by positivity
  have hL : 1 ≤ L := by
    change 1 ≤ (2*(d : ℝ)+1)^3
    exact one_le_pow₀ (by linarith)
  filter_upwards [eventually_exploration_power (c := c) (C := L) (r := ((d+24 : ℕ) : ℝ))
      hc hL hγ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hδ,strongFaceFourth_log_eventually d b (by dsimp [d]; omega) c hc hc1,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)), logDensity_tendsto.eventually_ge_atTop 1]
    with p habs hp1 hδ hJ hp hH
  intro κ hκ q axis hq B K A' D F J I₄ δ
  have hp0 : 0 < p := hp
  let H := logDensity p
  let Z := L^K*H^(d+24)
  have hLK : 1 ≤ L^K := one_le_pow₀ hL
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hLK (one_le_pow₀ hH)
  have hZ' {m : ℕ} (hm : m ≤ d+24) : H^m ≤ Z :=
    (pow_le_pow_right₀ hH hm).trans (le_mul_of_one_le_left (by positivity) hLK)
  have hδ' : δ ≤ (A*Z)*p^(1/20 : ℝ) := by
    apply (hδ κ hκ).trans
    calc
      _ = A*(L^K*H^(d+4))*p^(1/20 : ℝ) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hH (by omega)) (by positivity)) hA) (by positivity)
  have hJ' : J ≤ TJ*Z := (hJ q axis hq).trans (mul_le_mul_of_nonneg_left (hZ' (by omega)) hTJ)
  have hI' : I₄ ≤ TI*Z := by
    have hK : (K : ℝ) ≤ H :=
      (Nat.floor_le (a := c*H) (mul_nonneg hc (by linarith))).trans (mul_le_of_le_one_left (by linarith) hc1)
    have h₄ : (K : ℝ)^4+1 ≤ 2*H^4 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hK 4
      linarith only [h,one_le_pow₀ hH (n := 4)]
    calc
      I₄ ≤ TI*H^4 := by dsimp [I₄,TI]; nlinarith only [h₄]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZ' (by omega)) hTI
  have hw := weighted_face_envelope T TJ TI A Z p δ J I₄ hTJ hTI hA hZ hp0.le hδ' hJ' hI'
  have h₁ : _ ≤ C*L^K*(logDensity p)^(d+24)*p^(1/80 : ℝ) :=
    hw.trans_eq (by dsimp [C,Z,H]; ring)
  have hlog : |Real.log p| = logDensity p := abs_of_nonpos (Real.log_nonpos hp0.le hp1.2.le)
  rw [hlog,Real.rpow_natCast] at habs
  refine ⟨h₁,h₁.trans ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left habs (show 0 ≤ C by dsimp [C]; positivity)

end LorentzMirror.Affine.Raw
