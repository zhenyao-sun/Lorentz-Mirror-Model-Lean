import LorentzMirror.Affine.OrderedPhysicalFaceBudget
import LorentzMirror.Affine.KineticPairPower

open Filter Set
open scoped Classical Topology

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale

set_option maxHeartbeats 1000000 in
/-- The exact original face-failure envelope has the (p^{1/20})
factor, with only explicit depth growth and a polynomial in log-density. -/
theorem physicalFaceFailureAtZero_eventually (n b : ℕ) (s c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hdepth : (1/20 : ℝ) < 2-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) :
    let d := n+3
    let L := (2*(d : ℝ)+1)^3
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ κ : ℝ,
      Real.exp (-κ) ≤ p^(21/20 : ℝ) →
      let K := Affine.depth c p
      physicalFaceFailureAtZero n b K (box p) p s κ (p^(1/20 : ℝ)) ≤
        A*L^K*(logDensity p)^(d+4)*p^(1/20 : ℝ) := by
  intro d L
  let D : ℝ := d
  let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt
    (((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))))+1)^2
  let cA := 8+128*D^2/s^2
  let cM := 2*G*(10*cA+20)
  let Q := 2*D^2*9^d
  let C := (16*Q+64*(2*d : ℕ)*cA*Q+32*cM*Q^2)*9^5
  let Aloc := (1+(2*D-1)^2)*2*9^d*(2*D+2)*3
  let Araw := 40+32*D
  have hD : 1 ≤ D := by dsimp [D,d]; exact_mod_cast (show 1 ≤ n+3 by omega)
  have hz₀ : 1 ≤ 2*D+1 := by linarith
  have hL : 1 ≤ L := one_le_pow₀ hz₀
  have hcA : 0 ≤ cA := by dsimp [cA]; positivity
  have hcM : 0 ≤ cM := by dsimp [cM,G]; positivity
  have hC : 0 ≤ C := by dsimp [C,Q]; positivity
  refine ⟨1+Araw+Aloc+C,by dsimp [Araw,Aloc,C,Q]; positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), logDensity_tendsto.eventually_ge_atTop 1,
    eventually_kineticPair_power d hc hc1 hcA hcM hdepth] with p hp hp1 hH hcross
  intro κ hκ K
  have hp0 : 0 < p := hp
  let B := box p
  let H := logDensity p
  have hH0 : 0 ≤ H := by linarith
  have hH4 : 1 ≤ H^4 := one_le_pow₀ hH
  have hLH : 1 ≤ L^K*H^(d+4) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hH)
  have hK : (K : ℝ) ≤ H := (Nat.floor_le (a := c*H) (mul_nonneg hc hH0)).trans
    (mul_le_of_le_one_left hH0 hc1)
  have hpB : 1 ≤ p*(B : ℝ) := (one_le_pow₀ hH (n := 4)).trans (box_mul_bounds hp0).1
  have hB₀ : 0 < B := by obtain ⟨j,hj⟩ := odd_box p; dsimp [B]; omega
  letI : NeZero B := ⟨hB₀.ne'⟩
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hB₀
  have hp' : p ≤ p^(1/20 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp0 hp1.2.le
      (by norm_num : (1/20 : ℝ) ≤ 1)
  have hdiag : ((B : ℝ)^(d-1))⁻¹ ≤ 1*(L^K*H^(d+4)*p^(1/20 : ℝ)) := by
    have ht : (B : ℝ) ≤ (B : ℝ)^(d-1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ d-1 by dsimp [d]; omega)
    calc
      _ ≤ (B : ℝ)⁻¹ := inv_anti₀ (by positivity) ht
      _ ≤ p := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by simpa [mul_comm] using hpB)
      _ ≤ _ := by rw [one_mul]; exact hp'.trans (le_mul_of_one_le_left (by positivity) hLH)
  have hexp : (2*D+1)^(2*K) ≤ L^K := by
    have h₁ : (2*D+1)^2 ≤ (2*D+1)^3 := pow_le_pow_right₀ hz₀ (by decide)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  have hraw : Araw*(2*D+1)^(2*K)*p ≤ Araw*(L^K*H^(d+4)*p^(1/20 : ℝ)) := by
    have he := mul_le_mul hexp hp' hp0.le (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [Araw]; positivity)
    exact he.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH))
      (by positivity))
  have hloc := fullBox_face_local_sameRoot_exponent (B := B) (by dsimp [d]; omega : 0 < d)
    p hp0 (B^(d-1)) K rfl (p^(1/20 : ℝ)) κ le_rfl (by convert hκ using 1 <;> norm_num)
  have hF : ((2*(K+3)+1)^d : ℕ) ≤ (9*H)^d := by
    have ht : ((2*(K+3)+1 : ℕ) : ℝ) ≤ 9*H := by push_cast; linarith
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  have hlen : p*(B : ℝ) ≤ 3*H^4 := by linarith only [(box_mul_bounds hp0).2, hH4,hp1.2]
  let a := 2*D-1
  let z := 2*D+1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hz : 1 ≤ z := hz₀
  have hpow : a^(2*K+2) ≤ a^2*(z^2)^K := by
    rw [pow_add,pow_mul]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ ha (by dsimp [a,z]; linarith) 2) _) (by positivity))
  have hforce : (1+a^(2*K+2))*(2*z^K) ≤ ((1+a^2)*2)*L^K := by
    have hone : 1 ≤ (z^2)^K := one_le_pow₀ (one_le_pow₀ hz)
    calc
      _ ≤ ((z^2)^K+a^2*(z^2)^K)*(2*z^K) :=
        mul_le_mul_of_nonneg_right (add_le_add hone hpow) (by positivity)
      _ = ((1+a^2)*2)*((z^2)^K*z^K) := by ring
      _ = _ := by rw [← mul_pow, ← pow_succ]
  have hlocalFin : (1+(2*D-1)^(2*K+2))*
      ((2*((2*d+1)^K : ℕ)/((B : ℝ)^(d-1))) *
        (((2*(K+3)+1)^d : ℕ)*((2*D*p^(1/20 : ℝ)+2*Real.exp (-κ)/p)*(p*(B : ℝ)^d)))) ≤
      Aloc*(L^K*H^(d+4)*p^(1/20 : ℝ)) := by
    push_cast at hloc
    push_cast
    refine hloc.trans ?_
    have hfirst := hforce
    change (1+(2*D-1)^(2*K+2))*(2*(2*D+1)^K) ≤ _ at hfirst
    have hmid : (2*((K : ℝ)+3)+1)^d ≤ (9*H)^d := by
      push_cast at hF
      exact hF
    calc
      _ ≤ (((1+a^2)*2)*L^K)*((9*H)^d*((2*D+2)*(3*H^4)))*p^(1/20 : ℝ) := by
        gcongr
      _ = _ := by dsimp [Aloc,a]; rw [mul_pow,pow_add]; ring
  have hcross' : _ ≤ C*(L^K*H^(d+4)*p^(1/20 : ℝ)) :=
    hcross.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hLH)
      hC)
  unfold physicalFaceFailureAtZero
  refine (add_le_add (add_le_add (add_le_add hdiag hraw) hlocalFin) hcross').trans_eq ?_
  ring

end LorentzMirror.Affine.Raw
