import LorentzMirror.Affine.LocalFaceJumpTail

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine

open Moments

/-- A branching-scale per-dart tail on the actual box measure controls
each physical face score on that same measure. The polynomial
inspection-window count is included in the tail before integration. -/
theorem markedFiniteLaw_local_bondScore_moment {d b C : ℕ}
    (sites : Finset (Site d)) (p : ℝ) (hp : 0 < p) (rate : I)
    (axis : Fin d) (K r : ℕ) (root : sites × Port d)
    (hb : 1 < b) (hC : 2 ≤ C) {q A : ℝ} (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hq1 : (b : ℝ)^d*q ≤ 1)
    (hsmall : (b : ℝ)^r*((b : ℝ)^d*q) ≤ 1/2)
    (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (O : ∀ z, (sampleVolume sites z.2).Orientation (extendSample sites (fun x => (z.1 x).2)) (core z)) :
    let μ := markedFiniteLaw sites p rate
    let V := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let ω := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun x => (z.1 x).2)
    let flux := fun z =>
      let G := (V z).directed (ω z) (core z) (O z)
      let a := fun e => p * (V z).displacement (ω z) (core z) (O z) axis e
      CutVolume.bondScore (V z) (ω z) (core z) (O z) (G.fluxWeight a (trial G a K)) root
    (∀ (y : sites × Port d) j, 0 < j →
      μ.real {z | C*b^j ≤ (V z).dartJumpDiameter (ω z) (core z) (.inl y)} ≤ A*q^(2^j)) →
    let F := ((2*d : ℕ) : ℝ) * (7*((K+1 : ℕ) : ℝ)*(C : ℝ))^d
    (∫ z, |flux z|^r ∂μ) ≤
      ((2*(K : ℝ)+1)*p*(C*b : ℕ))^r * (1+2*(F*A)*(b : ℝ)^r*((b : ℝ)^d*q)^2) := by
  intro μ V ω flux htail F
  let : IsProbabilityMeasure μ := by dsimp [μ,markedFiniteLaw]; infer_instance
  let δ := ((K : ℝ)+1/2)*p
  let Z (z : MarkedSample sites × CutSample sites) := ⌊|flux z|/(2*δ)⌋₊
  let q' := (b : ℝ)^d*q
  have hδ : 0 < δ := mul_pos (by positivity) hp
  have hf : 0 ≤ F := by dsimp [F]; positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.le
  have hZ (j : ℕ) (hj : 0 < j) : μ.real {z | C*b^j ≤ Z z} ≤ (F*A)*q'^(2^j) := by
    let D := C*b^j
    have hD : 2 < D := by
      have hpow : b ≤ b^j := by simpa using (Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ j by omega))
      have hh : 2*2 ≤ D := Nat.mul_le_mul hC (hb.trans_le hpow)
      omega
    have hsub : {z | D ≤ Z z} ⊆ {z | ((K : ℝ)+1/2)*(p*((D : ℝ)+2)) < |flux z|} := by
      intro z hz
      have hz' : (D : ℝ) ≤ |flux z|/(2*δ) := (Nat.le_floor_iff (by positivity)).mp hz
      have hh := (le_div_iff₀ (show 0 < 2*δ by positivity)).mp hz'
      have hD' : (2 : ℝ) < D := by exact_mod_cast hD
      change ((K : ℝ)+1/2)*(p*((D : ℝ)+2)) < |flux z|
      have hlt := mul_lt_mul_of_pos_left (show (D : ℝ)+2 < 2*(D : ℝ) by linarith) hδ
      dsimp only [δ] at hh hlt
      linarith only [hh, show ((K : ℝ)+1/2)*(p*((D : ℝ)+2)) < (D : ℝ)*(2*(((K : ℝ)+1/2)*p)) by
        convert hlt using 1 <;> ring]
    let cost := ENNReal.ofReal (A*q^(2^j))
    have hsv (y : sites × Port d) :
        μ {z | D < (V z).dartJumpDiameter (ω z) (core z) (.inl y)} ≤ cost := by
      have hmono := (measure_mono (μ := μ)
        (show {z | D < (V z).dartJumpDiameter (ω z) (core z) (.inl y)} ⊆
          {z | C*b^j ≤ (V z).dartJumpDiameter (ω z) (core z) (.inl y)} from fun z h => by
            change D < (V z).dartJumpDiameter (ω z) (core z) (.inl y) at h
            exact h.le))
      apply hmono.trans
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail y j hj)
    have htailScore := markedFiniteLaw_bondScore_tail sites p hp.le rate axis K D root core O cost hsv
    have ha := (measure_mono (μ := μ) hsub).trans htailScore
    have ha' := ENNReal.toReal_mono (show
        ((2*d : ℕ) : ℝ≥0∞) * ((2*((K+1)*(D+2))+1 : ℕ) : ℝ≥0∞)^d * cost ≠ ⊤ by
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
        ENNReal.ofReal_ne_top) ha
    have hcount : (((2*((K+1)*(D+2))+1 : ℕ) : ℝ)) ≤ 7*((K+1 : ℕ) : ℝ)*(D : ℝ) := by
      have hK : (1 : ℝ) ≤ ((K+1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos K)
      have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
      push_cast at *
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ K by positivity) (sub_nonneg.mpr hD'),
        hD']
    have hany : ((b : ℝ)^d)^j ≤ ((b : ℝ)^d)^(2^j) :=
      pow_le_pow_right₀ (one_le_pow₀ hb1) (Nat.lt_two_pow_self (n := j)).le
    change μ.real {z | D ≤ Z z} ≤ _
    calc
      _ ≤ ((2*d : ℕ) : ℝ) * (((2*((K+1)*(D+2))+1 : ℕ) : ℝ))^d * (A*q^(2^j)) := by
        simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
          cost,ENNReal.toReal_ofReal (mul_nonneg hA (pow_nonneg hq _))] using ha'
      _ ≤ ((2*d : ℕ) : ℝ) * (7*((K+1 : ℕ) : ℝ)*(D : ℝ))^d * (A*q^(2^j)) := by gcongr
      _ = F * ((b : ℝ)^d)^j * (A*q^(2^j)) := by
        dsimp only [F,D]
        push_cast
        rw [show 7*((K : ℝ)+1)*((C : ℝ)*(b : ℝ)^j) = (7*((K : ℝ)+1)*C)*(b : ℝ)^j by ring,
          mul_pow, pow_right_comm ((b : ℝ))]
        ring
      _ ≤ _ := by
        dsimp only [q']
        rw [mul_pow]
        calc
          _ ≤ F * ((b : ℝ)^d)^(2^j) * (A*q^(2^j)) := by gcongr
          _ = _ := by ring
  have hlong := truncated_branching_moment μ Z hb (show 0 < C by omega) r
    (show 0 ≤ q' from mul_nonneg (by positivity) hq) hq1 (mul_nonneg hf hA) hsmall hZ
  have hpoint (z : MarkedSample sites × CutSample sites) :
      |flux z|^r ≤ (2*δ)^r * (((C*b : ℕ) : ℝ)^r +
        if C*b ≤ Z z then ((Z z+1 : ℕ) : ℝ)^r else 0) := by
    have hflo := Nat.lt_floor_add_one (|flux z|/(2*δ))
    have hflux : |flux z| ≤ (2*δ) * ((Z z+1 : ℕ) : ℝ) := by
      have h := (div_lt_iff₀ (show 0 < 2*δ by positivity)).mp hflo
      push_cast
      exact h.le.trans_eq (mul_comm _ _)
    calc
      _ ≤ ((2*δ)*((Z z+1 : ℕ) : ℝ))^r := pow_le_pow_left₀ (abs_nonneg _) hflux _
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split
        · linarith [show 0 ≤ ((C*b : ℕ) : ℝ)^r by positivity]
        · rename_i hn
          rw [add_zero]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show Z z+1 ≤ C*b by omega)) _
  calc
    _ ≤ ∫ z, (2*δ)^r * (((C*b : ℕ) : ℝ)^r +
        if C*b ≤ Z z then ((Z z+1 : ℕ) : ℝ)^r else 0) ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = (2*δ)^r * (((C*b : ℕ) : ℝ)^r +
        ∫ z, if C*b ≤ Z z then ((Z z+1 : ℕ) : ℝ)^r else 0 ∂μ) := by
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
      simp
    _ ≤ (2*δ)^r * (((C*b : ℕ) : ℝ)^r + ((C*b : ℕ) : ℝ)^r * (2*(F*A)*(b : ℝ)^r*q'^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hlong) (by positivity)
    _ = _ := by
      change (2*δ)^r * (((C*b : ℕ) : ℝ)^r + ((C*b : ℕ) : ℝ)^r * _) =
        (((2*(K : ℝ)+1)*p)*((C*b : ℕ) : ℝ))^r * _
      rw [mul_pow, show (2*(K : ℝ)+1)*p = 2*δ by dsimp [δ]; ring]
      dsimp only [q']
      ring

end LorentzMirror.Affine
