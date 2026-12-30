import LorentzMirror.Homogenization.RareRoot.RootedRouteGoodEvents
import Mathlib.Data.Nat.Log

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d n b B : ℕ} [NeZero b] [NeZero B]

theorem exclusionCubeEdges_card_le (q : Site d) (R : ℕ) :
    (exclusionCubeEdges q R).card ≤ d * (2*R+1)^d := by
  rw [exclusionCubeEdges,Finset.card_map,Finset.card_univ]
  let f (e : SpectralEdge d (2*R+1)) : Fin d × (Fin d → Fin (2*R+1)) := (e.1,e.2.val)
  have hi : Function.Injective f := by
    intro i j he
    cases i with
    | mk i x =>
      cases j with
      | mk j y =>
        have hj : i = j := congrArg Prod.fst he
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.snd he))
  simpa [Fintype.card_prod,Fintype.card_fun] using Fintype.card_le_of_injective f hi

/-- Double-exponential ancestor tails dominate every inverse power of
the actual radius, with the height selected by the integer logarithm. -/
theorem rootedRoute_log_height_tail (hb : 1 < b) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ), 0 < R →
      ((1/2 : ℝ)^(2^(Nat.log b R) : ℕ)) ≤ C / (R:ℝ)^a := by
  let D := (b:ℝ)^a
  let s (j : ℕ) := D^j * (1/2:ℝ)^(2^j : ℕ)
  have hs : Summable s := summable_geometric_times_double_exp (by dsimp [D]; positivity)
    (by norm_num) (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsum : 0 ≤ ∑' j, s j := tsum_nonneg fun j => by dsimp [s,D]; positivity
  refine ⟨D * (∑' j, s j),mul_nonneg hD hsum,?_⟩
  intro R hR
  let j := Nat.log b R
  have hj : (R:ℝ) ≤ (b:ℝ)^(j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self hb R).le
  have hj' := pow_le_pow_left₀ (show (0:ℝ) ≤ R by positivity) hj a
  have hpow : ((b:ℝ)^(j+1))^a = D * D^j := by
    dsimp [D]
    rw [pow_succ, mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j a,mul_comm]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (1/2:ℝ)^(2^j : ℕ) * ((b:ℝ)^(j+1))^a :=
      mul_le_mul_of_nonneg_left hj' (by positivity)
    _ = D * s j := by rw [hpow]; dsimp [s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.le_tsum j fun i _ => by dsimp [s,D]; positivity)
      (by dsimp [D]; positivity)

/-- The quantitative polynomial exceptional mass for the actual
selected routes in a cube, uniformly in the positive cut rate. -/
theorem escapingSignedPalm_routeHeightBad_power_le
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (u : State (n+3))
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω u} ≠ 0)
    (hθf : environmentLaw (n+3) p {ω | Nonreturning ω u} ≠ ⊤)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (rate : I) (_ : 0 < (rate : ℝ)) (rank : State (n+3) → ℕ)
      (R : ℕ) (_ : 0 < R),
      escapingSignedPalm (b := b) p rate u rank
        (rootedRouteHeightBad (B := B) L M K h R (Nat.log b R)) ≤ ENNReal.ofReal (C / (R:ℝ)^a) := by
  let θ := (environmentLaw (n+3) p {ω | Nonreturning ω u}).toReal
  have hθp : 0 < θ := ENNReal.toReal_pos hθ hθf
  have hθe : ENNReal.ofReal θ = environmentLaw (n+3) p {ω | Nonreturning ω u} := ENNReal.ofReal_toReal hθf
  obtain ⟨C,hC,hlim⟩ := rootedRoute_log_height_tail hb (n+3+a)
  refine ⟨8*((n+3:ℕ):ℝ)*5^(n+3)*C/θ,by positivity,?_⟩
  intro rate hpos rank R hR
  let j := Nat.log b R
  let D := (exclusionCubeEdges (0 : Site (n+3)) (2*R)).card
  have hD : D ≤ (n+3)*(5*R)^(n+3) := by
    have he := exclusionCubeEdges_card_le (0 : Site (n+3)) (2*R)
    exact he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine (escapingSignedPalm_routeHeightBad_le hb L K M h p rate hpos u rank hθ R j r hr w).trans ?_
  calc
    _ ≤ (D : ℝ≥0∞) * ((ENNReal.ofReal θ)⁻¹ * (8*(1/2:ℝ≥0∞)^(2^j))) := by
      rw [hθe]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' hr _)))
    _ = ENNReal.ofReal ((D:ℝ) * (θ⁻¹ * (8*(1/2:ℝ)^(2^j)))) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_inv_of_pos hθp,
        ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hc : (D:ℝ) ≤ ((n+3:ℕ):ℝ)*(5*(R:ℝ))^(n+3) := by exact_mod_cast hD
      refine (mul_le_mul hc (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hlim R hR) (by norm_num)) (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      rw [mul_pow,pow_add]
      have hR' : (R:ℝ) ≠ 0 := by positivity
      field_simp [hR',hθp.ne']
      ring

end LorentzMirror.Homogenization
