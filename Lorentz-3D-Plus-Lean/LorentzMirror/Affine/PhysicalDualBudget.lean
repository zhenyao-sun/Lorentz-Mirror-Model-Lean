import LorentzMirror.Affine.PhysicalIncidence
import LorentzMirror.Affine.SignedTraceBound

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core) (axis : Fin d) (p : ℝ) (depth : ℕ)

local notation "I" => V.Interior ω core
local notation "G" => V.directed ω core O

/-- Conditional residual budget on the actual field. The four terms
are the bulk deviation, the signed trace on the frozen unsigned
network, the terminal edges, and the routed interior face contribution. -/
theorem physical_trial_dual_budget
    (project : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (deviation : ∀ t, ∑ x, (t x - project t x)^2 ≤ A * (G).energy t)
    (mean_bound : ∀ t x, (project t x)^2 ≤ B * (G).energy t)
    (covariance : ∀ w : V.Arrow ω core O → ℝ,
      (∫ c, (∑ e, w e * V.coinSign ω (fullPathLabel V ω core e.val) c)^2 ∂V.pathCoinLaw ω) ≤
        C * ∑ e, (w e)^2)
    (F : V.PathCoins ω → ℝ) (hF : ∀ c, 0 ≤ F c)
    (routed : ∀ c (t : I → ℝ),
      let s := V.signsOfCoins ω c
      let N := V.directed ω core (V.orientationFromSigns ω core s)
      let a := increment V ω core s axis p
      (∑ e ∈ N.regularEdges, N.fluxWeight a (trial N a depth) e *
        (zeroExtend (project t) (N.tail e) - zeroExtend (project t) (N.head e)))^2 ≤ F c * N.energy t) :
    let N (c : V.PathCoins ω) := V.directed ω core (V.orientationFromSigns ω core (V.signsOfCoins ω c))
    let a (c : V.PathCoins ω) := increment V ω core (V.signsOfCoins ω c) axis p
    let r (c : V.PathCoins ω) := remaining (N c) (a c) depth
    let w (c : V.PathCoins ω) := (N c).fluxWeight (a c) (trial (N c) (a c) depth)
    (∫ c, dualEnergy (N c) (V.reachesGround ω core _) (r c) ∂V.pathCoinLaw ω) ≤
      4 * (A * (∫ c, ∑ x, (r c x)^2 ∂V.pathCoinLaw ω) +
        C * B * (∑ e : V.Arrow ω core O, (p * V.displacement ω core O axis e)^2) +
        (2 + 2 * (2*d : ℕ) * A) * (∫ c, ∑ e ∈ (N c).boundaryEdges, (w c e)^2 ∂V.pathCoinLaw ω) +
        ∫ c, F c ∂V.pathCoinLaw ω) := by
  let signs := V.signsOfCoins ω
  let orient (c : V.PathCoins ω) := V.orientationFromSigns ω core (signs c)
  let N (c : V.PathCoins ω) := V.directed ω core (orient c)
  let a (c : V.PathCoins ω) := increment V ω core (signs c) axis p
  let r (c : V.PathCoins ω) := remaining (N c) (a c) depth
  let w (c : V.PathCoins ω) := (N c).fluxWeight (a c) (trial (N c) (a c) depth)
  let q (c : V.PathCoins ω) (x : I) := ∑ e, oneArrowCharge V ω core O project p axis e x *
    V.coinSign ω (fullPathLabel V ω core e.val) c
  let S (c : V.PathCoins ω) := dualEnergy (G) (V.reachesGround ω core O) (q c)
  let μ := V.pathCoinLaw ω
  let budget (c : V.PathCoins ω) :=
    A * (∑ x, (r c x)^2) + S c + (2 + 2 * (2*d : ℕ) * A) *
      (∑ e ∈ (N c).boundaryEdges, (w c e)^2) + F c
  have henergy (c : V.PathCoins ω) (t : I → ℝ) : (G).energy t = (N c).energy t :=
    energyPair_eq_of_orientation V ω core O (orient c) t t
  have hsign (c : V.PathCoins ω) (t : I → ℝ) :
      ((∑ e, a c e * (zeroExtend (project t) ((N c).tail e) +
        zeroExtend (project t) ((N c).head e))) / 2)^2 ≤ S c * (N c).energy t := by
    have h := signed_residual_charge_representation V ω core O project p axis t c
    dsimp only at h
    change (∑ x, t x * q c x) = _ at h
    rw [Finset.sum_div, ← h, ← henergy c t]
    have hs := pair_le_dualEnergy (G) (V.reachesGround ω core O) (q c) t
    have hpos : 0 ≤ dualEnergy (G) (V.reachesGround ω core O) (q c) := (G).energy_nonneg _
    have he : 0 ≤ (G).energy t := (G).energy_nonneg _
    have hk := pow_le_pow_left₀ (abs_nonneg _) hs 2
    simpa only [sq_abs,mul_pow,Real.sq_sqrt hpos,Real.sq_sqrt he] using hk
  have hpoint (c : V.PathCoins ω) :
      dualEnergy (N c) (V.reachesGround ω core (orient c)) (r c) ≤ 4 * budget c := by
    have hb := V.orientationFromSigns_balanced ω core (signs c)
    have hg := V.reachesGround ω core (orient c)
    have hs := (N c).reachesSink_of_balanced hb hg
    have hr : (N c).residualCharge (a c) (trial (N c) (a c) depth) = r c :=
      outFlux_sub_dirichlet (N c) hs (a c) depth
    have hD : 0 ≤ ((2*d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hS : 0 ≤ S c := (G).energy_nonneg _
    have hdev (t : I → ℝ) : (∑ x, (t x - project t x)^2) ≤ A * (N c).energy t := by
      rw [← henergy]
      exact deviation t
    have ht := (N c).projected_residual_dual_le hg hb (a c) (trial (N c) (a c) depth)
      project A ((2*d : ℕ) : ℝ) (S c) (F c) hA hD hS (hF c)
      (totalDegree_le_ports V ω core (orient c)) hdev (hsign c) (routed c)
    rw [hr] at ht
    exact ht
  have hi (f : V.PathCoins ω → ℝ) : Integrable f μ :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  change (∫ c, dualEnergy (N c) (V.reachesGround ω core (orient c)) (r c) ∂μ) ≤ _
  apply (integral_mono (hi _) (hi _) hpoint).trans
  unfold budget
  rw [integral_const_mul, integral_add (hi _) (hi _), integral_add (hi _) (hi _),
    integral_add (hi _) (hi _), integral_const_mul, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs := signed_residual_dual_le_of_covariance V ω core O project p axis C B
    hC hB mean_bound covariance
  exact add_le_add_left (add_le_add_left (add_le_add_right hs _) _) _

end LorentzMirror.Affine.CutVolume
