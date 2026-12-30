import LorentzMirror.Homogenization.PhysicalFluxJointCoefficient
import LorentzMirror.Homogenization.PhysicalFluxLeadingReadout
import LorentzMirror.Homogenization.PhysicalFluxCellReindex

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Annealed leading part of the actual compact flux test in the
complex-dual convention of the common departure weak field. -/
noncomputable def physicalFluxLeadingExpectation (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (ε : ℝ) (k : Space d) (i : Fin d) (W : Finset (Site d))
    (J : State d → RootedSignedSample b d → ℝ) (Z : RootedSignedSample b d → ℂ)
    (ψ : Space d → ℂ) : ℂ :=
  (ε^d : ℝ) • ∑ a ∈ fluxDartWindow W, ψ (ε • rootedDartPosition a) *
    star (∫ z, Z z * (rootedLeadingAffineCoefficient (B := B) L M K h rank J i a z : ℂ) *
      (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k ε) a z /
        (ε : ℂ)) ∂rootedSignedLaw b d p rate)

/-- The full named-slot leading term converges with the exact
common-field volume factor. The terminal departure certificate is
uniform over the entire window, including labels that grow with it. -/
theorem physicalFluxLeadingExpectation_tendsto (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (k : Space d) (i : Fin d)
    (J H : ℕ → State d → RootedSignedSample b d → ℝ) (hH : ∀ n t, Measurable (H n t))
    (hJ : ∀ n t, H n t ∘ observePositiveSigns rank =ᵐ[rootedSignedLaw b d p (rates n)] J n t)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n))
    (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (W Q : ℕ → Finset (Site d)) (ψ : Space d → ℂ) (C V : ℝ) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hψ : ∀ x, ‖ψ x‖ ≤ C)
    (hW : ∀ n (a : State d), a.1 ∉ W n → ψ (ε n • rootedDartPosition (.inl a)) = 0)
    (hQ : ∀ n (a : State d), walkCellIndex B a.1 ∉ Q n → ψ (ε n • rootedDartPosition (.inl a)) = 0)
    (hCard : ∀ n, (ε n)^d * ((W n ×ˢ (Finset.univ : Finset (Port d))).card : ℝ) ≤ V)
    (U : ℕ → ℝ≥0∞) (hU : Tendsto U atTop (𝓝 0))
    (hSq : ∀ n a, (∫⁻ z, ENNReal.ofReal ((activeTerminalAffineCoefficient (B := B)
        L M K h rank (H n) i a z)^2) ∂rootedSignedLaw b d p (rates n)) ≤ U n)
    (F : WalkCellPort d B → ℂ) :
    let f (n : ℕ) (a : State d) := ψ (ε n • rootedDartPosition (.inl a)) *
      star (∫ z, Z n z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank a i z + J n a z : ℝ) : ℂ) *
        (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k (ε n)) (.inl a) z /
          (ε n : ℂ)) ∂rootedSignedLaw b d p (rates n))
    (∀ t : WalkCellPort d B, Tendsto (fun n => ((ε n)^d : ℝ) • ∑ q ∈ Q n,
      f n (shiftState (cellOffset B q) (walkCellState 0 t))) atTop (𝓝 ((((B : ℝ)^d)⁻¹ : ℝ) • F t))) →
    Tendsto (fun n => physicalFluxLeadingExpectation (B := B) L M K h p rank (rates n) (ε n)
      k i (W n) (H n) (Z n) ψ) atTop (𝓝 ((((B : ℝ)^d)⁻¹ : ℝ) • ∑ t, F t)) := by
  intro f hf
  let S n := W n ×ˢ (Finset.univ : Finset (Port d))
  let T (n : ℕ) (a : State d) :=
    ∫ z, Z n z * (activeTerminalAffineCoefficient (B := B) L M K h rank (H n) i a z : ℂ) *
      (rootedGroundedWalkGradient (B := B) L M K h rank (midpointFourierPayoff k (ε n))
        (.inr a) z / (ε n : ℂ)) ∂rootedSignedLaw b d p (rates n)
  let u (n : ℕ) (a : State d) := ψ (ε n • rootedDartPosition (.inr a))
  have ht := tendsto_terminalAffineSum_zero (B := B) L M K h p rank hr hb rates ε hε hrate H hH
    Z hZ hZb k i U hU hSq S C V hC hV hCard (fun n a => star (u n a))
    (fun n a => by rw [norm_star]; exact hψ _)
  change Tendsto (fun n => ((ε n)^d : ℝ) • ∑ a ∈ S n, star (u n a) * T n a) atTop (𝓝 0) at ht
  have ht' : Tendsto (fun n => ((ε n)^d : ℝ) • ∑ a ∈ S n, u n a * star (T n a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,star_smul,star_trivial,star_sum,star_mul,star_star,mul_comm,star_zero]
      using (continuous_star.tendsto (0 : ℂ)).comp ht
  have hc := tendsto_fluxCoreSum_of_cellPortLimits (B := B) ε W Q f
    (fun n a ha => by simp [f,hW n a ha]) (fun n a ha => by simp [f,hQ n a ha]) F hf
  have hl := hc.add ht'
  rw [add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  unfold physicalFluxLeadingExpectation fluxDartWindow
  dsimp only
  rw [Finset.sum_disjSum,smul_add]
  congr 1
  apply congrArg (fun x : ℂ => (ε n ^ d : ℝ) • x)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun x : ℂ => ψ (ε n • rootedDartPosition (.inl a)) * star x)
  apply integral_congr_ae
  filter_upwards [hJ n a] with z hz
  change Z n z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank a i z + J n a z : ℝ) : ℂ) * _ =
    Z n z * ((rootedCoreDepartureDisplacement (B := B) L M K h rank a i z +
      H n a (observePositiveSigns rank z) : ℝ) : ℂ) * _
  rw [show H n a (observePositiveSigns rank z) = J n a z from hz]

end LorentzMirror.Homogenization
