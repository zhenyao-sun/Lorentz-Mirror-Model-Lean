import LorentzMirror.Homogenization.RootedCurrentDivergenceLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Filter MeasureTheory
open scoped Classical Matrix Matrix.Norms.Operator Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments DirectedNetwork

/-- The actual named finite grounded potential is a pointwise limit of
polynomials with dimension-only order and coefficients. -/
theorem finiteCoordinatePotential_polynomial_tendsto (d : ℕ) :
    ∃ order : ℕ → ℕ, ∀ (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
      (s : V.PathSigns ω) (i : Fin d) (x : V.Interior ω K),
      Tendsto (fun k => finiteNamedPolynomialPotential V ω s K i (order k)
        (integratedHeatCoeff (k : ℝ)) x.val.val) atTop
        (𝓝 (finitePhysicalCoordinatePotential V ω K s i x.val.val)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose order horder using fun k : ℕ => integratedGroundedHeat_polynomial_sq
    (D := 2 * (d : ℝ)) (by positivity) (T₀ := (k : ℝ)) (by positivity) (hε k)
  refine ⟨order,?_⟩
  intro V ω K s i x
  let O := V.orientationFromSigns ω K s
  let G := V.directed ω K O
  let f := coordinateCurrentForce G (V.coordinate ω K i)
  let P (k : ℕ) := ∑ j ∈ Finset.range (order k), integratedHeatCoeff (k : ℝ) j • G.groundedMatrix^j
  let W (k : ℕ) := integratedGroundedHeat G (k : ℝ) *ᵥ f
  haveI : Nonempty (V.Interior ω K) := ⟨x⟩
  have hdeg (y : V.Interior ω K) : G.outDegree y + G.inDegree y ≤ 2 * (d : ℝ) := by
    rw [← V.orientationFromSigns_balanced ω K s y]
    have h := V.orientationFromSigns_outDegree_le ω K s y
    change G.outDegree y ≤ d at h
    linarith
  have hbound (k : ℕ) : ((W k x - (P k *ᵥ f) x)^2) ≤ ε k^2 * ∑ y, (f y)^2 := by
    have h := horder k G hdeg f
    change (∑ y, (((integratedGroundedHeat G (k : ℝ) - P k) *ᵥ f) y)^2) ≤ _ at h
    rw [Matrix.sub_mulVec] at h
    exact (Finset.single_le_sum (f := fun y => ((W k - P k *ᵥ f) y)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    convert h.inv_tendsto_atTop using 1
    funext k
    simp [ε,one_div]
  have habs (k : ℕ) : |W k x - (P k *ᵥ f) x| ≤ ε k * Real.sqrt (∑ y, (f y)^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
    exact hbound k
  have hdiff : Tendsto (fun k => W k x - (P k *ᵥ f) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => abs_nonneg _) habs
    simpa using hε₀.mul_const (Real.sqrt (∑ y, (f y)^2))
  have hh : Tendsto (fun k : ℕ => G.heatTailPotential f (k : ℝ) x) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_natCast_atTop_atTop
  have he (k : ℕ) : W k x = G.heatTailPotential f 0 x - G.heatTailPotential f (k : ℝ) x := by
    have := congrFun (heatTailPotential_sub_window G (V.reachesGround ω K O) f (k : ℝ)) x
    change G.heatTailPotential f 0 x - W k x = _ at this
    linarith
  have hw : Tendsto (fun k => W k x) atTop (𝓝 (G.heatTailPotential f 0 x)) := by
    simp_rw [he]
    simpa using hh.const_sub (G.heatTailPotential f 0 x)
  have hp : Tendsto (fun k => (P k *ᵥ f) x) atTop (𝓝 (G.heatTailPotential f 0 x)) := by
    simpa only [sub_sub_cancel,sub_zero] using hw.sub hdiff
  simpa only [finiteNamedPolynomialPotential_eq_matrix,finitePhysicalCoordinatePotential_on_interior,
    P,f,G,O] using hp

/-- The actual finite resolver at an outward named port is recovered
by the same universal polynomial sequence, including terminal returns. -/
theorem finiteNamedResolvent_polynomial_tendsto (d : ℕ) :
    ∃ order : ℕ → ℕ, ∀ (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
      (s : V.PathSigns ω) (i : Fin d) (a : State d),
      a.2 ∈ finiteCurrentPorts V ω s K a.1 →
      Tendsto (fun k => (finiteNamedPolynomialCurrent V ω s K i (order k)
        (integratedHeatCoeff (k : ℝ)) (.inl a)).getD 0) atTop
        (𝓝 (finiteNamedIncidenceCurrent V ω K (finitePhysicalCoordinatePotential V ω K s i) a)) := by
  obtain ⟨order,horder⟩ := finiteCoordinatePotential_polynomial_tendsto d
  refine ⟨order,?_⟩
  intro V ω K s i a ha
  obtain ⟨e,he⟩ := (finiteCurrentPorts_iff_jumpName V ω K s a).mp ha
  let u := finitePhysicalCoordinatePotential V ω K s i
  let v (k : ℕ) := finiteNamedPolynomialPotential V ω s K i (order k) (integratedHeatCoeff (k : ℝ))
  have hp (y : V.Interior ω K ⊕ V.Terminal) :
      Tendsto (fun k => zeroExtend (fun q : V.Interior ω K => v k q.val.val) y) atTop
        (𝓝 (zeroExtend (fun q : V.Interior ω K => u q.val.val) y)) := by
    cases y with
    | inl y => exact horder V ω K s i y
    | inr t => exact tendsto_const_nhds
  have h (k : ℕ) :
      (finiteNamedPolynomialCurrent V ω s K i (order k) (integratedHeatCoeff (k : ℝ)) (.inl a)).getD 0 =
        finiteNamedIncidenceCurrent V ω K (v k) a := rfl
  simp only [h, finiteNamedIncidenceCurrent_of_jump V ω K _ a e he]
  exact (hp _).sub (hp _)

/-- Each actual finite resolvent coordinate is measurable on the
original marked, cut, digit and common-sign sample. -/
theorem measurable_rootedFiniteResolventAt {d b B : ℕ} [NeZero b] [NeZero B]
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (i : Fin d) :
    Measurable (rootedFiniteResolventAt (B := B) (b := b) lineCap trailCap incompleteCap expansion
      rank hr n a i) := by
  obtain ⟨order,horder⟩ := finiteNamedResolvent_polynomial_tendsto d
  apply measurable_of_tendsto_metrizable (f := fun k =>
    rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion
      rank hr n a i (order k) (integratedHeatCoeff (k : ℝ)))
  · exact fun k => measurable_rootedFinitePolynomialAt (B := B)
      lineCap trailCap incompleteCap expansion rank hr n a i (order k) (integratedHeatCoeff (k : ℝ))
  · rw [tendsto_pi_nhds]
    intro z
    let V := rootedCurrentVolume (B := B) n z
    let ω := sampleMatching z.1
    let K := rootedCurrentCore (B := B) lineCap trailCap incompleteCap expansion n z
    let s := rootedCurrentSigns (B := B) rank hr n z
    change Tendsto (fun k => if a.2 ∈ finiteCurrentPorts V ω s K a.1 then
      (finiteNamedPolynomialCurrent V ω s K i (order k) (integratedHeatCoeff (k : ℝ)) (.inl a)).getD 0
      else 0) atTop (𝓝 (if a.2 ∈ finiteCurrentPorts V ω s K a.1 then
      finiteNamedIncidenceCurrent V ω K (finitePhysicalCoordinatePotential V ω K s i) a else 0))
    by_cases ha : a.2 ∈ finiteCurrentPorts V ω s K a.1
    · simpa only [if_pos ha] using horder V ω K s i a ha
    · simp only [if_neg ha]
      exact tendsto_const_nhds

end LorentzMirror.Homogenization
