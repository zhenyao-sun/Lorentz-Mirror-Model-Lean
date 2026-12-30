import LorentzMirror.Moments.GroundedLowModes
import LorentzMirror.Moments.ProjectionCongestion

namespace LorentzMirror.Moments

open scoped Classical BigOperators

variable {d : ℕ}

/-- Testing a projected gradient against itself on light links gives
a coercive bound after both endpoint values on heavy links are set
to zero. -/
theorem projected_light_gradient {A : Type*} [Fintype A]
    (W drop : A → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hzero : ∀ e, R < W e → drop e = 0)
    (hdual : ∀ f : A → ℝ, (∑ e, f e * drop e)^2 ≤ C * ∑ e, W e * (f e)^2) :
    ∑ e, (drop e)^2 ≤ C * R := by
  have hsum : (∑ e, W e * (drop e)^2) ≤ R * ∑ e, (drop e)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : R < W e
    · simp [hzero e h]
    · exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg _)
  have h := (hdual drop).trans (mul_le_mul_of_nonneg_left hsum hC)
  simp only [← sq] at h
  have hmass : 0 ≤ ∑ e, (drop e)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : (∑ e, (drop e)^2) = 0
  · rw [hz]
    exact mul_nonneg hC hR
  · have hpos : 0 < ∑ e, (drop e)^2 := lt_of_le_of_ne hmass (fun he => hz he.symm)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [h]

/-- Expected heavy-link count from a moment of the actual route
weights, without requiring independence between different links. -/
theorem expected_heavy_link_count {Ω F : Type*} [Fintype Ω] [Fintype F]
    (mass : Ω → ℝ) (hmass : ∀ z, 0 ≤ mass z)
    (W : Ω → F → ℝ) (hW : ∀ z f, 0 ≤ W z f) {R C : ℝ} (hR : 0 < R)
    (k : ℕ) (hC : ∀ f, ∑ z, mass z * (W z f)^k ≤ C) :
    (∑ z, mass z * ((Finset.univ.filter fun f => R < W z f).card : ℝ)) ≤
      (Fintype.card F : ℝ) * C / R^k := by
  classical
  have hpow : 0 < R^k := pow_pos hR _
  have hcount (z : Ω) : (((Finset.univ.filter fun f => R < W z f).card : ℕ) : ℝ) =
      ∑ f, if R < W z f then (1 : ℝ) else 0 := by simp
  have hp (z : Ω) (f : F) : (if R < W z f then (1 : ℝ) else 0) * R^k ≤ (W z f)^k := by
    split
    · simpa only [one_mul] using pow_le_pow_left₀ hR.le (le_of_lt (by assumption)) k
    · rw [zero_mul]; exact pow_nonneg (hW z f) _
  apply (le_div_iff₀ hpow).mpr
  calc
    _ = ∑ z, ∑ f, mass z * ((if R < W z f then (1 : ℝ) else 0) * R^k) := by
      simp only [hcount, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ ∑ z, ∑ f, mass z * (W z f)^k :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (hp z f) (hmass z)
    _ = ∑ f, ∑ z, mass z * (W z f)^k := Finset.sum_comm
    _ ≤ ∑ _f : F, C := Finset.sum_le_sum fun f _ => hC f
    _ = _ := by simp


namespace DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- The actual grounded spectrum is bounded using a constraint at each
end of each heavy projected link plus one mean per selected rectangle.
The weighted routing comparison supplies the light-gradient bound. -/
theorem groundedLowCount_projected_on_range (G : DirectedNetwork I T E)
    (links : Finset (GridLink d)) (W : links → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (project : (I → ℝ) →ₗ[ℝ] (Site d → ℝ)) (cells : Finset (Site d))
    {Rects : Type*} [Fintype Rects] (rectangle : Rects → Finset (Site d))
    (K A B L : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (henergy : ∀ u (flow : links → ℝ),
      (∑ e : links, flow e * (project u e.val.head - project u e.val.1))^2 ≤
        (K * G.energy u) * ∑ e, W e * (flow e)^2)
    (hpoincare : ∀ u, (∀ r, ∑ x ∈ rectangle r, project u x = 0) →
      (∑ x ∈ cells, (project u x)^2) ≤ L * ∑ e : links, (project u e.val.head - project u e.val.1)^2)
    (hmass : ∀ u, sqMass u ≤ A * G.energy u + B * ∑ x ∈ cells, (project u x)^2)
    {α : ℝ} (hsmall : (A + B * L * K * R) * α < 1) :
    lowCount G.groundedEigenvalues α ≤
      2 * (Finset.univ.filter (fun e : links => R < W e)).card + Fintype.card Rects := by
  classical
  let heavy := (Finset.univ : Finset links).filter fun e => R < W e
  let indices := (heavy × Bool) ⊕ Rects
  have hcard : Fintype.card indices = 2 * heavy.card + Fintype.card Rects := by
    simp [indices, mul_comm]
  let φ : indices ≃ Fin (2 * heavy.card + Fintype.card Rects) :=
    (Fintype.equivFin indices).trans (finCongr hcard)
  let coord (a : indices) : (I → ℝ) →ₗ[ℝ] ℝ :=
    match a with
    | .inl (e, side) => (LinearMap.proj (if side then e.val.val.head else e.val.val.1)).comp project
    | .inr r => ∑ x ∈ rectangle r, (LinearMap.proj x).comp project
  let test := LinearMap.pi (fun i => coord (φ.symm i))
  apply G.groundedLowCount_le_constraints test (by positivity) hsmall
  intro u hz
  have hz' (a : indices) : coord a u = 0 := by
    simpa [test] using congrFun hz (φ a)
  have hd (e : links) (he : R < W e) : project u e.val.head - project u e.val.1 = 0 := by
    let f : heavy := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have h₁ : project u e.val.head = 0 := hz' (.inl (f, true))
    have h₂ : project u e.val.1 = 0 := hz' (.inl (f, false))
    rw [h₁, h₂, sub_zero]
  have hr (r : Rects) : ∑ x ∈ rectangle r, project u x = 0 := by
    simpa only [coord, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply] using hz' (.inr r)
  have he₀ : 0 ≤ G.energy u := G.energy_nonneg u
  have hlight := projected_light_gradient W (fun e : links => project u e.val.head - project u e.val.1)
    (mul_nonneg hK he₀) hR hd (henergy u)
  have hmass' := mul_le_mul_of_nonneg_left ((hpoincare u hr).trans
    (mul_le_mul_of_nonneg_left hlight hL)) hB
  calc
    _ ≤ A * G.energy u + B * (∑ x ∈ cells, (project u x)^2) := hmass u
    _ ≤ A * G.energy u + B * (L * ((K * G.energy u) * R)) := add_le_add le_rfl hmass'
    _ = _ := by ring

/-- The same constraint count when the grid estimate holds on all
grid potentials with the required block means. -/
theorem groundedLowCount_projected (G : DirectedNetwork I T E)
    (links : Finset (GridLink d)) (W : links → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (project : (I → ℝ) →ₗ[ℝ] (Site d → ℝ)) (cells : Finset (Site d))
    {Rects : Type*} [Fintype Rects] (rectangle : Rects → Finset (Site d))
    (K A B L : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (henergy : ∀ u (flow : links → ℝ),
      (∑ e : links, flow e * (project u e.val.head - project u e.val.1))^2 ≤
        (K * G.energy u) * ∑ e, W e * (flow e)^2)
    (hpoincare : ∀ v : Site d → ℝ, (∀ r, ∑ x ∈ rectangle r, v x = 0) →
      (∑ x ∈ cells, (v x)^2) ≤ L * ∑ e : links, (v e.val.head - v e.val.1)^2)
    (hmass : ∀ u, sqMass u ≤ A * G.energy u + B * ∑ x ∈ cells, (project u x)^2)
    {α : ℝ} (hsmall : (A + B * L * K * R) * α < 1) :
    lowCount G.groundedEigenvalues α ≤
      2 * (Finset.univ.filter (fun e : links => R < W e)).card + Fintype.card Rects := by
  exact G.groundedLowCount_projected_on_range links W hR project cells rectangle K A B L hK hA hB hL
    henergy (fun u => hpoincare (project u)) hmass hsmall

end DirectedNetwork

end LorentzMirror.Moments
