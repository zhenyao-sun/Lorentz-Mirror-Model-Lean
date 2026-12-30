import LorentzMirror.Affine.TerminalEnergy
import LorentzMirror.Moments.ExitWalk

namespace LorentzMirror.Affine

open Moments DirectedNetwork Filter
open scoped Topology BigOperators

variable {I T E : Type*} [Fintype I] [Fintype T] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

private theorem outAverage_linear_combination (hs : G.ReachesSink)
    (f g : I ⊕ T → ℝ) (a b : ℝ) (x : I) :
    G.outAverage (fun y => f y + a * g y + b) x =
      G.outAverage f x + a * G.outAverage g x + b := by
  classical
  unfold outAverage outDegree outFlux
  have h (e : E) : (if G.tail e = .inl x then f (G.head e) + a * g (G.head e) + b else 0) =
      (if G.tail e = .inl x then f (G.head e) else 0) +
      a * (if G.tail e = .inl x then g (G.head e) else 0) +
      b * (if G.tail e = .inl x then 1 else 0) := by
    split <;> simp_all
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  rw [div_self (show (∑ e, if G.tail e = .inl x then (1 : ℝ) else 0) ≠ 0 from
    (G.positive_outDegree hs x).ne'), mul_one]

/-- The directed walk's second moment of the displacement from a source
is computed by first and second harmonic boundary payoffs. -/
theorem source_square_walk_limit (hb : G.Balanced) (hg : G.ReachesGround)
    {u q : I ⊕ T → ℝ} (hu : G.Harmonic u) (hq : G.Harmonic q)
    (hboundary : ∀ t, q (.inr t) = (u (.inr t))^2)
    (start : T) (head : I ⊕ T) :
    let pay (t : T) := (u (.inr t) - u (.inr start))^2
    Tendsto (fun n => potential (G.exitPrefix pay n) pay head) atTop
      (𝓝 (q head - 2 * u (.inr start) * u head + (u (.inr start))^2)) := by
  let pay (t : T) := (u (.inr t) - u (.inr start))^2
  let C := ∑ t, pay t
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbnd (t : T) : 0 ≤ pay t ∧ pay t ≤ C :=
    ⟨sq_nonneg _, Finset.single_le_sum (f := pay) (fun x _ => sq_nonneg (u (Sum.inr x) - u (Sum.inr start))) (Finset.mem_univ t)⟩
  let hs := G.reachesSink_of_balanced hb hg
  obtain ⟨z, hz, hlim⟩ := G.exitPrefix_tendsto_harmonic hs hC hbnd
  let profile (y : I ⊕ T) := q y - 2 * u (.inr start) * u y + (u (.inr start))^2
  have hpay (t : T) : profile (.inr t) = pay t := by
    dsimp [profile, pay]
    rw [hboundary]
    ring
  have hprof : G.Harmonic profile := by
    intro x
    have hf : profile = fun y => q y + (-(2 * u (.inr start))) * u y + (u (.inr start))^2 := by
      funext y
      dsimp [profile]
      ring
    rw [hf, outAverage_linear_combination G hs, hu x, hq x]
  have hpot : potential (fun x => profile (.inl x)) pay = profile := by
    funext y
    cases y with
    | inl x => rfl
    | inr t => exact (hpay t).symm
  obtain ⟨w, _, hw⟩ := G.harmonic_existsUnique hb hg pay
  have he : z = fun x => profile (.inl x) :=
    (hw z hz).trans (hw _ (by change G.Harmonic (potential (fun x => profile (.inl x)) pay); rw [hpot]; exact hprof)).symm
  change Tendsto (fun n => potential (G.exitPrefix pay n) pay head) atTop (𝓝 (profile head))
  cases head with
  | inl x =>
    rw [he] at hlim
    exact hlim x
  | inr t =>
    simpa only [potential, hpay] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => pay t) atTop (𝓝 (pay t)))

/-- Summed squared displacement under the outgoing walk converges to
the finite affine energy. The first forced edge of each source is
included even if its head is already a terminal. -/
theorem summed_walk_limit_eq_energy (hb : G.Balanced) (hg : G.ReachesGround)
    {u q : I ⊕ T → ℝ} (hu : G.Harmonic u) (hq : G.Harmonic q)
    (hboundary : ∀ t, q (.inr t) = (u (.inr t))^2) :
    Tendsto (fun n : ℕ => ∑ e, match G.tail e with
      | .inl _ => 0
      | .inr start =>
        let pay (t : T) := (u (.inr t) - u (.inr start))^2
        potential (G.exitPrefix pay n) pay (G.head e))
      atTop (𝓝 (∑ e, (G.gradient u e)^2)) := by
  rw [harmonic_terminal_energy G hb hg hu hq hboundary]
  apply tendsto_finsetSum
  intro e _
  cases h : G.tail e with
  | inl x => exact tendsto_const_nhds
  | inr t => exact source_square_walk_limit G hb hg hu hq hboundary t (G.head e)

end

end LorentzMirror.Affine
