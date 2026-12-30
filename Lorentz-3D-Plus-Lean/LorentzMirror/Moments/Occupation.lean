import LorentzMirror.Moments.WalkKernel
import Mathlib.Topology.Order.MonotoneConvergence

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- Apply one interior transition to a visit-mass profile. -/
def moveMass (m : I → ℝ) (y : I) : ℝ := ∑ x, m x * G.killedTransition x y

/-- Accumulated arrival mass up to a finite walk prefix. Mass entering at
the source terminals starts each prefix, and reaching a sink kills that
part of the mass. -/
def visits : ℕ → I → ℝ
  | 0 => 0
  | n + 1 => G.sourceInflow + G.moveMass (visits n)

omit [Fintype I] in
theorem sourceInflow_nonneg (y : I) : 0 ≤ G.sourceInflow y := by
  classical
  unfold sourceInflow inFlux
  apply Finset.sum_nonneg
  intro e _
  by_cases h : G.head e = .inl y <;> cases ht : G.tail e <;> simp [h, ht]

theorem moveMass_mono : Monotone G.moveMass := by
  intro m m' hm y
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (hm x) (G.killedTransition_nonneg x y)

theorem visits_monotone : Monotone G.visits := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro y
    simpa [visits, moveMass] using G.sourceInflow_nonneg y
  | succ n ih =>
    intro y
    simp only [visits, Pi.add_apply]
    exact add_le_add_right (G.moveMass_mono ih y) _

theorem visits_le_degree (hs : G.ReachesSink) (hb : G.Balanced) (n : ℕ) :
    G.visits n ≤ G.outDegree := by
  induction n with
  | zero =>
    exact fun x => (G.positive_outDegree hs x).le
  | succ n ih =>
    intro y
    exact (add_le_add_right (G.moveMass_mono ih y) _).trans_eq (G.occupancy_balance hs hb y)

omit [Fintype I] in
private theorem reverseDirichlet_eq_degree_sub (u : I → ℝ) (y : I) :
    G.reverseDirichlet u y = G.inDegree y * u y -
      G.inFlux (fun e => zeroExtend u (G.tail e)) y := by
  classical
  unfold reverseDirichlet inDegree inFlux
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : G.head e = .inl y <;> simp [h, gradient]

private theorem moveMass_eq_inFlux (m : I → ℝ) (y : I) :
    G.moveMass m y = G.inFlux (fun e => zeroExtend (fun x => m x / G.outDegree x) (G.tail e)) y := by
  classical
  let a : E → ℝ := fun e => if G.head e = .inl y then 1 else 0
  let u : I → ℝ := fun x => m x / G.outDegree x
  calc
    _ = ∑ x, u x * G.outFlux a x := by
      apply Finset.sum_congr rfl
      intro x _
      change m x * (G.outFlux a x / G.outDegree x) = (m x / G.outDegree x) * G.outFlux a x
      ring
    _ = ∑ e, zeroExtend u (G.tail e) * a e := G.sum_mul_outFlux u a
    _ = _ := by
      unfold inFlux a
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : G.head e = .inl y <;> simp [h, u]

private theorem reverseDirichlet_injective (hg : G.ReachesGround) (hb : G.Balanced) :
    Function.Injective G.reverseDirichlet := by
  have hi : Function.Injective G.reverseDirichletLinear := by
    refine (injective_iff_map_eq_zero G.reverseDirichletLinear).2 fun u hu => ?_
    rw [G.reverseDirichletLinear_apply] at hu
    have h1 := G.grounded_green u u
    have h2 := G.energy_eq_two_dirichlet hb u
    simp only [grounded, hu, Pi.zero_apply, add_zero] at h1
    change _ = G.energy u at h1
    exact G.eq_zero_of_energy_eq_zero hg (by linarith)
  intro u v huv
  exact hi huv

/-- The degree profile is the unique visit mass fixed by source injection
and one step of the killed walk. -/
theorem fixed_visit_mass_eq_degree (hg : G.ReachesGround) (hs : G.ReachesSink)
    (hb : G.Balanced) {m : I → ℝ} (hm : G.sourceInflow + G.moveMass m = m) :
    m = G.outDegree := by
  have hsolve (z : I → ℝ) (hz : G.sourceInflow + G.moveMass z = z) :
      G.reverseDirichlet (fun x => z x / G.outDegree x) = G.sourceInflow := by
    funext x
    rw [G.reverseDirichlet_eq_degree_sub, ← hb x, ← G.moveMass_eq_inFlux]
    have hleft : G.outDegree x * (z x / G.outDegree x) = z x := by
      field_simp [(G.positive_outDegree hs x).ne']
    rw [hleft]
    have h := congrFun hz x
    change G.sourceInflow x + G.moveMass z x = z x at h
    linarith
  have hk : G.sourceInflow + G.moveMass G.outDegree = G.outDegree :=
    funext (G.occupancy_balance hs hb)
  have hratio := G.reverseDirichlet_injective hg hb ((hsolve m hm).trans (hsolve _ hk).symm)
  funext x
  exact (div_left_inj' (G.positive_outDegree hs x).ne').1 (congrFun hratio x)

/-- The total accumulated interior visits of the summed-source uniform
outgoing walk converge to the degree vector. -/
theorem visits_tendsto_degree (hg : G.ReachesGround) (hb : G.Balanced) (y : I) :
    Tendsto (fun n : ℕ => G.visits n y) atTop (𝓝 (G.outDegree y)) := by
  have hs := G.reachesSink_of_balanced hb hg
  let m (y : I) := ⨆ n : ℕ, G.visits n y
  have ht (x : I) : Tendsto (fun n : ℕ => G.visits n x) atTop (𝓝 (m x)) :=
    tendsto_atTop_ciSup (fun n k h => G.visits_monotone h x)
      ⟨G.outDegree x, fun _ ⟨n, hn⟩ => hn ▸ G.visits_le_degree hs hb n x⟩
  have hfix : G.sourceInflow + G.moveMass m = m := by
    funext x
    have hleft : Tendsto (fun n : ℕ => G.visits (n + 1) x) atTop
        (𝓝 (G.sourceInflow x + G.moveMass m x)) := by
      simp only [visits, Pi.add_apply, moveMass]
      exact tendsto_const_nhds.add (tendsto_finsetSum _ (fun z _ => (ht z).mul_const _))
    have hright : Tendsto (fun n : ℕ => G.visits (n + 1) x) atTop (𝓝 (m x)) :=
      (ht x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hleft hright
  rw [← G.fixed_visit_mass_eq_degree hg hs hb hfix]
  exact ht y

end
end LorentzMirror.Moments.DirectedNetwork
