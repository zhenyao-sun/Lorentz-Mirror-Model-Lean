import LorentzMirror.Homogenization.RootedCurrentStencil

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

local instance : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance : MeasurableSpace (PhysicalDart d) := ⊤
local instance : MeasurableSpace (Option (PhysicalDart d)) := ⊤

private theorem measurableSet_activeIncidence (x : Site d) (p : Port d) :
    MeasurableSet {g : RootedGraphReport d | x ∈ reportedCore g ∧ (g (x,p)).2.2.1 = true} :=
  (measurableSet_reportedCore x).inter
    (((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.1)).comp
      (measurable_pi_apply (x,p))) (measurableSet_singleton true))

theorem measurableSet_reportedActiveCorePort (x : Site d) (p : Port d) :
    MeasurableSet {g : RootedGraphReport d | p ∈ reportedActiveCorePorts g x} := by
  simpa only [reportedActiveCorePorts,Finset.mem_filter,Finset.mem_univ,true_and] using
    measurableSet_activeIncidence x p

private theorem measurable_mapCurrentEndpoint (a : PhysicalDart d)
    (f : RootedGraphReport d → PhysicalDart d → ℝ)
    (hf : ∀ q, Measurable (fun g => f g q)) :
    Measurable (fun g => ((reportedCurrentEndpoint g a).map (f g)).getD 0) := by
  have hm : Measurable (fun v : RootedGraphReport d × Option (PhysicalDart d) =>
      (v.2.map (f v.1)).getD 0) :=
    measurable_from_prod_countable_left (fun q => by
      cases q with
      | none => exact measurable_const
      | some q => exact hf q)
  exact hm.comp (measurable_id.prodMk (measurable_reportedCurrentEndpoint a))

private theorem measurable_rootedGroundedPotential (u : RootedGraphReport d → Site d → ℝ)
    (hu : ∀ x, Measurable (fun g => u g x)) (a : PhysicalDart d) :
    Measurable (fun g => rootedGroundedPotential (u g) a) := by
  cases a with
  | inl q => exact hu q.1
  | inr q => exact measurable_const

theorem measurable_reportedGroundedOperator (u : RootedGraphReport d → Site d → ℝ)
    (hu : ∀ x, Measurable (fun g => u g x)) (x : Site d) :
    Measurable (fun g => reportedGroundedOperator g (u g) x) := by
  simp only [reportedGroundedOperator,reportedActiveCorePorts,Finset.sum_filter]
  apply Finset.measurable_sum
  intro p _
  exact (measurable_mapCurrentEndpoint (.inl (x,p)) (fun g q =>
    u g x - rootedGroundedPotential (u g) q) (fun q =>
      (hu x).sub (measurable_rootedGroundedPotential u hu q))).ite
        (measurableSet_activeIncidence x p) measurable_const

theorem measurable_reportedCoordinateForce
    (forward : RootedGraphReport d → State d → Bool)
    (hf : ∀ a, Measurable (fun g => forward g a)) (i : Fin d) (x : Site d) :
    Measurable (fun g => reportedCoordinateForce g (forward g) i x) := by
  simp only [reportedCoordinateForce,reportedActiveCorePorts,Finset.sum_filter]
  apply Finset.measurable_sum
  intro p _
  refine (measurable_mapCurrentEndpoint (.inl (x,p)) _ (fun q => ?_)).ite
    (measurableSet_activeIncidence x p) measurable_const
  exact measurable_const.ite ((hf (x,p)) (measurableSet_singleton true)) measurable_const

theorem measurable_reportedPolynomialPotential
    (forward : RootedGraphReport d → State d → Bool)
    (hf : ∀ a, Measurable (fun g => forward g a)) (i : Fin d) (N : ℕ)
    (coeff : ℕ → ℝ) (x : Site d) :
    Measurable (fun g => reportedPolynomialPotential g (forward g) i N coeff x) := by
  have h (k : ℕ) (x : Site d) :
      Measurable (fun g => ((reportedGroundedOperator g)^[k]
        (reportedCoordinateForce g (forward g) i)) x) := by
    induction k generalizing x with
    | zero => exact measurable_reportedCoordinateForce forward hf i x
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using measurable_reportedGroundedOperator _ ih x
  unfold reportedPolynomialPotential
  exact Finset.measurable_sum _ (fun k _ => measurable_const.mul (h k x))

/-- The current statistic at a fixed physical incidence is measurable
on the actual rooted report. An undefined endpoint contributes zero. -/
theorem measurable_reportedPolynomialCurrent_at
    (forward : RootedGraphReport d → State d → Bool)
    (hf : ∀ a, Measurable (fun g => forward g a)) (i : Fin d) (N : ℕ)
    (coeff : ℕ → ℝ) (a : PhysicalDart d) :
    Measurable (fun g => ((reportedCurrentEndpoint g a).map
      (reportedPolynomialCurrent g (forward g) i N coeff a)).getD 0) := by
  apply measurable_mapCurrentEndpoint
  intro q
  exact (measurable_rootedGroundedPotential _ (measurable_reportedPolynomialPotential forward hf i N coeff) q).sub
    (measurable_rootedGroundedPotential _ (measurable_reportedPolynomialPotential forward hf i N coeff) a)


/-- In the physical law the signs are part of the graph readout, so
the rooted polynomial current uses only the report sigma field. -/
theorem measurable_reportedPhysicalPolynomialCurrent_at
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (a : PhysicalDart d) :
    Measurable (fun g : RootedGraphReport d => ((reportedCurrentEndpoint g a).map
      (reportedPolynomialCurrent g (fun q => (g q).2.2.2.1) i N coeff a)).getD 0) :=
  measurable_reportedPolynomialCurrent_at _
    (fun q => (measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp
      (measurable_pi_apply q)) i N coeff a

end LorentzMirror.Homogenization
