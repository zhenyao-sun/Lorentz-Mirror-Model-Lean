import LorentzMirror.Homogenization.RootedRouteObservation
import LorentzMirror.Homogenization.RootedEnergy

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

local instance currentStencilReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance currentStencilDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance currentStencilOptionalDartSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance currentStencilReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

/-- Each active half-port at the retained core contributes one incidence
to the grounded operator. Opposite ends of a loop count separately. -/
noncomputable def reportedActiveCorePorts (g : RootedGraphReport d) (x : Site d) : Finset (Port d) :=
  Finset.univ.filter fun p => x ∈ reportedCore g ∧ (g (x,p)).2.2.1 = true

/-- The far end of the physical first-return route starting at the
specified incidence. Undefined routes do not contribute. -/
noncomputable def reportedCurrentEndpoint (g : RootedGraphReport d) (a : PhysicalDart d) :
    Option (PhysicalDart d) :=
  (namedReturn (reportedMatching g) (reportedCuts g) (reportedCore g) a).map Prod.snd

theorem measurable_reportedCurrentEndpoint (a : PhysicalDart d) :
    Measurable (fun g : RootedGraphReport d => reportedCurrentEndpoint g a) := by
  exact (measurable_of_countable (Option.map Prod.snd)).comp
    (measurable_namedReturn measurable_reportedMatching measurable_reportedCuts
      measurableSet_reportedCore measurable_const)

noncomputable def rootedDartPosition (a : PhysicalDart d) : Space d :=
  a.elim (fun q => realSite q.1) bondMidpoint

def rootedGroundedPotential (u : Site d → ℝ) (a : PhysicalDart d) : ℝ :=
  a.elim (fun q => u q.1) (fun _ => 0)

/-- The terminal-zero Laplacian on actual named incidence routes. It
uses the same endpoints for the incoming and outgoing orientations. -/
noncomputable def reportedGroundedOperator (g : RootedGraphReport d) (u : Site d → ℝ)
    (x : Site d) : ℝ :=
  ∑ p ∈ reportedActiveCorePorts g x,
    ((reportedCurrentEndpoint g (.inl (x,p))).map
      (fun y => u x - rootedGroundedPotential u y)).getD 0

/-- The signed coordinate force from the actual physical incidences.
For a terminal endpoint the displacement is measured to its bond
midpoint. A reversed incidence contributes the opposite force. -/
noncomputable def reportedCoordinateForce (g : RootedGraphReport d) (forward : State d → Bool)
    (i : Fin d) (x : Site d) : ℝ :=
  ∑ p ∈ reportedActiveCorePorts g x,
    ((reportedCurrentEndpoint g (.inl (x,p))).map (fun y =>
      let displacement := (rootedDartPosition y) i - (realSite x) i
      if forward (x,p) then displacement else -displacement)).getD 0

theorem reportedGroundedOperator_neg (g : RootedGraphReport d) (u : Site d → ℝ) :
    reportedGroundedOperator g (-u) = -reportedGroundedOperator g u := by
  funext x
  simp only [reportedGroundedOperator, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  cases h : reportedCurrentEndpoint g (.inl (x,p)) with
  | none => simp [h]
  | some a =>
    cases a <;> simp [h,rootedGroundedPotential] <;> ring

theorem reportedCoordinateForce_reverse (g : RootedGraphReport d) (forward : State d → Bool)
    (i : Fin d) :
    reportedCoordinateForce g (fun q => !forward q) i = -reportedCoordinateForce g forward i := by
  funext x
  simp only [reportedCoordinateForce, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  cases h : reportedCurrentEndpoint g (.inl (x,p)) <;> cases hs : forward (x,p) <;> simp [h,hs]

/-- A polynomial window of the coordinate current is assembled directly
from the named infinite physical graph and the chosen heat coefficients. -/
noncomputable def reportedPolynomialPotential (g : RootedGraphReport d) (forward : State d → Bool)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (x : Site d) : ℝ :=
  ∑ k ∈ Finset.range N, coeff k *
    (((reportedGroundedOperator g)^[k] (reportedCoordinateForce g forward i)) x)

noncomputable def reportedPolynomialCurrent (g : RootedGraphReport d) (forward : State d → Bool)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (tail head : PhysicalDart d) : ℝ :=
  rootedGroundedPotential (reportedPolynomialPotential g forward i N coeff) head -
    rootedGroundedPotential (reportedPolynomialPotential g forward i N coeff) tail

theorem reportedPolynomialPotential_reverse (g : RootedGraphReport d) (forward : State d → Bool)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    reportedPolynomialPotential g (fun q => !forward q) i N coeff =
      -reportedPolynomialPotential g forward i N coeff := by
  have hn (k : ℕ) : ((reportedGroundedOperator g)^[k]
      (reportedCoordinateForce g (fun q => !forward q) i)) =
        -((reportedGroundedOperator g)^[k] (reportedCoordinateForce g forward i)) := by
    induction k with
    | zero => exact reportedCoordinateForce_reverse g forward i
    | succ k ih =>
      simp only [Function.iterate_succ_apply',ih,reportedGroundedOperator_neg]
  funext x
  simp only [reportedPolynomialPotential,Pi.neg_apply,hn,mul_neg,Finset.sum_neg_distrib]

/-- Evaluating the polynomial current in the reversed arrow direction
cancels the sign change of its potential. -/
theorem reportedPolynomialCurrent_reverse (g : RootedGraphReport d) (forward : State d → Bool)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (tail head : PhysicalDart d) :
    reportedPolynomialCurrent g (fun q => !forward q) i N coeff head tail =
      reportedPolynomialCurrent g forward i N coeff tail head := by
  unfold reportedPolynomialCurrent
  rw [reportedPolynomialPotential_reverse]
  cases tail <;> cases head <;> simp [rootedGroundedPotential] <;> ring

end LorentzMirror.Homogenization
