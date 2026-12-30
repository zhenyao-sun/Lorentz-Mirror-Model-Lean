import LorentzMirror.Affine.ConditionalFaceEnergy
import LorentzMirror.Affine.FairSplitPhysicalNorm
import LorentzMirror.Moments.PhysicalCoreCharges
import LorentzMirror.Moments.PhysicalSingleCellGround

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork

theorem groundedEnergy_eq {U E : Type*} [Fintype E]
    (G : ArrowGraph U E) (u : U → ℝ) :
    G.groundedNetwork.energy u = G.edgeEnergy u := by
  unfold DirectedNetwork.energy DirectedNetwork.energyPair ArrowGraph.edgeEnergy
  apply Finset.sum_congr rfl
  intro e _
  cases ht : G.tail e <;> cases hh : G.head e <;>
    simp [ArrowGraph.groundedNetwork, ArrowGraph.grounded, DirectedNetwork.gradient, ht, hh, ← sq] <;> ring

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "known" => V.exposureKnown ω core
local notation "N" => V.directed ω core (V.orientationFromSigns ω core s)

include hcore in
/-- Apply the factor-four bound directly to actual common physical
path pairs, before applying any face-root multiplicity factor. -/
theorem fairProfile_selectedSamePathPairs_le_dual
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (region : Finset (Site d)) (D : ℝ) (hD : 0 ≤ D)
    (hdual : ∀ u : (C).graph.OccupiedSite ⊕ (C).Label → ℝ,
      (∑ e, reportedEndpointWeight (C).graph region e * u (.inr e))^2 ≤
        D * (C).graph.supportGraph.subdivided.edgeEnergy u) :
    (∑ X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known),
      ((B).fairJointAtom flags (known) (W) p X).toReal *
        ((selectedSamePathPairs V (decodedFairEnvironment V ω s core flags hblank X) core region).card : ℝ)) ≤
      4 * D := by
  let w := reportedEndpointWeight (C).graph region
  let G := (C).graph.supportGraph
  let sqMass (Q : G.AcyclicAssignments) :=
    ∑ z, (G.terminalPathMass Q.val Q.property id w z)^2
  have hw (e : (C).Label) : 0 ≤ w e := by
    unfold w reportedEndpointWeight
    split_ifs <;> norm_num
  apply le_trans _ ((B).fairSupport_pathMass_sq_le_subdivided_dual flags (known) (W) p hpos
    (Function.Embedding.refl _) w D hw hdual hD)
  apply (B).fairJoint_average_le_support flags (known) (W) p hpos (g := sqMass)
  intro X
  exact (decodedFair_selectedSamePathPairs_eq_mass V ω s core flags hblank hcore X region).le

include hcore in
/-- The dual test can be verified on the actual physical cell
potentials. Their reference graph and the graph of the posterior
are related by the exact occupied-site and edge correspondences. -/
theorem fairProfile_selectedSamePathPairs_le_cellCharges
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (region : Finset (Site d)) {Q : Type*} (cell : V.Interior ω core → Q)
    (mean : (V.Interior ω core → ℝ) → Q → ℝ)
    (A M L : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : ((selectedFaceJumps (V := V) (ω := ω) (core := core) region).card : ℝ) ≤ L)
    (hres : ∀ u, ∑ x, (u x - mean u (cell x))^2 ≤ A * (N).energy u)
    (hmean : ∀ u q, (mean u q)^2 ≤ M * (N).energy u) :
    (∑ X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known),
      ((B).fairJointAtom flags (known) (W) p X).toReal *
        ((selectedSamePathPairs V (decodedFairEnvironment V ω s core flags hblank X) core region).card : ℝ)) ≤
      4 * ((2 + 8 * (2*d : ℕ) * A) * (2*L) + 8*M*L^2) := by
  let G := (C).graph.supportGraph
  let i := physicalInteriorSupport V ω s core flags hblank hcore
  let w (e : (C).Label) : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
  let D : ℝ := (2*d : ℕ)
  let bound := (2 + 8 * D * A) * (2*L) + 8*M*L^2
  have hw (e : (C).Label) : 0 ≤ w e := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hL' : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  apply fairProfile_selectedSamePathPairs_le_dual V ω s core flags hblank hcore p hpos region bound hbound
  intro u
  let localMean (u : (C).graph.OccupiedSite → ℝ) := mean (u ∘ i)
  have hres' (v : (C).graph.OccupiedSite → ℝ) :
      ∑ x, (v x - localMean v (cell (i.symm x)))^2 ≤ A * G.groundedNetwork.energy v := by
    have he : G.groundedNetwork.energy v = (N).energy (v ∘ i) :=
      (groundedEnergy_eq G v).trans (support_physical_energy V ω s core flags hblank hcore v)
    rw [he]
    refine le_trans ?_ (hres (v ∘ i))
    apply le_of_eq
    exact Finset.sum_equiv i.symm (by simp) (fun x _ => by simp [localMean])
  have hmean' (v : (C).graph.OccupiedSite → ℝ) (q : Q) :
      (localMean v q)^2 ≤ M * G.groundedNetwork.energy v := by
    rw [groundedEnergy_eq, support_physical_energy V ω s core flags hblank hcore]
    exact hmean _ q
  have hweight := funext (reportedEndpointWeight_eq V ω s core flags hblank hcore region)
  change (∑ e, reportedEndpointWeight (C).graph region e * u (.inr e))^2 ≤
    bound * G.subdivided.edgeEnergy u
  rw [hweight]
  have hcell := G.groundedNetwork.selected_midpoint_dual_of_cells
    (Function.Embedding.refl _) w hw (cell ∘ i.symm) localMean D A M hD hA hM
    (exposure_groundedNetwork_outDegree_le V ω s core flags hblank hcore) hres' hmean' u
  have hs : ∑ e, (w e)^2 ≤ 2 * L :=
    (selectedEndMultiplicity_sq_sum_le V ω s core flags hblank hcore region).trans
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  have hsum : ∑ e, w e ≤ L := by
    have h := congrArg (fun n : ℕ => (n : ℝ))
      (selectedEndMultiplicity_sum V ω s core flags hblank hcore region)
    rw [Nat.cast_sum] at h
    exact h.le.trans hL
  have hs' : (∑ e, w e)^2 ≤ L^2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => hw e) hsum 2
  have hc : (2 + 8 * D * A) * (∑ e, (w e)^2) + 8 * M * (∑ e, w e)^2 ≤ bound :=
    add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left hs' (by positivity))
  calc
    _ ≤ ((2 + 8 * D * A) * (∑ e, (w e)^2) + 8 * M * (∑ e, w e)^2) *
        G.groundedNetwork.subdivide.energy u := hcell
    _ ≤ bound * G.groundedNetwork.subdivide.energy u :=
      mul_le_mul_of_nonneg_right hc (G.groundedNetwork.subdivide.energy_nonneg u)
    _ = _ := congrArg (bound * ·) (G.groundedNetwork_subdivided_energy u)

end LorentzMirror.Affine.Raw
