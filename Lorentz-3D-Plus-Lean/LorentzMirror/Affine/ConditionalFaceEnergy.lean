import LorentzMirror.Affine.FairPhysicalRealization
import LorentzMirror.Affine.PosteriorMidpointDual

namespace LorentzMirror.Affine.Raw

open Moments Retention
open scoped Classical BigOperators ENNReal

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "known" => V.exposureKnown ω core

include hcore in
/-- Finite conditional face estimate with the geometric normalization
and the cell residual and mean constants displayed separately. -/
theorem fairProfile_faceCharge_le_cells
    {R : Type*} [DecidableEq R] [Fintype R] {axis : Fin d} {plane : ℤ}
    (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (root : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known) →
      R → FaceRoot V axis plane)
    (hinj : ∀ X, Function.Injective (fun r => (root X r).bond))
    (field : Site d → Bool) (region : Finset (Site d)) (K : ℕ)
    {Q : Type*} (cell : (C).graph.OccupiedSite → Q)
    (mean : ((C).graph.OccupiedSite → ℝ) → Q → ℝ)
    (A M L : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : ((selectedFaceJumps (V := V) (ω := ω) (core := core) region).card : ℝ) ≤ L)
    (hresidual : ∀ u, ∑ x, (u x - mean u (cell x))^2 ≤
      A * (C).graph.supportGraph.groundedNetwork.energy u)
    (hmean : ∀ u q, (mean u q)^2 ≤ M * (C).graph.supportGraph.groundedNetwork.energy u) :
    let coeff := (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 / (Fintype.card R : ℝ)^2
    let charge (X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known)) :=
      ((physicalCrossPairs (ω := decodedFairEnvironment V ω s core flags hblank X)
        (core := core) (root X) field region K).card : ℝ) / (Fintype.card R : ℝ)^2
    (∑ X, ((B).fairJointAtom flags (known) (W) p X).toReal * charge X) ≤
      coeff * (4 * ((2 + 8 * (2 * d : ℕ) * A) * (2 * L) + 8 * M * L^2)) := by
  let G := (C).graph.supportGraph
  let w (e : (C).Label) : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
  let D : ℝ := (2 * d : ℕ)
  let bound := (2 + 8 * D * A) * (2 * L) + 8 * M * L^2
  have hw (e : (C).Label) : 0 ≤ w e := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hL' : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  have hbound : 0 ≤ bound := by
    dsimp [bound]
    positivity
  apply fairProfile_faceCharge_le_midpointDual V ω s core flags hblank hcore p hpos root hinj
    field region K bound hbound
  intro u
  have hweight := funext (reportedEndpointWeight_eq V ω s core flags hblank hcore region)
  change (∑ e, reportedEndpointWeight (C).graph region e * u (.inr e))^2 ≤
    bound * G.subdivided.edgeEnergy u
  rw [hweight]
  have hcell := G.groundedNetwork.selected_midpoint_dual_of_cells
    (Function.Embedding.refl _) w hw cell mean D A M hD hA hM
    (exposure_groundedNetwork_outDegree_le V ω s core flags hblank hcore) hresidual hmean u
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
