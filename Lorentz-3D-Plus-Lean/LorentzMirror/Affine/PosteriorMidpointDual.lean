import LorentzMirror.Affine.MidpointCellDual
import LorentzMirror.Affine.SelectedJumpLabels
import LorentzMirror.Escape.Retention.SubdividedPosterior

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Retention.ArrowGraph

variable {I E : Type*} (G : ArrowGraph I E)

/-- For grounded energies all boundary potentials vanish. This network
keeps every arrow label and every occupied interior site. -/
def groundedNetwork : Moments.DirectedNetwork I Unit E where
  tail e := (G.tail e).elim (.inr ()) Sum.inl
  head e := (G.head e).elim (.inr ()) Sum.inl

theorem groundedNetwork_subdivided_energy [Fintype I] [Fintype E] [DecidableEq I]
    (u : I ⊕ E → ℝ) : G.groundedNetwork.subdivide.energy u = G.subdivided.edgeEnergy u := by
  change (∑ e : E ⊕ E, _) = ∑ e : E ⊕ E, _
  apply Finset.sum_congr rfl
  intro a _
  cases a with
  | inl a =>
    cases h : G.tail a <;>
      simp [Moments.DirectedNetwork.gradient, Moments.DirectedNetwork.subdivide,
        Moments.DirectedNetwork.oldVertex, Moments.DirectedNetwork.midpointVertex,
        Moments.DirectedNetwork.zeroExtend, groundedNetwork, grounded, h, sub_sq] <;> ring
  | inr a =>
    cases h : G.head a <;>
      simp [Moments.DirectedNetwork.gradient, Moments.DirectedNetwork.subdivide,
        Moments.DirectedNetwork.oldVertex, Moments.DirectedNetwork.midpointVertex,
        Moments.DirectedNetwork.zeroExtend, groundedNetwork, grounded, h, sub_sq] <;> ring

end LorentzMirror.Retention.ArrowGraph

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank

local notation "H" => ArrowGraph.supportGraph (ArrowGraph.ReportCompression.graph
  (BoxOrientation.physicalCompression (V.exposureBoxOrientation ω s) flags (V.exposureKnown ω core)
    (V.exposure_feasible ω s core flags hblank)))

include hcore in
/-- A reported occupied site has at most one outgoing label per
physical port. Subdivision therefore uses a bounded degree constant
independent of the volume and the report. -/
theorem exposure_groundedNetwork_outDegree_le (x : (C).graph.OccupiedSite) :
    (C).graph.supportGraph.groundedNetwork.outDegree x ≤ (2 * d : ℕ) := by
  let G := (C).graph.supportGraph
  let e := V.exposureJumpLabelEquiv ω s core flags hblank hcore
  have hport (a : G.ExitArrow x) :
      ∃ y : V.PortAt, ((e a.val).val.val.val) = .inl y ∧ y.1.val = x.val := by
    have ht := V.exposureJumpLabel_tail_site ω s core flags hblank hcore a.val
    rw [(C).graph.support_tail_iff a.val x |>.mp a.property] at ht
    change V.vertexSite (V.endpoint (e a.val).val.val.val) = some x.val at ht
    cases hd : (e a.val).val.val.val with
    | inl y =>
      refine ⟨y,rfl,Option.some.inj ?_⟩
      simpa [CutVolume.tail, CutVolume.vertexSite, CutVolume.endpoint,hd] using ht
    | inr t =>
      simp [CutVolume.tail, CutVolume.vertexSite, CutVolume.endpoint,hd] at ht
  choose y hy hs using hport
  have hinj : Function.Injective (fun a : G.ExitArrow x => (y a).2) := by
    intro a b h
    have he : y a = y b := Prod.ext (Subtype.ext ((hs a).trans (hs b).symm)) h
    apply Subtype.ext
    apply e.injective
    exact Subtype.ext (Subtype.ext (Subtype.ext ((hy a).trans ((congrArg Sum.inl he).trans (hy b).symm))))
  have hc := Fintype.card_le_of_injective _ hinj
  have hp : Fintype.card (Port d) = 2 * d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
  have hdeg : G.groundedNetwork.outDegree x = (Fintype.card (G.ExitArrow x) : ℝ) := by
    rw [DirectedNetwork.outDegree, DirectedNetwork.outFlux, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    have he : G.groundedNetwork.tail a = .inl x ↔ G.tail a = some x := by
      cases h : G.tail a <;> simp [ArrowGraph.groundedNetwork,h]
    by_cases hh : G.tail a = some x
    · simp [hh,he.mpr hh]
    · simp [hh,he.not.mpr hh]
  rw [hdeg, ← hp]
  exact_mod_cast hc

/-- Apply the selected-midpoint dual estimate to the exact reported
endpoint weights. The cell comparison is evaluated on the supported
reported network and uses the same edge normalization. -/
theorem fair_selectedMass_le_midpointDual (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (V.exposureKnown ω core)
        (V.exposure_feasible ω s core flags hblank))) ≠ 0)
    (region : Finset (Site d)) {Q : Type*}
    (cell : (C).graph.OccupiedSite → Q) (mean : ((C).graph.OccupiedSite → ℝ) → Q → ℝ)
    (D A M : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hdegree : ∀ x, (C).graph.supportGraph.groundedNetwork.outDegree x ≤ D)
    (hresidual : ∀ u, ∑ x, (u x - mean u (cell x))^2 ≤
      A * (C).graph.supportGraph.groundedNetwork.energy u)
    (hmean : ∀ u q, (mean u q)^2 ≤ M * (C).graph.supportGraph.groundedNetwork.energy u) :
    let w (e : (C).Label) : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
    (∑ X : (H).AcyclicAssignments, ((B).fairSupportAtom flags (V.exposureKnown ω core)
      (V.exposure_feasible ω s core flags hblank) p X).toReal *
      ∑ z, ((H).terminalPathMass X.val X.property id w z)^2) ≤
      4 * ((2 + 8 * D * A) * (∑ i, (w i)^2) + 8 * M * (∑ i, w i)^2) := by
  dsimp only
  let G := (C).graph.supportGraph
  let w (e : (C).Label) : ℝ := selectedEndMultiplicity V ω s core flags hblank hcore region e
  let K := (2 + 8 * D * A) * (∑ i, (w i)^2) + 8 * M * (∑ i, w i)^2
  have hw (e : (C).Label) : 0 ≤ w e := Nat.cast_nonneg _
  have hK : 0 ≤ K :=
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  apply (B).fairSupport_pathMass_sq_le_subdivided_dual flags (V.exposureKnown ω core)
    (V.exposure_feasible ω s core flags hblank) p hpos (Function.Embedding.refl _) w K hw _ hK
  intro u
  change (∑ i, w i * u (.inr i))^2 ≤ K * G.subdivided.edgeEnergy u
  calc
    _ ≤ K * G.groundedNetwork.subdivide.energy u :=
      G.groundedNetwork.selected_midpoint_dual_of_cells (Function.Embedding.refl _) w hw
        cell mean D A M hD hA hM hdegree hresidual hmean u
    _ = _ := congrArg (K * ·) (G.groundedNetwork_subdivided_energy u)

end LorentzMirror.Affine.Raw
