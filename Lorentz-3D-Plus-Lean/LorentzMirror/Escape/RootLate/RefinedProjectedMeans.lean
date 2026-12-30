import LorentzMirror.Escape.RootLate.RefinedBoundaryJump
import LorentzMirror.Escape.RootLate.RetainedDualNormalization
import LorentzMirror.Moments.PhysicalSingleCellGround

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open LorentzMirror.Escape.RootLate
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ b, V.cut b = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "ω" => B.extendField (B.complete A.val J.val)
local notation "FINE" => B.physicalContactCompression flags known hW X.origin width

noncomputable def refinedMean (u : (FINE).graph.OccupiedSite → ℝ) : real → ℝ :=
  X.mean (B.contactMarkedPotential flags known hW X.origin width u)

include hcut
theorem normalized_refined_comparison (b top : ℕ) (roots : Finset (Site d))
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin width x) width)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) →
      K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h)
    (hports : β*(width : ℝ)^(d-1) ≤ K) (expand : X.Expands h)
    (u : (FINE).graph.OccupiedSite → ℝ) :
    let G := tileCurrentLevel (projectionGroundSites b top roots real)
    let U := projectionZeroExtend (X.refinedMean B flags known hW A J u)
    let C := (8 * (100 + 1280*(d : ℝ)^2/α^2)/β) * (M/(width : ℝ)^(d-1))
    (∑ e : G.Edge, (U (G.tail e).val - U (G.head e).val)^2) ≤ C * (FINE).graph.supportGraph.edgeEnergy u := by
  intro G U C
  have hh' : 0 < h := (mul_pos hα (by linarith)).trans_le hh
  let w : V.Interior ω X.core → ℝ := B.contactMarkedPotential flags known hW X.origin width u
  have he := X.physicalProjection_comparison_charge b top roots volume K hK shared outer w
    (X.refinedFaceJumpBudget B hcut flags known hW A J hmark hknown u) hh' expand
  have hn := retainedComparisonCoefficient_le d width M X.maxMarks h α β K hM
    (Nat.cast_nonneg _) hmarks hα hβ hK hh hports (NeZero.pos _)
  have he₀ : 0 ≤ (FINE).graph.supportGraph.edgeEnergy u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine he.trans ?_
  unfold C
  calc
    _ ≤ ((100 + 1280*(d : ℝ)^2/α^2)/β * (M/(width : ℝ)^(d-1))) *
        (8 * (FINE).graph.supportGraph.edgeEnergy u) :=
      mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num) he₀)
    _ = _ := by ring

/-- A physical grid current now tests the actual marked means through
the refined report energy, with the normalized retained-cell constant. -/
theorem refinedMean_current_charge (b top : ℕ) (roots : Finset (Site d))
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin width x) width)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) →
      K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h)
    (hports : β*(width : ℝ)^(d-1) ≤ K) (expand : X.Expands h)
    (mass : real → ℝ) (u : (FINE).graph.OccupiedSite → ℝ) :
    let G := tileCurrentLevel (projectionGroundSites b top roots real)
    let C := (8 * (100 + 1280*(d : ℝ)^2/α^2)/β) * (M/(width : ℝ)^(d-1))
    ∀ flow : G.Edge → ℝ,
      (∀ (x : G.Vertex) (hx : x.val ∈ real), G.divergence flow x = mass ⟨x.val,hx⟩) →
      (∑ x, mass x * X.refinedMean B flags known hW A J u x)^2 ≤
        G.energy flow * (C * (FINE).graph.supportGraph.edgeEnergy u) := by
  intro G C flow hflow
  have hc := X.normalized_refined_comparison B hcut flags known hW A J b top roots hmark hknown
    volume K hK shared outer M h α β hM hmarks hα hβ hh hports expand u
  have ht := projected_current_test b top roots real (X.refinedMean B flags known hW A J u) mass flow hflow
  exact ht.trans (mul_le_mul_of_nonneg_left hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- The mean of one actual retained elementary cell has the explicit
normalized dual bound, uniformly in the enclosing height. -/
theorem refinedMean_single_cell (b n top : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base top root) (hface : axisStep root ghost axis)
    {width : ℕ} [NeZero width] {V : CutVolume (n+3)}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond (n+3)))) (hcut : ∀ b, V.cut b = false)
    {mark : Site (n+3) → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port (n+3) → Option (Port (n+3)))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width
      (physicalTileFrontier b top base {root} top))
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin width x) width)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base {root} top)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base {root} top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) v.1).card)
    (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hports : β*(width : ℝ)^(n+2) ≤ K)
    (expand : X.Expands h) :
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (B.physicalContactCompression flags known hW X.origin width).graph
    let C := (8 * (100 + 1280*((n+3 : ℕ) : ℝ)^2/α^2)/β) * (M/(width : ℝ)^(n+2))
    η < 1 → ∀ (u : G.OccupiedSite → ℝ) (i : ↥(physicalTileFrontier b top base {root} top)),
      (X.refinedMean B flags known hW A J u i)^2 ≤
        (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * (C * G.supportGraph.edgeEnergy u) := by
  intro η G C hη u i
  have hc := X.normalized_refined_comparison B hcut flags known hW A J b top {root} hmark hknown
    volume K hK shared outer M h α β hM hmarks hα hβ hh
    (by simpa only [show n + 3 - 1 = n + 2 by omega] using hports) expand u
  have ht := physicalSingleCellGround_test b n top hb base root ghost axis hroot hface i
    (X.refinedMean B flags known hW A J u) hη
  exact ht.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
