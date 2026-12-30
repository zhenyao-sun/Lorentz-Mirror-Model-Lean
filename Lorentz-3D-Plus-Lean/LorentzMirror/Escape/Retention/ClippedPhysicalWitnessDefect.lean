import LorentzMirror.Escape.Retention.ClippedTriplePhysicalBatch
import LorentzMirror.Escape.Retention.ClippedProbeUnconditionalDefects
import LorentzMirror.Escape.Retention.ClippedProbeScaleBound
import LorentzMirror.Escape.Retention.ClippedProbeAvailabilityScale
import LorentzMirror.Escape.Retention.PhysicalSliceWitnessDefect

namespace LorentzMirror.Retention.ClippedUnionExterior

open Filter MeasureTheory LorentzMirror.Moments.CutVolume ClippedProbeScale
open scoped Classical Topology ENNReal

variable {n : ℕ} {I : Type} [Fintype I] [Nonempty I]

variable (ambientLo origin : Site (n+3)) (ambientWidth : ℕ) (cell : I → Site (n+3))
variable (p : ℝ) [NeZero (box p)] {κ : ℝ}

local notation "Wclip" => (fun j => clippedTripleWidth ambientLo origin ambientWidth (box p) (cell j))
local notation "Lclip" => (fun j => clippedTripleLower ambientLo origin (box p) (cell j))
local notation "Pchart" => (fun (_ : I) (_ : Fin (n+3)) => true)
local notation "ambient" => cellSites ambientLo ambientWidth
local notation "corner" => (fun j i => origin i+(box p:ℤ)*cell j i)

variable (row : I → CellLine (n+3) (box p)) (axis : I → Fin (n+3))
variable (haxis : ∀ j, (row j).axis ≠ axis j)

private noncomputable def frames (j : I) : Fin (n+1) ⊕ Bool ≃ Fin (n+3) :=
  (witnessPlaneFrame (row j).axis (axis j) (haxis j)).val

private noncomputable def offsets (j : I) : Site (n+3) :=
  physicalSlicePlaneOrigin (corner j) (frames p row axis haxis j) (row j)

/-- The starting site and velocity of the specified physical test do
not depend on the matching field or on the chosen exterior arms. -/
noncomputable def clippedWitnessStart (hc : ∀ j, cellSites (corner j) (box p) ⊆ ambient)
    (j : I) (u : Fin (box p) × Fin (box p)) : FlightVelocity Wclip :=
  (⟨j,(triple_central_cell_subset ambientLo origin ambientWidth (box p) cell hc j
    (physicalSlicePlaneStart_mem_cell (corner j) (frames p row axis haxis j) (row j) u)).choose⟩,
    ((frames p row axis haxis j) (.inr true),true))

theorem clippedWitnessStart_site (hc : ∀ j, cellSites (corner j) (box p) ⊆ ambient)
    (j : I) (u : Fin (box p) × Fin (box p)) :
    batchPhysical (lower := Lclip) (positive := Pchart)
        (clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc j u).1 =
      probePlaneStart (frames p row axis haxis j) (offsets origin cell p row axis haxis j) u :=
  (triple_central_cell_subset ambientLo origin ambientWidth (box p) cell hc j
    (physicalSlicePlaneStart_mem_cell (corner j) (frames p row axis haxis j) (row j) u)).choose_spec

/-- On a prescribed batch of actual clipped boxes, adequate surviving
exterior arms and unflagged physical slice failures imply the actual
fixed-plane simultaneous defect event. -/
theorem witnessDefect_of_unflaggedPhysicalSlices
    (hp : 0 < p) (hc : ∀ j, cellSites (corner j) (box p) ⊆ ambient)
    (η : Site (n+3) → Bool × Matching (n+3))
    (hblank : ∀ x, (η x).1 = false → (η x).2 = Matching.straight (n+3))
    (hg : Function.Injective (batchPhysical (width := Wclip) (lower := Lclip) (positive := Pchart)))
    (hr : spacingRadius p ≤ (box p))
    (hdens : p^(1/5:ℝ)*(box p:ℝ)^2+(box p:ℝ) ≤
       ((spacingQuota p:ℕ):ℝ)*((spacingRadius p:ℕ):ℝ))
    (hfail : ∀ j, expansionSliceQuota p <
      (Finset.univ.filter fun k : Fin (box p) =>
        CellLine.atOffset (axis j) (Function.update (row j).base (row j).axis k) ∉
          (⟨ambient,fun _ => false⟩ : LorentzMirror.Moments.CutVolume (n+3)).actualCompleteLines
            (corner j) (hc j) (fun x => (η x).2)).card)
    (hquiet : ∀ j, η ∉ fullPlaneSpacingFailure p ((frames p row axis haxis j) (.inr true))
      ((offsets origin cell p row axis haxis j) ((frames p row axis haxis j) (.inr true))-1) (incomingPlaneRows (frames p row axis haxis j) (offsets origin cell p row axis haxis j) (box p))) :
    let ω := fun x => (η x).2
    let report := fromPhysicalExterior Lclip Pchart ω (ambient : Set (Site (n+3))) hg
    ∀ arms : report.exteriorLinks.UnionArmedRows,
      (∀ j, κ*(box p:ℝ)^(n+3-1)/((box p:ℝ)*p) ≤ (arms.rows j).card) →
      ∃ geom : report.BatchGeometry (n+1) p κ,
        geom.start = clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc ∧
        report.allBatchDefects geom (p^(1/5:ℝ)) ω := by
  intro ω report arms harm
  let start := clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc
  let geo := actualTripleBatchGeometry ambientLo origin ambientWidth (box p) cell ω (NeZero.pos (box p)) rfl hc hg
    (frames p row axis haxis) (offsets origin cell p row axis haxis) (fun j u => physicalSlicePlaneStart_mem_cell (corner j) (frames p row axis haxis j) (row j) u) arms harm
  have hstart : geo.start = start := by
    funext j u
    apply Prod.ext
    · exact hg ((geo.site j u).trans (clippedWitnessStart_site ambientLo origin ambientWidth
        cell p row axis haxis hc j u).symm)
    · rw [geo.port]
      simp [geo,actualTripleBatchGeometry,start,clippedWitnessStart]
  refine ⟨geo,hstart,?_⟩
  intro j
  let incoming (u : Fin (box p) × Fin (box p)) : BoundaryLabel Wclip := ((start j u).1,(start j u).2.opposite)
  have hbody (u : Fin (box p) × Fin (box p)) : boundaryPhysicalState Lclip Pchart (incoming u) =
      (probePlaneStart (frames p row axis haxis j) (offsets origin cell p row axis haxis j) u,((frames p row axis haxis j) (.inr true),false)) := by
    apply Prod.ext
    · exact clippedWitnessStart_site ambientLo origin ambientWidth cell p row axis haxis hc j u
    · rfl
  have he := physicalSlice_failure_spacing_or_defect hp
    (⟨ambient,fun _ => false⟩ : LorentzMirror.Moments.CutVolume (n+3)) (corner j) (hc j)
    (row j) (axis j) (haxis j) η hblank (fun _ _ => rfl) hg hr hdens incoming hbody (hfail j)
  simpa only [hstart] using he.resolve_left (hquiet j)

/-- The fixed-box fixed-plane defect is determined by the finite
ambient profile, including its endogenous exterior links. -/
theorem armedWitnessDefect_congr_in_ambient (hc : ∀ j, cellSites (corner j) (box p) ⊆ ambient)
    (hg : Function.Injective (batchPhysical (width := Wclip) (lower := Lclip) (positive := Pchart)))
    (ω ξ : Environment (n+3)) (h : ∀ x ∈ ambient, ω x = ξ x) :
    (∃ geom : (fromPhysicalExterior Lclip Pchart ω (ambient : Set _) hg).BatchGeometry (n+1) p κ,
      geom.start = clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc ∧
      (fromPhysicalExterior Lclip Pchart ω (ambient : Set _) hg).allBatchDefects geom (p^(1/5:ℝ)) ω) ↔
    (∃ geom : (fromPhysicalExterior Lclip Pchart ξ (ambient : Set _) hg).BatchGeometry (n+1) p κ,
      geom.start = clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc ∧
      (fromPhysicalExterior Lclip Pchart ξ (ambient : Set _) hg).allBatchDefects geom (p^(1/5:ℝ)) ξ) := by
  let R := fromPhysicalExterior Lclip Pchart ω (ambient : Set _) hg
  let S := fromPhysicalExterior Lclip Pchart ξ (ambient : Set _) hg
  have hh : R.link = S.link := fromPhysicalExterior_congr Lclip Pchart hg (fun x hx _ => h x hx)
  have hlink (U T : ClippedUnionExterior (width := Wclip) Lclip Pchart) (he : U.link = T.link) :
      U = T := by cases U; cases T; cases he; rfl
  have he : R = S := hlink R S hh
  have hinside (x : Site (n+3))
      (hx : x ∈ clippedUnionInteriorFinset (width := Wclip) Lclip Pchart) : ω x = ξ x := by
    apply h x (triple_union_subset_ambient ambientLo origin ambientWidth (box p) cell ?_)
    change x ∈ ((clippedUnionInteriorFinset (width := Wclip) Lclip Pchart : Finset _) : Set _) at hx
    rwa [clippedUnionInteriorFinset_coe] at hx
  let target (T : ClippedUnionExterior (width := Wclip) Lclip Pchart) (ζ : Environment (n+3)) :=
    ∃ geom : T.BatchGeometry (n+1) p κ,
      geom.start = clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc ∧
      T.allBatchDefects geom (p^(1/5:ℝ)) ζ
  change target R ω ↔ target S ξ
  rw [← he]
  exact exists_congr fun geom => and_congr_right fun _ =>
    R.allBatchDefects_congr_on_interior geom hinside

/-- For deterministic clipped boxes and deterministic plane
specifications, the armed simultaneous defect has the original
marked mass from the actual repeated physical probe. -/
theorem measure_witnessDefects_eventually (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] {I : Type} [Fintype I] [Nonempty I],
      ∀ (ambientLo origin : Site (n+3)) (ambientWidth : ℕ) (cell : I → Site (n+3))
        (row : I → CellLine (n+3) (box p)) (axis : I → Fin (n+3))
        (haxis : ∀ j, (row j).axis ≠ axis j)
        (hc : ∀ j, cellSites (fun i => origin i+(box p:ℤ)*cell j i) (box p) ⊆ cellSites ambientLo ambientWidth)
        (hg : Function.Injective (batchPhysical
          (width := fun j => clippedTripleWidth ambientLo origin ambientWidth (box p) (cell j))
          (lower := fun j => clippedTripleLower ambientLo origin (box p) (cell j))
          (positive := fun (_ : I) (_ : Fin (n+3)) => true))),
      markedEnvironmentLaw (n+3) p {η |
        let ω := fun x => (η x).2
        let report := fromPhysicalExterior
          (fun j => clippedTripleLower ambientLo origin (box p) (cell j))
          (fun (_ : I) (_ : Fin (n+3)) => true) ω
          (cellSites ambientLo ambientWidth : Set (Site (n+3))) hg
        ∃ geom : report.BatchGeometry (n+1) p κ,
          geom.start = clippedWitnessStart ambientLo origin ambientWidth cell p row axis haxis hc ∧
          report.allBatchDefects geom (p^(1/5:ℝ)) ω} ≤
        ENNReal.ofReal (Real.exp (-(Fintype.card I:ℝ)*logDensity p^8)) := by
  filter_upwards [eventually_admissible (d := n+3) (k := n+1) (by omega) (by omega) hκ
      (show (0:ℝ) < 1 by norm_num), combined_record_budget_eventually (n+3),
      logDensity_tendsto.eventually (eventually_ge_atTop (4:ℝ))]
    with p hscale hbudget hH instB I instI instN lo org w cells rows axes hs hc hg
  let start := clippedWitnessStart lo org w cells p rows axes hs hc
  let region := cellSites lo w
  let field (η : Site (n+3) → Bool × Matching (n+3)) : Environment (n+3) := fun x => (η x).2
  let E := {ω |
    let report := fromPhysicalExterior (fun j => clippedTripleLower lo org (box p) (cells j))
      (fun (_ : I) (_ : Fin (n+3)) => true) ω (region : Set _) hg
    ∃ geom : report.BatchGeometry (n+1) p κ,
      geom.start = start ∧ report.allBatchDefects geom (p^(1/5:ℝ)) ω}
  change markedEnvironmentLaw (n+3) p (field ⁻¹' E) ≤ _
  have hf : Measurable field :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)
  refine (Measure.le_map_apply hf.aemeasurable E).trans ?_
  rw [show (markedEnvironmentLaw (n+3) p).map field = environmentLaw (n+3) p
    from markedEnvironmentLaw_map_matching _ _]
  exact measure_armedSimultaneousDefects_le (by omega) hκ hH hscale region hg start
    (fun runs marks spent hr hm ht => hbudget _ _ runs marks spent Fintype.card_pos le_rfl hr hm ht)

end LorentzMirror.Retention.ClippedUnionExterior
