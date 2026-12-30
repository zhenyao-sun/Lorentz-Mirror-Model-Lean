import LorentzMirror.Escape.Retention.ClippedPhysicalCircuit
import LorentzMirror.Escape.Retention.ClippedProbeSpacingScale
import LorentzMirror.Escape.Retention.ProbeStartingPlane

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory Filter ClippedProbeScale
open scoped Classical BigOperators ENNReal Topology

variable {I : Type*} [Fintype I] {d k B : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

private abbrev planeDirection (frame : Fin k ⊕ Bool ≃ Fin d) : Port d :=
  (frame (.inr true),true)

private abbrev planeSideDirection (frame : Fin k ⊕ Bool ≃ Fin d) : Port d :=
  (frame (.inr false),true)

/-- Row starts are shifted one longitudinal unit so that the sampled
bonds are precisely the incoming bonds of the specified plane. -/
def incomingPlaneRow (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (v : Fin B) :
    {x : Site d // x (frame (.inr true)) = origin (frame (.inr true))-1} := by
  refine ⟨origin - (planeDirection frame).displacement +
    (v.val : ℤ) • (planeSideDirection frame).displacement,?_⟩
  have hne : frame (.inr true) ≠ frame (.inr false) := by
    intro h
    have := frame.injective h
    simp at this
  simp [Port.displacement,hne,planeDirection,planeSideDirection]

noncomputable def incomingPlaneRows (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (B : ℕ) :
    Finset {x : Site d // x (frame (.inr true)) = origin (frame (.inr true))-1} :=
  Finset.univ.image (incomingPlaneRow (B := B) frame origin)

theorem incomingPlaneRows_card_le (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (B : ℕ) :
    (incomingPlaneRows frame origin B).card ≤ B := by
  unfold incomingPlaneRows
  exact Finset.card_image_le.trans_eq (by simp)

theorem reversedLineBond_planeStart (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d)
    (u : Fin B × Fin B) :
    reverseState (lineBond (incomingPlaneRow frame origin u.2).val (planeDirection frame) u.1.val) =
      (probePlaneStart frame origin u,(planeDirection frame).opposite) := by
  apply Prod.ext
  · funext i
    have heq : (origin - (planeDirection frame).displacement +
        (u.2.val : ℤ) • (planeSideDirection frame).displacement +
        (u.1.val : ℤ) • (planeDirection frame).displacement +
        (planeDirection frame).displacement) i = (probePlaneStart frame origin u) i := by
      rcases hx : frame.symm i with a | b
      · have hne (s : Bool) : i ≠ frame (Sum.inr s) := by
          intro hh
          rw [hh,frame.symm_apply_apply] at hx
          cases hx
        simp [probePlaneStart,probePlaneFrame,hx,Port.displacement,hne,planeDirection,planeSideDirection]
      · have hi : frame (.inr b) = i := by rw [← hx,frame.apply_symm_apply]
        subst i
        cases b <;> simp [probePlaneStart,probePlaneFrame,Port.displacement,planeDirection,
          planeSideDirection] <;> ring
    exact heq
  · rfl

/-- Every inactive incoming bond of the prescribed physical plane
injects into the actual frozen circuit set of the clipped exterior. -/
theorem incomingPlaneInactive_card_le_circuit (ω : Environment d) (ambient : Set (Site d))
    {kept : Set (PhysicalBond d)} (hf : kept.Finite)
    (hkept : ∀ s, physicalBond s ∈ kept → s.1 ∈ ambient)
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (start : Fin B × Fin B → BoundaryLabel width)
    (hstart : ∀ u, boundaryPhysicalState lower positive (start u) =
      (probePlaneStart frame origin u,(planeDirection frame).opposite)) :
    let rows := incomingPlaneRows frame origin B
    let misses (x : {x : Site d // x (frame (.inr true)) = origin (frame (.inr true))-1}) :=
      (Finset.range B).filter fun t => ¬Active ω kept (lineBond x.val (planeDirection frame) t)
    (rows.biUnion fun x => (misses x).image (fun t => lineBond x.val (planeDirection frame) t)).card ≤
      (planeCircuitSites (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks
        (fun a => clippedSite (lower a.1) (positive a.1) a.2) ω start).card := by
  intro rows misses
  let circuits := planeCircuitSites (fromPhysicalExterior lower positive ω ambient hg).exteriorLinks
    (fun a => clippedSite (lower a.1) (positive a.1) a.2) ω start
  let outgoing (u : Fin B × Fin B) := lineBond (incomingPlaneRow frame origin u.2).val (planeDirection frame) u.1.val
  have hsub :
      (rows.biUnion fun x => (misses x).image (fun t => lineBond x.val (planeDirection frame) t)) ⊆
        circuits.image outgoing := by
    intro w hw
    obtain ⟨row,hrow,hw'⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨t,ht,htw⟩ := Finset.mem_image.mp hw'
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hrow
    obtain ⟨htB,htI⟩ := Finset.mem_filter.mp ht
    let u : Fin B × Fin B := (⟨t,Finset.mem_range.mp htB⟩,v)
    have hu : outgoing u = w := by dsimp [outgoing,u]; rw [hv,htw]
    have hreverse : boundaryPhysicalState lower positive (start u) = reverseState w := by
      rw [hstart,← hu]
      exact (reversedLineBond_planeStart frame origin u).symm
    have hm : u ∈ circuits := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,inactive_implies_frozenCircuit hs hg ω ambient hf hkept (start u) ?_⟩
      rw [hreverse,active_reverseState,← htw]
      exact htI
    exact Finset.mem_image.mpr ⟨u,hm,hu⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- When the physical incoming plane has too many incomplete rows,
its original mass outside the actual clipped circuit-defect event
is at most the local spacing exception. -/
theorem incomingPlane_incomplete_without_clippedDefect_eventually
    (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (ambient : Set (Site d))
    {kept : Set (PhysicalBond d)} (hf : kept.Finite)
    (hkept : ∀ s, physicalBond s ∈ kept → s.1 ∈ ambient)
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) :
    ∀ᶠ p in 𝓝[>] 0, ∀ start : Fin (box p) × Fin (box p) → BoundaryLabel width,
      (∀ u, boundaryPhysicalState lower positive (start u) =
        (probePlaneStart frame origin u,(planeDirection frame).opposite)) →
      let B := box p
      let rows := incomingPlaneRows frame origin B
      let missing (η : Site d → Bool × Matching d) (x : {x : Site d // x (frame (.inr true)) =
          origin (frame (.inr true))-1}) :=
        (Finset.range B).filter fun t => ¬Active (fun z => (η z).2) kept
          (lineBond x.val (planeDirection frame) t)
      markedEnvironmentLaw d p {η |
        spacingZeta p*(B:ℝ) < ((rows.filter fun x => (missing η x).Nonempty).card:ℝ) ∧
        ¬planeProbeDefect (fromPhysicalExterior lower positive (fun z => (η z).2) ambient hg).exteriorLinks
          (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start (p^(1/5:ℝ))} ≤
        ENNReal.ofReal (Real.exp (-p*(B:ℝ)/16)) := by
  filter_upwards [physicalSpacing_without_defect_eventually] with p hp
  intro start hstart B rows missing
  refine (measure_mono (t := {η |
    spacingZeta p*(B:ℝ) < ((rows.filter fun x => (missing η x).Nonempty).card:ℝ) ∧
    ((rows.biUnion fun x => (missing η x).image
      (fun t => lineBond x.val (planeDirection frame) t)).card:ℝ) < p^(1/5:ℝ)*(B:ℝ)^2}) ?_).trans
    (hp d kept hf (frame (.inr true)) (origin (frame (.inr true))-1) rows
      (incomingPlaneRows_card_le frame origin B))
  rintro η ⟨hI,hD⟩
  have hcard := incomingPlaneInactive_card_le_circuit (fun z => (η z).2)
    ambient hf hkept hs hg frame origin start hstart
  have hh : ((rows.biUnion fun x => (missing η x).image
      (fun t => lineBond x.val (planeDirection frame) t)).card:ℝ) ≤
      ((planeCircuitSites (fromPhysicalExterior lower positive (fun z => (η z).2) ambient hg).exteriorLinks
        (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start).card:ℝ) := by
    exact_mod_cast hcard
  exact ⟨hI,hh.trans_lt (lt_of_not_ge hD)⟩

/-- Original-mass comparison for the full physical row test,
including its outgoing port at the far end. -/
theorem fullPlane_incomplete_without_clippedDefect_eventually
    (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (ambient : Set (Site d))
    {kept : Set (PhysicalBond d)} (hf : kept.Finite)
    (hkept : ∀ s, physicalBond s ∈ kept → s.1 ∈ ambient)
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) :
    ∀ᶠ p in 𝓝[>] 0, ∀ start : Fin (box p) × Fin (box p) → BoundaryLabel width,
      (∀ u, boundaryPhysicalState lower positive (start u) =
        (probePlaneStart frame origin u,(planeDirection frame).opposite)) →
      let B := box p
      let rows := incomingPlaneRows frame origin B
      let missing (N : ℕ) (η : Site d → Bool × Matching d) (x : {x : Site d // x (frame (.inr true)) =
          origin (frame (.inr true))-1}) :=
        (Finset.range N).filter fun t => ¬Active (fun z => (η z).2) kept
          (lineBond x.val (planeDirection frame) t)
      markedEnvironmentLaw d p {η |
        spacingZeta p*(B:ℝ) < ((rows.filter fun x => (missing (B+1) η x).Nonempty).card:ℝ) ∧
        ¬planeProbeDefect (fromPhysicalExterior lower positive (fun z => (η z).2) ambient hg).exteriorLinks
          (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start (p^(1/5:ℝ))} ≤
        ENNReal.ofReal (Real.exp (-p*(B:ℝ)/16)) := by
  filter_upwards [physicalFullLineSpacing_without_incomingDefect_eventually] with p hp
  intro start hstart B rows missing
  refine (measure_mono (t := {η |
    spacingZeta p*(B:ℝ) < ((rows.filter fun x => (missing (B+1) η x).Nonempty).card:ℝ) ∧
    ((rows.biUnion fun x => (missing B η x).image
      (fun t => lineBond x.val (planeDirection frame) t)).card:ℝ) < p^(1/5:ℝ)*(B:ℝ)^2}) ?_).trans
    (hp d kept hf (frame (.inr true)) (origin (frame (.inr true))-1) rows
      (incomingPlaneRows_card_le frame origin B))
  rintro η ⟨hI,hD⟩
  have hcard := incomingPlaneInactive_card_le_circuit (fun z => (η z).2)
    ambient hf hkept hs hg frame origin start hstart
  have hh : ((rows.biUnion fun x => (missing B η x).image
      (fun t => lineBond x.val (planeDirection frame) t)).card:ℝ) ≤
      ((planeCircuitSites (fromPhysicalExterior lower positive (fun z => (η z).2) ambient hg).exteriorLinks
        (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start).card:ℝ) := by
    exact_mod_cast hcard
  exact ⟨hI,hh.trans_lt (lt_of_not_ge hD)⟩


/-- A failed full physical plane either has the local spacing
certificate or creates the actual fixed-exterior circuit defect.
All choices may be made after observing the physical matching field. -/
theorem fullPlane_incomplete_spacing_or_clippedDefect {p : ℝ}
    (hp : 0 < p) (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) (ambient : Set (Site d))
    {kept : Set (PhysicalBond d)} (hf : kept.Finite)
    (hkept : ∀ s, physicalBond s ∈ kept → s.1 ∈ ambient)
    (hs : ∀ j i, positive j i = true)
    (hg : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (start : Fin (box p) × Fin (box p) → BoundaryLabel width)
    (hstart : ∀ u, boundaryPhysicalState lower positive (start u) =
      (probePlaneStart frame origin u,(planeDirection frame).opposite))
    (η : Site d → Bool × Matching d)
    (hblank : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hr : spacingRadius p ≤ box p)
    (hdens : p^(1/5:ℝ)*(box p:ℝ)^2+(box p:ℝ) ≤
       ((spacingQuota p:ℕ):ℝ)*((spacingRadius p:ℕ):ℝ)) :
    let B := box p
    let rows := incomingPlaneRows frame origin B
    let missing (N : ℕ) (x : {x : Site d // x (frame (.inr true)) = origin (frame (.inr true))-1}) :=
      (Finset.range N).filter fun t => ¬Active (fun z => (η z).2) kept
        (lineBond x.val (planeDirection frame) t)
    spacingZeta p*(B:ℝ) < ((rows.filter fun x => (missing (B+1) x).Nonempty).card:ℝ) →
    η ∈ fullPlaneSpacingFailure p (frame (.inr true)) (origin (frame (.inr true))-1) rows ∨
      planeProbeDefect (fromPhysicalExterior lower positive (fun z => (η z).2) ambient hg).exteriorLinks
        (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start (p^(1/5:ℝ)) := by
  classical
  intro B rows missing hbad
  let seen (N : ℕ) := rows.biUnion fun x =>
    (missing N x).image (fun t => lineBond x.val (planeDirection frame) t)
  have hrows : rows.card ≤ B := incomingPlaneRows_card_le frame origin B
  have hcount : (seen (B+1)).card ≤ (seen B).card+B := by
    let extra := rows.image fun x => lineBond x.val (planeDirection frame) B
    have hsub : seen (B+1) ⊆ seen B ∪ extra := by
      intro s hs
      obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨t,htmem,heq⟩ := Finset.mem_image.mp ht
      subst s
      obtain ⟨ht',hact⟩ := Finset.mem_filter.mp htmem
      have hi := Finset.mem_range.mp ht'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | rfl
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
          ⟨x,hx,Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he,hact⟩,rfl⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans hrows) _))
  have hquota : 2*spacingQuota p ≤ (rows.filter fun x => (missing (B+1) x).Nonempty).card := by
    have ha := Nat.floor_le (show 0 ≤ spacingZeta p*(B:ℝ)/2 by unfold spacingZeta; positivity)
    have hh : (2:ℝ)*spacingQuota p ≤ ((rows.filter fun x => (missing (B+1) x).Nonempty).card:ℝ) := by
      change (spacingQuota p:ℝ) ≤ spacingZeta p*(B:ℝ)/2 at ha
      linarith only [ha,hbad]
    exact_mod_cast hh
  have hc := physicalPlane_incomplete_density η kept hf (frame (.inr true)) (origin (frame (.inr true))-1)
    rows (B+1) (spacingRadius p) (spacingQuota p) (hr.trans (Nat.le_succ _)) hblank hquota
  rcases hc with hspacing | hmiss
  · exact Or.inl hspacing
  · apply Or.inr
    have he := incomingPlaneInactive_card_le_circuit (fun x => (η x).2) ambient hf hkept hs hg frame origin start hstart
    have h₁ : ((seen (B+1)).card:ℝ) ≤ (seen B).card+B := by exact_mod_cast hcount
    have h₂ : (spacingQuota p:ℝ)*(spacingRadius p:ℝ) ≤ (seen (B+1)).card := by exact_mod_cast hmiss
    have h₃ : ((seen B).card:ℝ) ≤
        ((planeCircuitSites (fromPhysicalExterior lower positive (fun z => (η z).2) ambient hg).exteriorLinks
          (fun a => clippedSite (lower a.1) (positive a.1) a.2) (fun z => (η z).2) start).card:ℝ) := by
      exact_mod_cast he
    unfold planeProbeDefect
    change p^(1/5:ℝ)*(B:ℝ)^2 ≤ _
    linarith only [hdens,h₁,h₂,h₃]

end LorentzMirror.Retention.ClippedUnionExterior
