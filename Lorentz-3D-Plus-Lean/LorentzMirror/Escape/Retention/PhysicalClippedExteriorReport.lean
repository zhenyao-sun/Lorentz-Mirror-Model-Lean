import LorentzMirror.Escape.Retention.PhysicalBoundaryReturn
import LorentzMirror.Escape.Retention.MarkedLaw
import LorentzMirror.Escape.Retention.ClippedUnionExterior

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable (lower : I → Site d) (positive : I → Fin d → Bool)

abbrev BoundaryLabel (width : I → Fin d → ℕ) := (Σ j, ClippedGrid (width j)) × Port d

def boundaryPhysicalState (a : BoundaryLabel width) : State d :=
  (clippedSite (lower a.1.1) (positive a.1.1) a.1.2,clippedPort (positive a.1.1) a.2)

def clippedUnionPhysicalInterior : Set (Site d) :=
  Set.range (fun a : Σ j, ClippedGrid (width j) => clippedSite (lower a.1) (positive a.1) a.2)

private theorem boundaryPhysicalState_injective
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) :
    Function.Injective (boundaryPhysicalState lower positive : BoundaryLabel width → State d) := by
  intro a b h
  have hsite := hgeom (congrArg Prod.fst h)
  obtain ⟨x,v⟩ := a
  obtain ⟨y,w⟩ := b
  change x = y at hsite
  subst y
  have hv : clippedPort (positive x.1) v = clippedPort (positive x.1) w := congrArg Prod.snd h
  obtain ⟨i,s⟩ := v
  obtain ⟨j,t⟩ := w
  have hax : i = j := congrArg Prod.fst hv
  subst j
  cases s <;> cases t <;> cases hs : positive x.1 i <;> simp_all [clippedPort]

/-- The exact fixed exterior of a finite labeled clipped union.
The continuation ends at the first interior arrival, if it comes
before a terminal exit from the ambient set. Direct links between
adjacent boxes are included as time-one reentries. -/
noncomputable def fromPhysicalExterior (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) :
    ClippedUnionExterior (width := width) lower positive := by
  let admissible (a : BoundaryLabel width) : Prop :=
    ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2)
  let pair (a b : BoundaryLabel width) : Prop := admissible a ∧ admissible b ∧
    PhysicalExteriorPairs ω (clippedUnionPhysicalInterior (width := width) lower positive) ambient
      (boundaryPhysicalState lower positive a) (boundaryPhysicalState lower positive b)
  let link (a : BoundaryLabel width) : Option (BoundaryLabel width) :=
    if ha : ∃ b, pair a b then some ha.choose else none
  have hp (a b : BoundaryLabel width) (h : link a = some b) : pair a b := by
    unfold link at h
    split at h
    · rename_i he
      rw [← Option.some.inj h]
      exact he.choose_spec
    · contradiction
  refine ⟨link,?_,fun h => (hp _ _ h).2.1⟩
  intro a b z ha hb
  have hza := (hp a z ha).2.2.symm
  have hzb := (hp b z hb).2.2.symm
  exact boundaryPhysicalState_injective lower positive hgeom (hza.unique hzb)

theorem fromPhysicalExterior_link_iff (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) (a b : BoundaryLabel width) :
    (fromPhysicalExterior lower positive ω ambient hgeom).link a = some b ↔
      ClippedBoundary (lower a.1.1) (positive a.1.1) (a.1.2,a.2) ∧
      ClippedBoundary (lower b.1.1) (positive b.1.1) (b.1.2,b.2) ∧
      PhysicalExteriorPairs ω (clippedUnionPhysicalInterior (width := width) lower positive) ambient
        (boundaryPhysicalState lower positive a) (boundaryPhysicalState lower positive b) := by
  unfold fromPhysicalExterior
  dsimp only
  split
  · rename_i hex
    constructor
    · intro hh
      rw [← Option.some.inj hh]
      exact hex.choose_spec
    · intro hh
      exact congrArg some (boundaryPhysicalState_injective lower positive hgeom
        (hex.choose_spec.2.2.unique hh.2.2))
  · rename_i hex
    constructor
    · simp
    · intro hh
      exact (hex ⟨b,hh⟩).elim

/-- The actual clipped exterior depends only on the prescribed
matching field in the ambient box outside the erased union. -/
theorem fromPhysicalExterior_congr {ω ω' : Environment d} {ambient : Set (Site d)}
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hag : ∀ x ∈ ambient, x ∉ clippedUnionPhysicalInterior (width := width) lower positive → ω x = ω' x) :
    (fromPhysicalExterior lower positive ω ambient hgeom).link =
      (fromPhysicalExterior lower positive ω' ambient hgeom).link := by
  funext a
  have he (b : BoundaryLabel width) :
      (fromPhysicalExterior lower positive ω ambient hgeom).link a = some b ↔
        (fromPhysicalExterior lower positive ω' ambient hgeom).link a = some b := by
    rw [fromPhysicalExterior_link_iff,fromPhysicalExterior_link_iff,
      PhysicalExteriorPairs.congr_ambientExterior hag]
  cases h : (fromPhysicalExterior lower positive ω ambient hgeom).link a with
  | some b => exact ((he b).mp h).symm
  | none =>
      cases h' : (fromPhysicalExterior lower positive ω' ambient hgeom).link a with
      | none => rfl
      | some b =>
          have hn := (he b).mpr h'
          rw [h] at hn
          contradiction

theorem fromPhysicalExterior_link_symm (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) (a b : BoundaryLabel width)
    (h : (fromPhysicalExterior lower positive ω ambient hgeom).link a = some b) :
    (fromPhysicalExterior lower positive ω ambient hgeom).link b = some a := by
  obtain ⟨ha,hb,hreturn⟩ := (fromPhysicalExterior_link_iff lower positive ω ambient hgeom a b).mp h
  exact (fromPhysicalExterior_link_iff lower positive ω ambient hgeom b a).mpr ⟨hb,ha,hreturn.symm⟩

/-- A live certified exterior report can never link a port to
itself. This excludes the false same-endpoint backtrack allowed
by an arbitrary injective boundary transition. -/
theorem fromPhysicalExterior_no_self (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2)) (a : BoundaryLabel width) :
    (fromPhysicalExterior lower positive ω ambient hgeom).link a ≠ some a := by
  intro h
  unfold fromPhysicalExterior at h
  dsimp only at h
  split at h
  · rename_i he
    have hp := he.choose_spec.2.2
    exact hp.ne (congrArg (boundaryPhysicalState lower positive) (Option.some.inj h).symm)
  · contradiction

/-- A clipped outward port is a terminal whenever its first
physical step leaves the ambient set. -/
theorem fromPhysicalExterior_kills_leaving (ω : Environment d) (ambient : Set (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hsub : clippedUnionPhysicalInterior (width := width) lower positive ⊆ ambient)
    (a : BoundaryLabel width)
    (hout : (boundaryPhysicalState lower positive a).1 +
      (boundaryPhysicalState lower positive a).2.displacement ∉ ambient) :
    (fromPhysicalExterior lower positive ω ambient hgeom).link a = none := by
  cases h : (fromPhysicalExterior lower positive ω ambient hgeom).link a with
  | none => rfl
  | some b =>
      obtain ⟨_,_,_,n,hn,_,hkeep⟩ :=
        (fromPhysicalExterior_link_iff lower positive ω ambient hgeom a b).mp h
      let x := boundaryPhysicalState lower positive a
      have hn₁ : (stateAt ω x 1).1 ∈ ambient := by
        rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hn.1) with he | ht
        · rw [show (1 : ℕ) = n from he]
          exact hsub hn.2.1
        · exact hkeep 1 (by norm_num) ht
      exact (hout hn₁).elim

noncomputable def clippedUnionInteriorFinset : Finset (Site d) :=
  Finset.univ.image fun a : Σ j, ClippedGrid (width j) =>
    clippedSite (lower a.1) (positive a.1) a.2

theorem clippedUnionInteriorFinset_coe :
    ((clippedUnionInteriorFinset (width := width) lower positive : Finset (Site d)) : Set (Site d)) =
      clippedUnionPhysicalInterior (width := width) lower positive := by
  ext x
  simp [clippedUnionInteriorFinset,clippedUnionPhysicalInterior,Set.mem_range]

/-- Conditioning on the actual finite-volume exterior pairing
leaves the erased clipped union an iid field of original matchings. -/
theorem interior_law_cond_physicalExterior (p : ℝ) (ambient : Finset (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (links : BoundaryLabel width → Option (BoundaryLabel width))
    (hpos : environmentLaw d p
      {ω | (fromPhysicalExterior lower positive ω ambient hgeom).link = links} ≠ 0) :
    let inside := clippedUnionInteriorFinset (width := width) lower positive
    ((environmentLaw d p)[|{ω | (fromPhysicalExterior lower positive ω ambient hgeom).link = links}]).map
      inside.restrict = Measure.pi (fun _ : inside => siteLaw d p) := by
  intro inside
  let past := ambient \ inside
  let extend (f : past → Matching d) (x : Site d) : Matching d :=
    if hx : x ∈ past then f ⟨x,hx⟩ else Matching.straight d
  let records : Set (past → Matching d) :=
    {f | (fromPhysicalExterior lower positive (extend f) ambient hgeom).link = links}
  have hc : (inside : Set (Site d)) = clippedUnionPhysicalInterior (width := width) lower positive :=
    clippedUnionInteriorFinset_coe lower positive
  have he : {ω | (fromPhysicalExterior lower positive ω ambient hgeom).link = links} =
      past.restrict ⁻¹' records := by
    ext ω
    have hh : (fromPhysicalExterior lower positive ω ambient hgeom).link =
        (fromPhysicalExterior lower positive (extend (past.restrict ω)) ambient hgeom).link := by
      apply fromPhysicalExterior_congr lower positive hgeom
      intro x hx ho
      have hmem : x ∈ past := Finset.mem_sdiff.mpr ⟨hx,fun hin => ho (hc ▸ (show x ∈ (inside : Set (Site d)) from hin))⟩
      simp [extend,hmem,Finset.restrict]
    change (fromPhysicalExterior lower positive ω ambient hgeom).link = links ↔
      (fromPhysicalExterior lower positive (extend (past.restrict ω)) ambient hgeom).link = links
    rw [hh]
  rw [he]
  have hd : Disjoint inside past := Finset.disjoint_left.mpr fun x hi hp =>
    (Finset.mem_sdiff.mp hp).2 hi
  exact environmentLaw_cond_exterior d p inside past hd records MeasurableSet.of_discrete (he ▸ hpos)

/-- The actual exterior pairing also leaves the erased marked field
with its original marked product law. -/
theorem marked_interior_law_cond_physicalExterior (p : ℝ) (ambient : Finset (Site d))
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (links : BoundaryLabel width → Option (BoundaryLabel width))
    (hpos : markedEnvironmentLaw d p
      {ω | (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link = links} ≠ 0) :
    let inside := clippedUnionInteriorFinset (width := width) lower positive
    ((markedEnvironmentLaw d p)[|{ω | (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link = links}]).map
      inside.restrict = Measure.pi (fun _ : inside => markedSiteLaw d p) := by
  intro inside
  let past := ambient \ inside
  let extend (f : past → Bool × Matching d) (x : Site d) : Matching d :=
    if hx : x ∈ past then (f ⟨x,hx⟩).2 else Matching.straight d
  let records : Set (past → Bool × Matching d) :=
    {f | (fromPhysicalExterior lower positive (extend f) ambient hgeom).link = links}
  have hc : (inside : Set (Site d)) = clippedUnionPhysicalInterior (width := width) lower positive :=
    clippedUnionInteriorFinset_coe lower positive
  have he : {ω : Site d → Bool × Matching d | (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link = links} =
      past.restrict ⁻¹' records := by
    ext ω
    have hh : (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link =
        (fromPhysicalExterior lower positive (extend (past.restrict ω)) ambient hgeom).link := by
      apply fromPhysicalExterior_congr lower positive hgeom
      intro x hx ho
      have hmem : x ∈ past := Finset.mem_sdiff.mpr ⟨hx,fun hin => ho (hc ▸ (show x ∈ (inside : Set (Site d)) from hin))⟩
      simp [extend,hmem,Finset.restrict]
    change (fromPhysicalExterior lower positive (fun x => (ω x).2) ambient hgeom).link = links ↔
      (fromPhysicalExterior lower positive (extend (past.restrict ω)) ambient hgeom).link = links
    rw [hh]
  rw [he]
  have hd : Disjoint inside past := Finset.disjoint_left.mpr fun x hi hp =>
    (Finset.mem_sdiff.mp hp).2 hi
  exact markedEnvironmentLaw_cond_exterior d p inside past hd records MeasurableSet.of_discrete (he ▸ hpos)

end LorentzMirror.Retention.ClippedUnionExterior
