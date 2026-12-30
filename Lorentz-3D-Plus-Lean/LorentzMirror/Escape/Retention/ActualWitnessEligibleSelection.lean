import LorentzMirror.Escape.Retention.OriginalWitnessEventFamily
import LorentzMirror.Moments.MarkedEnumeration

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

variable {n : ℕ}

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

/-- The literal source tests: the original row and geometric-trail
mark caps, every specified slice quota, and marked expansion on every
superset of the actual complete lines. The last exception includes
the preceding tests, which have already passed here. -/
noncomputable def sourceWitnessCellGood (p c : ℝ) (V : CutVolume (n+3))
    (origin : Site (n+3)) (η : MarkedEnvironment (n+3)) (y : Site (n+3)) : Prop :=
  ∃ hc : cellSites (witnessCellCorner origin (box p) y) (box p) ⊆ V.sites,
    η ∉ physicalFirstLocalFailure V.sites origin y p ∧
    (∀ plane : WitnessPlaneSpec n (box p), ¬rootSliceFails p V (matchingField η)
      (witnessCellCorner origin (box p) y) hc plane.row plane.axis) ∧
    ¬markedExpansionException p c V (witnessCellCorner origin (box p) y) hc
      (matchingField η) (V.sites.restrict η)

/-- The exact physical tests with their literal rounded mark
caps, including the dimension-dependent trail cap. -/
theorem sourceWitnessCellGood_iff_cellTests (p c : ℝ) (V : CutVolume (n+3))
    (origin : Site (n+3)) (η : MarkedEnvironment (n+3)) (y : Site (n+3)) (hp : 0 ≤ p) :
    let B := box p
    let corner := witnessCellCorner origin B y
    sourceWitnessCellGood p c V origin η y ↔
    ∃ hc : cellSites corner B ⊆ V.sites,
      (∀ l : CellLine (n+3) B,
        (lineMarks (c := corner) l (fun z => (η z).1)).card ≤ lineMarkQuota p) ∧
      (∀ m ≤ B, ∀ trail : LinkedBondTrail (n+3) m,
        (∀ t, (trail.state t).1 ∈ clippedTripleCell V.sites origin B y) →
        (∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
          (trail.state t.succ).2 = (trail.state t.castSucc).2) →
        (trail.markedTimes η m).card ≤ ⌊trailEncounterConstant (n+3)*p*(B:ℝ)⌋₊) ∧
      (∀ row : CellLine (n+3) B, ∀ axis : Fin (n+3), axis ≠ row.axis →
        (Finset.univ.filter (fun k : Fin B => CellLine.atOffset axis
          (Function.update row.base row.axis k) ∉ V.actualCompleteLines corner hc (matchingField η))).card ≤
          expansionSliceQuota p) ∧
      (∀ U S : Finset (CellLine (n+3) B), V.actualCompleteLines corner hc (matchingField η) ⊆ U →
        S ⊆ U → 2*S.card ≤ U.card → c*p*(B:ℝ)*S.card ≤
        ((contactsCut (V.physicalMarkedContacts corner hc (V.sites.restrict η))
          CellLine.fullContactTail CellLine.fullContactHead U S).card:ℝ)) := by
  classical
  intro B corner
  have hline : 0 ≤ 2*p*(B:ℝ) := by positivity
  have htrail : 0 ≤ trailEncounterConstant (n+3)*p*(B:ℝ) := by
    unfold trailEncounterConstant trailBranchFactor
    positivity
  unfold sourceWitnessCellGood
  apply exists_congr
  intro hc
  constructor
  · rintro ⟨hf,hs,he⟩
    have hcap (l : CellLine (n+3) B) :
        (lineMarks (c := corner) l (fun z => (η z).1)).card ≤ lineMarkQuota p := by
      rw [lineMarkQuota,Nat.le_floor_iff hline]
      exact le_of_not_gt fun hl => hf (Or.inl ⟨l,hl⟩)
    have hslice (row : CellLine (n+3) B) (axis : Fin (n+3)) (ha : axis ≠ row.axis) :
        (Finset.univ.filter (fun k : Fin B => CellLine.atOffset axis
          (Function.update row.base row.axis k) ∉ V.actualCompleteLines corner hc (matchingField η))).card ≤
          expansionSliceQuota p :=
      le_of_not_gt fun h => hs ⟨(row,axis),ha.symm⟩ ⟨ha,h⟩
    refine ⟨hcap,?_,hslice,?_⟩
    · intro m hm trail htrip hstraight
      rw [Nat.le_floor_iff htrail]
      exact le_of_not_gt fun h => hf (Or.inr ⟨m,hm,trail,htrip,h,hstraight⟩)
    · intro U S hU hS hhalf
      apply le_of_not_gt
      intro hh
      refine he ⟨hslice,?_,U,S,hU,hS,hhalf,hh⟩
      intro l _
      change (lineMarks (c := corner) l (fun z => (η z).1)).card ≤ lineMarkQuota p
      exact hcap l
  · rintro ⟨hcap,htrailcap,hs,hm⟩
    refine ⟨?_,?_,?_⟩
    · rintro (⟨l,hl⟩ | ⟨m,hm',trail,htrip,hc',hstraight⟩)
      · exact hl.not_ge ((Nat.le_floor_iff hline).mp (hcap l))
      · exact hc'.not_ge ((Nat.le_floor_iff htrail).mp (htrailcap m hm' trail htrip hstraight))
    · intro pl hp'
      exact hp'.2.not_ge (hs pl.row pl.axis pl.property.symm)
    · rintro ⟨_,_,U,S,hU,hS,hhalf,hl⟩
      exact hl.not_ge (hm U S hU hS hhalf)

/-- A failed physical slice with no local spacing certificate. -/
noncomputable def quietWitnessSlice (p : ℝ) (V : CutVolume (n+3)) (origin x : Site (n+3))
    (hc : cellSites (witnessCellCorner origin (box p) x) (box p) ⊆ V.sites)
    (η : MarkedEnvironment (n+3)) (plane : WitnessPlaneSpec n (box p)) : Prop :=
  rootSliceFails p V (matchingField η) (witnessCellCorner origin (box p) x) hc plane.row plane.axis ∧
    η ∉ witnessSpacingEvent p (witnessCellCorner origin (box p) x) plane

/-- In one exact coded family, one local failure type occurs on
many disjoint original triples, or many disjoint triples have
specified quiet failed physical slices. -/
theorem actualWitnessEligibleSelection (p c : ℝ) (b h : ℕ)
    (x lo origin : Site (n+3)) (ambientWidth : ℕ) (η : MarkedEnvironment (n+3))
    (w : BadWitnessCode b (n+3) h) (hw : (w.leaves h x).card = 2^h) :
    let V : CutVolume (n+3) := ⟨cellSites lo ambientWidth,fun _ => false⟩
    (∀ y ∈ w.leaves h x,
      ¬sourceWitnessCellGood p c V origin η y ∧
      cellSites (witnessCellCorner origin (box p) y) (box p) ⊆ V.sites) →
    (∃ S ⊆ w.leaves h x, ∃ plane : S → WitnessPlaneSpec n (box p), ∃ tag : Fin 3,
        η ∈ LocalWitnessFamily p c V origin (2^h) S plane tag) ∨
      ∃ S ⊆ w.leaves h x, ∃ plane : S → WitnessPlaneSpec n (box p),
        (localWitnessFraction (n+3)*(2^h:ℕ) ≤ (S.card:ℝ)) ∧
        Pairwise (fun i j : S => Disjoint (witnessOriginalTriple origin (box p) i.val)
          (witnessOriginalTriple origin (box p) j.val)) ∧
        ∃ hc : ∀ y : S, cellSites (witnessCellCorner origin (box p) y.val) (box p) ⊆ V.sites,
          ∀ y : S, quietWitnessSlice p V origin y.val (hc y) η (plane y) := by
  classical
  intro V hbad
  let fails (tag : Fin 4) (y : Site (n+3)) : Prop :=
    ∃ hc : cellSites (witnessCellCorner origin (box p) y) (box p) ⊆ V.sites,
    ∃ plane : WitnessPlaneSpec n (box p),
      if ht : tag.val < 3 then η ∈ witnessLocalEvent p c V origin y hc plane ⟨tag.val,ht⟩
      else quietWitnessSlice p V origin y hc η plane
  have hcover (y : Site (n+3)) (hy : y ∈ w.leaves h x) : ∃ tag, fails tag y := by
    obtain ⟨hbad',hc⟩ := hbad y hy
    by_cases hfirst : η ∈ physicalFirstLocalFailure V.sites origin y p
    · exact ⟨0,hc,Classical.choice inferInstance,by simpa [witnessLocalEvent] using hfirst⟩
    by_cases hslice : ∃ plane : WitnessPlaneSpec n (box p),
        rootSliceFails p V (matchingField η) (witnessCellCorner origin (box p) y) hc plane.row plane.axis
    · obtain ⟨plane,hquota⟩ := hslice
      by_cases hflag : η ∈ witnessSpacingEvent p (witnessCellCorner origin (box p) y) plane
      · exact ⟨1,hc,plane,by simpa [witnessLocalEvent] using hflag⟩
      · exact ⟨3,hc,plane,by exact ⟨hquota,hflag⟩⟩
    · have hcut : markedExpansionException p c V (witnessCellCorner origin (box p) y) hc
          (matchingField η) (V.sites.restrict η) := by
        by_contra hn
        exact hbad' ⟨hc,hfirst,fun pl hq => hslice ⟨pl,hq⟩,hn⟩
      refine ⟨2,hc,Classical.choice inferInstance,?_⟩
      change markedExpansionException p c V (witnessCellCorner origin (box p) y) hc
        (fun z => (η z).2) (V.sites.restrict η)
      exact hcut
  obtain ⟨tag,S,hS,hcard,hfail,hdis⟩ :=
    exists_disjoint_originalTripleCells_of_same_type (by decide : 0 < 4) origin (NeZero.pos (box p))
      (w.leaves h x) fails hcover
  have hd : Pairwise fun i j : S => Disjoint (witnessOriginalTriple origin (box p) i.val)
      (witnessOriginalTriple origin (box p) j.val) :=
    fun i j hij => hdis i.property j.property (Subtype.val_injective.ne hij)
  have hc (y : S) := (hbad y.val (hS y.property)).2
  have hcount : localWitnessFraction (n+3)*(2^h:ℕ) ≤ (S.card:ℝ) := by
    have hh : ((2^h:ℕ):ℝ) ≤ (4*(3:ℝ)^(n+3))*(S.card:ℝ) := by
      rw [hw] at hcard
      exact_mod_cast hcard
    unfold localWitnessFraction
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hh)
  choose hcell plane htest using fun y : S => hfail y.val y.property
  by_cases ht : tag.val < 3
  · left
    refine ⟨S,hS,plane,⟨tag.val,ht⟩,?_⟩
    rw [show LocalWitnessFamily p c V origin (2^h) S plane ⟨tag.val,ht⟩ =
        ⋂ j : S, witnessLocalEvent p c V origin j.val (hc j) (plane j) ⟨tag.val,ht⟩ by
      rw [LocalWitnessFamily,dite_eq_left hc,ite_eq_left ⟨hd,hcount⟩]]
    exact Set.mem_iInter.mpr fun y => by simpa only [dif_pos ht] using htest y
  · exact Or.inr ⟨S,hS,plane,hcount,hd,hc,fun y => by simpa only [dif_neg ht] using htest y⟩

end LorentzMirror.Retention.ClippedProbeScale
