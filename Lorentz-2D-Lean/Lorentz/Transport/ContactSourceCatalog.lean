module

public import Lorentz.Transport.ContactOutputSource
public import Lorentz.Transport.GoodCircuitCharge

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery UniqueRay MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Function
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- Finite physical source data for a supporting chart. The initial
pairing field, nomination record and startup mask are included in the
old atom. No continuous clock coordinate enters the chart choice. -/
abbrev ContactSourceChart (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v : ℕ) :=
  {x : InsertionLawAtom input.tile input.sites ×
    (↥(windowDarts (square input.anchor (energyRadius n j))) × ↥(square 0 (energyRadius n j))) //
    x.2.1.val ∈ preclockCircuits code (square input.anchor (energyRadius n j))
      (fill input.sites input.exterior x.1.field) v}

namespace ContactSourceChart

variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ}

def source (x : ContactSourceChart input code v) : InsertionLawAtom input.tile input.sites := x.val.1

def tag (x : ContactSourceChart input code v) : Dart := x.val.2.1.val

def mark (x : ContactSourceChart input code v) : Vertex := x.val.2.2.val

noncomputable def chart (x : ContactSourceChart input code v) (hanchor : input.anchor = 0) :
    RetainedContactChart (fill input.sites input.exterior x.source.field) x.tag x.mark (energyRadius n j) v := by
  obtain ⟨_,hrep,hinside,hbin⟩ := Finset.mem_filter.mp x.property
  exact Classical.choice (RetainedContactChart.exists_of_circuit hrep.1 hbin (fun e he ↦ by
    obtain ⟨hT,hH⟩ := (mem_windowDarts _ _).mp (hinside e he)
    simpa only [hanchor] using And.intro hH hT))

theorem circuitInBin (x : ContactSourceChart input code v) :
    Transport.circuitInBin (circuitTrace (fill input.sites input.exterior x.source.field) x.tag) v :=
  (Finset.mem_filter.mp x.property).2.2.2

/-- The discrete chart choice can be indexed uniformly by every old
atom, tag and marked head available in the cut. -/
def of_mem (a : InsertionLawAtom input.tile input.sites) (tag : Dart) (mark : Vertex)
    (hTag : tag ∈ preclockCircuits code (square input.anchor (energyRadius n j))
      (fill input.sites input.exterior a.field) v)
    (hMark : mark ∈ square 0 (energyRadius n j)) : ContactSourceChart input code v :=
  ⟨(a,⟨tag,(Finset.mem_filter.mp hTag).1⟩,⟨mark,hMark⟩),hTag⟩

theorem ext {x y : ContactSourceChart input code v}
    (ha : x.source = y.source) (ht : x.tag = y.tag) (hm : x.mark = y.mark) : x = y := by
  apply Subtype.ext
  exact Prod.ext ha (Prod.ext (Subtype.ext ht) (Subtype.ext hm))

/-- The fixed discrete chart choice has the same retained count as
any supporting chart of a good input. -/
theorem retainedCount_of_good (x : ContactSourceChart input code v) (hanchor : input.anchor = 0)
    (s : ℝ) (count cap : ℕ) (t : I ⊕ I → ℝ) (active : Finset Vertex)
    (hL : mesh q hq n j ≤ blockSide q hq n j s) (hvL : (2 : ℝ)^v ≤ blockSide q hq n j s)
    (hm : 0 < count) (hcap : (cap : ℝ) ≤ (count : ℝ) / 4)
    (htile : Pairwise fun i j ↦ Disjoint (input.tile i).sites (input.tile j).sites)
    (htag : x.tag ∈ transportCircuits code (square input.anchor (energyRadius n j)) active
      (fill input.sites input.exterior x.source.field) cap)
    (hgood : ¬ circuitHasBadContactBox input code s v count (x.source.chart t)
      (circuitTrace (fill input.sites input.exterior x.source.field) x.tag)) :
    ∃ k : Fin 256, (count : ℝ) / 4 ≤
      (((x.chart hanchor).retainedReturns k (fun i ↦ (rotateContactTile^[(x.chart hanchor).turn.val]) (input.tile i))
        (startTime q hq n j) t (active.image (rotateVertex^[(x.chart hanchor).turn.val]))).card : ℝ) := by
  let C := x.chart hanchor
  let ω := fill input.sites input.exterior x.source.field
  obtain ⟨b,_,hp,hg⟩ := exists_goodContactBox_of_not_bad input code s v count (x.source.chart t)
    _ rfl active ω cap x.tag hL hvL htag x.circuitInBin hgood
  let rotated := active.image (rotateVertex^[C.turn.val])
  have hrot : (circuitActiveHeads rotated (circuitTrace C.field C.start)).length =
      (circuitActiveHeads active (circuitTrace ω x.tag)).length := by
    change (circuitActiveHeads rotated (circuitTrace ((rotateConfig^[C.turn.val]) ω) ((Dart.rotate^[C.turn.val]) x.tag))).length = _
    rw [(circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2]
    simp only [circuitActiveHeads,List.map_map,Function.comp_def,iterated_rotatedDart_head,List.filter_map,List.length_map]
    have he (y : Vertex) : (rotateVertex^[C.turn.val]) y ∈ rotated ↔ y ∈ active := by
      constructor
      · rintro hy
        obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
        exact (rotateVertex.injective.iterate C.turn.val hzy) ▸ hz
      · exact Finset.mem_image_of_mem _
    simpa only [he,ω]
  have hc : ((circuitActiveHeads rotated (circuitTrace C.field C.start)).length : ℝ) ≤ (count : ℝ)/4 := by
    rw [hrot]
    exact (Nat.cast_le.mpr (Finset.mem_filter.mp htag).2.2.2.2.2).trans hcap
  exact chosenContactRetained_of_good input code (contactTrialBoxCenter input s b)
    (chosenTrialRegion input (contactTrialBoxCenter input s b) (4*blockSide q hq n j s)) (energyRadius n j)
    v count s 8 (x.source.chart t) hg hm x.tag hp x.mark C htile rotated hc

end ContactSourceChart

/-- A lane is one fixed return in one fixed chart, with the edit and
direction specified. Changes of its actual clocks remain a measurable
operation inside that lane. -/
abbrev ContactSourceLane (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v : ℕ) (hanchor : input.anchor = 0) :=
  Σ x : ContactSourceChart input code v,
    Σ k : Fin 256, ↥(((x.chart hanchor).returns k).returns) × InsertionAtomAction I × Bool

namespace ContactSourceLane

variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

noncomputable def contact (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v) :
    (x.1.chart hanchor).SlabContact x.2.1 x.2.2.1 :=
  Classical.choice ((x.1.chart hanchor).exists_slabContact x.1.circuitInBin hv x.2.1 x.2.2.1)

noncomputable def sourceEvent (x : ContactSourceLane input code v hanchor)
    (hv : 530 ≤ v) (s : ℝ) (count : ℕ) (small : Bool) : Set (I ⊕ I → ℝ) :=
  retainedOutputSource input code s count x.1.source small (x.contact hv) x.2.2.2.1

theorem measurableSet_sourceEvent (x : ContactSourceLane input code v hanchor)
    (hv : 530 ≤ v) (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (count : ℕ) (small : Bool) : MeasurableSet (x.sourceEvent hv s count small) :=
  measurableSet_retainedOutputSource input code s hs hM count x.1.source small (x.contact hv) x.2.2.2.1

/-- A selected return switches a vertex of its contained physical
circuit. The finite padded field therefore contains the switch. -/
noncomputable def site (x : ContactSourceLane input code v hanchor)
    (hv : 530 ≤ v) (hin : square input.anchor (energyRadius n j) ⊆ input.sites) : input.sites := by
  let U := x.contact hv
  obtain ⟨hb,_⟩ := U.physicalCircuit_eq_circuitTrace
  obtain ⟨_,_,_,hhead,hsite⟩ := U.physicalSections
  have hwin := (Finset.mem_filter.mp x.1.property).2.2.1 _ hb
  refine ⟨U.physicalSite,hin ?_⟩
  rw [← hsite,← hhead]
  exact (mem_windowDarts _ _).mp hwin |>.2

noncomputable def outputPairing (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v) : Pairing :=
  RetainedContactChart.SlabContact.physicalPairing (C := x.1.chart hanchor)
    (if x.2.2.2.2 then (x.contact hv).pairing₂ else (x.contact hv).pairing₁)

/-- The lane's actual discrete completed-output record. -/
noncomputable def outputAtom (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) : InsertionLawAtom input.tile input.sites :=
  x.2.2.2.1.output x.1.source (x.site hv hin) (x.outputPairing hv)

/-- Its physical inverse record includes the actual switch site and the
old field on the original coordinate system. -/
noncomputable def inverseRecord (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) :
    RestoredContact (fill input.sites input.exterior (x.outputAtom hv hin).field) :=
  (x.contact hv).outputRestoredContact x.2.2.2.1 (x.site hv hin) rfl x.2.2.2.2

/-- Membership in the lane event retains the old active mask, the
actual good box predicate, and its unaltered startup record. -/
theorem sourceEvent_base (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (s : ℝ) (count : ℕ) (small : Bool) (t : I ⊕ I → ℝ) (ht : t ∈ x.sourceEvent hv s count small) :
    t ∈ x.1.source.clockFiber (startTime q hq n j) ∧
    x.2.2.1 ∈ (x.1.chart hanchor).retainedReturns x.2.1
      (fun i ↦ (rotateContactTile^[(x.1.chart hanchor).turn.val]) (input.tile i)) (startTime q hq n j) t
      ((chosenInsertionAtomSample input s x.1.source t).active.image (rotateVertex^[(x.1.chart hanchor).turn.val])) :=
  ⟨ht.1,ht.2.2.2.1⟩

theorem inverseRecord_admissible_of_source (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (s : ℝ) (count : ℕ) (small : Bool) (t : I ⊕ I → ℝ) (ht : t ∈ x.sourceEvent hv s count small) :
    admissibleRestoredContact (x.outputAtom hv hin) (x.inverseRecord hv hin) := by
  obtain ⟨hFiber,hRet⟩ := x.sourceEvent_base hv s count small t ht
  exact (x.contact hv).outputRestoredContact_admissible x.2.2.2.1 (x.site hv hin) rfl x.2.2.2.2 _ t hFiber hRet

/-- Once a marked output has supplied the old physical field, site and
pairing, a fixed recovered action and restored nomination identify one
old discrete source atom. -/
theorem sourceAtom_eq_of_inverse {x y : ContactSourceLane input code v hanchor} (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (hOut : x.outputAtom hv hin = y.outputAtom hv hin)
    (hField : (x.inverseRecord hv hin).old = (y.inverseRecord hv hin).old)
    (hSite : (x.inverseRecord hv hin).site = (y.inverseRecord hv hin).site)
    (hPair : (x.inverseRecord hv hin).pairing = (y.inverseRecord hv hin).pairing)
    (hEdit : x.2.2.2.1 = y.2.2.2.1)
    (hNom : x.2.2.2.1.oldNomination x.1.source = y.2.2.2.1.oldNomination y.1.source) :
    x.1.source = y.1.source := by
  have hW : x.site hv hin = y.site hv hin := Subtype.ext hSite
  have hP : x.outputPairing hv = y.outputPairing hv := hPair
  have hEq : x.2.2.2.1.output x.1.source (x.site hv hin) (x.outputPairing hv) =
      x.2.2.2.1.output y.1.source (x.site hv hin) (x.outputPairing hv) := by
    calc
      _ = x.outputAtom hv hin := rfl
      _ = y.outputAtom hv hin := hOut
      _ = _ := by unfold outputAtom; rw [hEdit,hW,hP]
  have hOrg : x.1.source.field (x.site hv hin) = y.1.source.field (x.site hv hin) := by
    have he := congrFun hField (x.site hv hin).val
    change fill input.sites input.exterior x.1.source.field (x.site hv hin).val =
      fill input.sites input.exterior y.1.source.field (x.site hv hin).val at he
    simpa [Exposure.fill,(x.site hv hin).property] using he
  rw [← hEdit] at hNom
  exact x.2.2.2.1.sourceAtom_eq_of_output x.1.source y.1.source _ _ hEq hOrg hNom

/-- In the same clock and action, the physical mark is read uniquely:
it is the shifted nominee for small circuits, and the specified
origin for large circuits. -/
theorem mark_eq_of_source {x y : ContactSourceLane input code v hanchor} (hv : 530 ≤ v)
    (s : ℝ) (count : ℕ) (small : Bool) (t : I ⊕ I → ℝ)
    (hx : t ∈ x.sourceEvent hv s count small) (hy : t ∈ y.sourceEvent hv s count small)
    (hOld : x.1.source = y.1.source) (hEdit : x.2.2.2.1 = y.2.2.2.1) :
    x.1.mark = y.1.mark := by
  have hx' := hx.2.2.2.2
  have hy' := hy.2.2.2.2
  cases small
  · exact hx'.1.trans hy'.1.symm
  · obtain ⟨i,_,hNi,hXi⟩ := hx'
    obtain ⟨l,_,hNl,hYl⟩ := hy'
    have hi : i = l := InsertionAtomAction.shift.inj (hXi.symm.trans (hEdit.trans hYl))
    have h₁ : x.1.source.nomination i = some x.1.mark := hNi
    have h₂ : y.1.source.nomination l = some y.1.mark := hNl
    rw [hOld,hi] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)

/-- No source atom at a fixed tagged inverse and rounded unit
contributes the same marked output twice. Distinct retained returns
have distinct switch sites, and their two outputs have distinct
pairings. -/
theorem sourceLane_eq_of_inverse {x y : ContactSourceLane input code v hanchor} (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
    (s : ℝ) (count : ℕ) (small : Bool) (t : I ⊕ I → ℝ)
    (hx : t ∈ x.sourceEvent hv s count small) (hy : t ∈ y.sourceEvent hv s count small)
    (hOut : x.outputAtom hv hin = y.outputAtom hv hin)
    (hField : (x.inverseRecord hv hin).old = (y.inverseRecord hv hin).old)
    (hSite : (x.inverseRecord hv hin).site = (y.inverseRecord hv hin).site)
    (hPair : (x.inverseRecord hv hin).pairing = (y.inverseRecord hv hin).pairing)
    (hEdit : x.2.2.2.1 = y.2.2.2.1)
    (hNom : x.2.2.2.1.oldNomination x.1.source = y.2.2.2.1.oldNomination y.1.source)
    (hTag : x.1.tag = y.1.tag) (hUnit : x.2.1 = y.2.1) : x = y := by
  have hOld := sourceAtom_eq_of_inverse hv hin hOut hField hSite hPair hEdit hNom
  have hChart : x.1 = y.1 := ContactSourceChart.ext hOld hTag (mark_eq_of_source hv s count small t hx hy hOld hEdit)
  have hSwitch : (x.contact hv).physicalSite = (y.contact hv).physicalSite := hSite
  have hPair' : x.outputPairing hv = y.outputPairing hv := hPair
  clear hx hy hOut hField hSite hPair hNom hTag hOld
  rcases x with ⟨cx,kx,rx,ex,dx⟩
  rcases y with ⟨cy,ky,ry,ey,dy⟩
  change cx = cy at hChart
  subst cy
  change kx = ky at hUnit
  subst ky
  have hReturn := RetainedContactChart.SlabContact.return_eq_of_physicalSite_eq
    (contact (⟨cx,kx,rx,ex,dx⟩ : ContactSourceLane input code v hanchor) hv)
    (contact ⟨cx,kx,ry,ey,dy⟩ hv) hSwitch
  change rx = ry at hReturn
  subst ry
  change ex = ey at hEdit
  subst ey
  let U := contact (⟨cx,kx,rx,ex,dx⟩ : ContactSourceLane input code v hanchor) hv
  have hDir : dx = dy := by
    change RetainedContactChart.SlabContact.physicalPairing (C := cx.chart hanchor)
      (if dx then U.pairing₂ else U.pairing₁) =
      RetainedContactChart.SlabContact.physicalPairing (C := cx.chart hanchor)
      (if dy then U.pairing₂ else U.pairing₁) at hPair'
    have he := (Pairing.swapTurns.symm.injective.iterate (cx.chart hanchor).turn.val) hPair'
    cases dx <;> cases dy
    · rfl
    · exact (U.two_distinct he).elim
    · exact (U.two_distinct he.symm).elim
    · rfl
  subst dy
  rfl

end ContactSourceLane

end Lorentz.Transport
