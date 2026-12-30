module

public import Lorentz.Transport.ContactSourceFiber
public import Lorentz.Transport.InsertionMarkedOutput

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry UniqueRay Surgery ScaleParameterBudget
open scoped Classical

variable {output : Config}

/-- The actual finite inverse pool for one marked output. The decoder
gives finitely many old fields. A restored contact at a booked field
is unique, and only contained canonical circuit tags are retained. -/
noncomputable def restoredTagPool (code : Dart ↪ ℕ) (inside : Finset Vertex)
    (fields : Finset Config) (allow : RestoredContact output → Prop) :
    Finset (RestoredContact output × Dart) :=
  fields.biUnion fun old ↦
    if h : ∃ r : RestoredContact output, r.old = old ∧ allow r then
      ((windowDarts inside).filter fun tag ↦ CircuitRepresentative code old tag ∧
        (∀ d ∈ circuitTrace old tag, d ∈ windowDarts inside) ∧
        ∃ d ∈ circuitTrace old tag, d.head = h.choose.site).image (fun tag ↦ (h.choose,tag))
    else ∅

theorem mem_restoredTagPool (code : Dart ↪ ℕ) (inside : Finset Vertex)
    (fields : Finset Config) (allow : RestoredContact output → Prop) (r : RestoredContact output) (tag : Dart) :
    (r,tag) ∈ restoredTagPool code inside fields allow ↔
      r.old ∈ fields ∧ allow r ∧ tag ∈ windowDarts inside ∧ CircuitRepresentative code r.old tag ∧
      (∀ d ∈ circuitTrace r.old tag, d ∈ windowDarts inside) ∧
      ∃ d ∈ circuitTrace r.old tag, d.head = r.site := by
  unfold restoredTagPool
  constructor
  · intro hm
    obtain ⟨old,ho,he⟩ := Finset.mem_biUnion.mp hm
    by_cases h : ∃ a : RestoredContact output, a.old = old ∧ allow a
    · rw [dite_eq_left h] at he
      obtain ⟨tag',ht,ht'⟩ := Finset.mem_image.mp he
      obtain ⟨hTag,hrep,hinside,hs⟩ := Finset.mem_filter.mp ht
      have hr : h.choose = r := congrArg Prod.fst ht'
      have htag : tag' = tag := congrArg Prod.snd ht'
      have hOld : old = r.old := h.choose_spec.1.symm.trans (congrArg RestoredContact.old hr)
      subst old
      subst tag'
      obtain ⟨d,hd,he⟩ := hs
      exact ⟨ho,hr ▸ h.choose_spec.2,hTag,hrep,hinside,d,hd,he.trans (congrArg RestoredContact.site hr)⟩
    · rw [dite_eq_right h] at he
      exact (Finset.notMem_empty _ he).elim
  · rintro ⟨ho,hAllow,hTag,hrep,hinside,hSite⟩
    refine Finset.mem_biUnion.mpr ⟨r.old,ho,?_⟩
    have h : ∃ a : RestoredContact output, a.old = r.old ∧ allow a := ⟨r,rfl,hAllow⟩
    rw [dite_eq_left h]
    have hr : h.choose = r := RestoredContact.old_injective h.choose_spec.1
    refine Finset.mem_image.mpr ⟨tag,Finset.mem_filter.mpr ⟨hTag,hrep,hinside,?_⟩,?_⟩
    · rw [hr]
      exact hSite
    · rw [hr]

/-- The physical inverse pool is counted at one fixed mark, with no
factor for the number of returns, clocks or sampled nominees. -/
theorem restoredTagPool_card_le (code : Dart ↪ ℕ) (inside : Finset Vertex)
    (fields : Finset Config) (allow : RestoredContact output → Prop) :
    (restoredTagPool code inside fields allow).card ≤ 2 * fields.card := by
  apply restoredCircuitRepresentatives_card_le code _ fields
  · exact fun z hz ↦ ((mem_restoredTagPool code inside fields allow z.1 z.2).mp hz).1
  · intro z hz
    obtain ⟨_,_,_,hRep,_,hSite⟩ := (mem_restoredTagPool code inside fields allow z.1 z.2).mp hz
    exact ⟨hRep,hSite⟩

/-- A physical marked head uses its exact four-normal inverse pool. -/
noncomputable def restoredHeadPool (code : Dart ↪ ℕ) (inside : Finset Vertex) (r v : ℕ)
    (y : Vertex) (allow : RestoredContact output → Prop) : Finset (RestoredContact output × Dart) :=
  restoredTagPool code inside (orientedPassageCandidates r v output y) allow

theorem restoredHeadPool_card_le (code : Dart ↪ ℕ) (inside : Finset Vertex) (r v : ℕ) (hv : 530 ≤ v)
    (y : Vertex) (allow : RestoredContact output → Prop) :
    (restoredHeadPool code inside r v y allow).card ≤ orientedHeadMultiplicity :=
  (restoredTagPool_card_le _ _ _ _).trans (Nat.mul_le_mul_left _
    (orientedPassageCandidates_card_le _ _ hv _ _))

/-- A physical marked inward stub uses its exact oriented inverse pool. -/
noncomputable def restoredOrientedStubPool (code : Dart ↪ ℕ) (inside : Finset Vertex) (r v : ℕ) (turn : Fin 4)
    (unit : Fin 256) (row : ℤ) (stub : CutStub (orientedDepthSlab r v turn unit row))
    (allow : RestoredContact output → Prop) : Finset (RestoredContact output × Dart) :=
  restoredTagPool code inside
    (orientedDepthStubCandidates (turnDepthStub r v turn unit row stub) turn output (transportSlabDepth v unit row)) allow

theorem restoredOrientedStubPool_card_le (code : Dart ↪ ℕ) (inside : Finset Vertex) (r v : ℕ) (turn : Fin 4)
    (unit : Fin 256) (row : ℤ) (stub : CutStub (orientedDepthSlab r v turn unit row))
    (allow : RestoredContact output → Prop) :
    (restoredOrientedStubPool code inside r v turn unit row stub allow).card ≤ 8 :=
  (restoredTagPool_card_le _ _ _ _).trans (Nat.mul_le_mul_left _
    (orientedDepthStubCandidates_card_le _ _ _ _))

/-- The marked inverse invokes finite energy at a site of the physical
sample, outside all nomination tiles retained in its output atom. -/
def admissibleRestoredContact {ι : Type*} {tile : ι → NominationTile}
    {sites : Finset Vertex} (a : InsertionLawAtom tile sites) (z : RestoredContact output) : Prop :=
  z.site ∈ sites ∧ ∀ i ∈ a.retained, z.site ∉ (tile i).sites

namespace RetainedContactChart.SlabContact

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {a : InsertionLawAtom input.tile input.sites}
variable {tag : Dart} {mark : Vertex} {r v : ℕ}
variable {C : RetainedContactChart (fill input.sites input.exterior a.field) tag mark r v}
variable {k : Fin 256} {ret : (C.returns k).returns}

/-- Encode the actual physical switch in an insertion atom as its
restored-contact record. The changed site and pairing are read in the
unrotated coordinates. -/
noncomputable def outputRestoredContact (U : C.SlabContact k ret)
    (edit : InsertionAtomAction (Center q hq n j)) (w : input.sites)
    (hw : w.val = U.physicalSite) (dir : Bool) :
    let p := physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
    let b := edit.output a w p
    RestoredContact (fill input.sites input.exterior b.field) := by
  intro p b
  refine ⟨fill input.sites input.exterior a.field,w.val,p,?_,(edit.output_field a w p input.exterior).symm⟩
  rw [hw]
  cases dir
  · exact U.physicalPairing_ne_old _ U.different₁
  · exact U.physicalPairing_ne_old _ U.different₂

/-- The actual encoded contact meets the insertion law's support
restriction, including the retained nomination tiles. -/
theorem outputRestoredContact_admissible (U : C.SlabContact k ret)
    (act : InsertionAtomAction (Center q hq n j)) (w : input.sites)
    (hw : w.val = U.physicalSite) (dir : Bool) (active : Finset Vertex)
    (t : Center q hq n j ⊕ Center q hq n j → ℝ) (ht : t ∈ a.clockFiber (startTime q hq n j))
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val]))) :
    let p := physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
    admissibleRestoredContact (act.output a w p) (U.outputRestoredContact act w hw dir) := by
  intro p
  refine ⟨w.property,?_⟩
  intro i hi
  have hTi : startTime q hq n j < t (.inl i) := by
    change i ∈ a.retained at hi
    change insertionRetainedCenters (startTime q hq n j) t = a.retained at ht
    rw [← ht,insertionRetainedCenters] at hi
    exact (Finset.mem_filter.mp hi).2
  change w.val ∉ _
  rw [hw]
  exact (U.physicalRetainedMask input.tile (startTime q hq n j) t hret).2.1 i hTi

/-- A scored active head on the actual inserted circuit belongs to its
finite measured inverse pool. -/
theorem outputRestoredContact_mem_headPool (U : C.SlabContact k ret)
    (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (act : InsertionAtomAction (Center q hq n j)) (w : input.sites)
    (hw : w.val = U.physicalSite) (dir : Bool)
    (t : Center q hq n j ⊕ Center q hq n j → ℝ) (ht : t ∈ a.clockFiber (startTime q hq n j))
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val])))
    (hb : circuitInBin (circuitTrace (fill input.sites input.exterior a.field) tag) v) (hv : 530 ≤ v)
    (hTag : tag ∈ preclockCircuits code inside (fill input.sites input.exterior a.field) v)
    (y : Network.PhysicalEnergy.Active inside active)
    (hy : y ∈ contactArcHeads inside active (circuitTrace (fill input.sites input.exterior a.field) tag)) :
    let p := physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
    let out := act.output a w p
    (U.outputRestoredContact act w hw dir,tag) ∈
      restoredHeadPool (output := fill input.sites input.exterior out.field) code inside r v y.val
        (admissibleRestoredContact out) := by
  intro p out
  have hInv := U.physicalHeadInverse input.tile (startTime q hq n j) t hret hb hv dir y hy
  dsimp only at hInv
  have hOut : fill input.sites input.exterior out.field =
      switch (fill input.sites input.exterior a.field) U.physicalSite p := by
    rw [← hw]
    exact act.output_field a w p input.exterior
  obtain ⟨hD,hRep,hIn,_⟩ := Finset.mem_filter.mp hTag
  obtain ⟨hB,_⟩ := U.physicalCircuit_eq_circuitTrace
  have hSite : ((turnDartEquiv C.turn.val).symm U.circuitDart).head = w.val :=
    U.physicalSections.2.2.2.1.trans (U.physicalSections.2.2.2.2.trans hw.symm)
  apply (mem_restoredTagPool code inside _ _ _ _).mpr
  refine ⟨?_,U.outputRestoredContact_admissible act w hw dir active t ht hret,hD,hRep,hIn,_,hB,hSite⟩
  change (fill input.sites input.exterior a.field) ∈
    orientedPassageCandidates r v (fill input.sites input.exterior out.field) y.val
  rwa [hOut]

/-- The fixed scores of the two actual physical ends both belong to
the oriented stub pool of this completed atom. -/
theorem outputRestoredContact_mem_stubPool (U : C.SlabContact k ret)
    (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (act : InsertionAtomAction (Center q hq n j)) (w : input.sites)
    (hw : w.val = U.physicalSite) (dir reverse : Bool)
    (t : Center q hq n j ⊕ Center q hq n j → ℝ) (ht : t ∈ a.clockFiber (startTime q hq n j))
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val])))
    (hTag : tag ∈ preclockCircuits code inside (fill input.sites input.exterior a.field) v) :
    let p := physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
    let out := act.output a w p
    let outField := fill input.sites input.exterior out.field
    let stub := if reverse then reverseStub U.physicalScoringStub outField else U.physicalScoringStub
    (U.outputRestoredContact act w hw dir,tag) ∈
      restoredOrientedStubPool (output := outField) code inside r v C.turn k (C.row k) stub
        (admissibleRestoredContact out) := by
  intro p out ω stub
  have hInv := U.physicalScoringStubInverse dir reverse
  dsimp only at hInv
  have hOut : ω = switch (fill input.sites input.exterior a.field) U.physicalSite p := by
    rw [← hw]
    exact act.output_field a w p input.exterior
  obtain ⟨hD,hRep,hIn,_⟩ := Finset.mem_filter.mp hTag
  obtain ⟨hB,_⟩ := U.physicalCircuit_eq_circuitTrace
  have hSite : ((turnDartEquiv C.turn.val).symm U.circuitDart).head = w.val :=
    U.physicalSections.2.2.2.1.trans (U.physicalSections.2.2.2.2.trans hw.symm)
  apply (mem_restoredTagPool code inside _ _ _ _).mpr
  refine ⟨?_,U.outputRestoredContact_admissible act w hw dir active t ht hret,hD,hRep,hIn,_,hB,hSite⟩
  change (fill input.sites input.exterior a.field) ∈ orientedDepthStubCandidates
    (turnDepthStub r v C.turn k (C.row k)
      (if reverse then reverseStub U.physicalScoringStub ω else U.physicalScoringStub))
    C.turn ω (transportSlabDepth v k (C.row k))
  rwa [hOut]

end RetainedContactChart.SlabContact

end Lorentz.Transport
