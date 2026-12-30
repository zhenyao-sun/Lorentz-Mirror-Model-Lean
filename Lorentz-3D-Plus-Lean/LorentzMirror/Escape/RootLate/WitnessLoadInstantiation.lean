import LorentzMirror.Escape.RootLate.WitnessRootGeometry
import LorentzMirror.Escape.RootLate.WitnessSelectedPorts
import LorentzMirror.Escape.RootLate.WitnessErasedArrival

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel LorentzMirror.Escape.RootLate
open LorentzMirror.Retention.ArrowGraph
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ e, V.cut e = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {b H : ℕ} (root ghost : Site d) (base : Site d → Prop)

variable {real : Finset (Site d)}
local notation "good" => groundAugmentedGood b H ghost base

variable (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "C" => B.physicalContactCompression flags known hW X.origin width
local notation "contacts" => B.physicalFaceContacts X.origin width

include hcut
set_option maxHeartbeats 600000 in
/-- On the original fair inactive slice, bound first-entry shortfall for
a nonempty selection of coded bad neighbours. Each selected face
contributes one unit on its actual physical ports. The energy coefficient
keeps the full witness current and both the real and outer face costs. -/
theorem selectedWitness_firstEntry_shortfall
    (hb : 0 < b) (hghost : root ≠ ghost)
    (hrealEq : real = (fullTileSupport b {root} H).filter base)
    (hvol : V.sites = rootTileSites b H width X.origin root)
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (points leafs : Finset (Site d)) (bad : Site d → Site d)
    (hpoints : points ⊆ fullTileSupport b {root,ghost} H) (hleafs : leafs ⊆ points)
    (hbadInj : Set.InjOn bad leafs)
    (hpair : ∀ x ∈ leafs, good x ∧ ¬ good (bad x) ∧ (tileGrid d).Adj x (bad x) ∧
      bad x ∈ fullTileSupport b {root,ghost} H)
    (Gnd : Site d → ℝ) (hground : ∀ x ∈ real, Gnd x = 0)
    (flow : (positiveTileLevel points).Edge → ℝ) (hflow : GoodEdgeSupport points good flow)
    (hdiv : ∀ x : (positiveTileLevel points).Vertex, x.val ∈ real →
      (positiveTileLevel points).divergence flow x = (if x.val ∈ leafs then 1 else 0) - Gnd x.val)
    (K M h α β : ℝ) (hK : 0 < K) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(d-1) ≤ K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[H] (GridLink.head (i.val,v)) ≠ root →
      K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) v.1).card)
    (hports : ∀ (x : real) a, K ≤ (Fintype.card (X.CompleteFace x a) : ℝ))
    (expand : X.Expands h)
    (coded selectedBad : Finset (Site d)) (hcode : leafs.image bad = coded)
    (hselection : selectedBad ⊆ coded) (hselected : selectedBad.Nonempty)
    (inside : Set (Site d)) (hinside : inside ⊆ (V.sites : Set (Site d)))
    (hcover : ∀ x ∈ selectedBad, (↑(cellSites (scaledCellCorner X.origin width x) width) :
      Set (Site d)) ⊆ inside)
    (p : ℝ) (k : ℕ) (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0) :
    let D := (8*(100+1280*(d:ℝ)^2/α^2)/β) * (M/(width:ℝ)^(d-1))
    let budget := 2*(2*((positiveTileLevel points).energy flow+(leafs.card:ℝ))*D +
      (leafs.card:ℝ)/(width:ℝ)^(d-1))
    let erased := B.erasedArrival inside
    let Hgraph := (C).graph
    let failures := Finset.univ.filter fun Q : Hgraph.AcyclicAssignments =>
      let P := (B.physicalContactAssignments flags known hW X.origin width).symm Q
      ¬ ∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ erased,
        ∀ z, EndsAt (eraseAt (P.val.next B.graph) erased) (source z).val (first z).val
    let event : Set (FairProfile V.sites ∅) :=
      (failures ×ˢ {J}).map (B.contactFairProfile flags known hW X.origin width)
    ((fairProfileLaw V.sites ∅ p)[event |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))]).toReal ≤
      4*budget*k/(selectedBad.card:ℝ)^2 := by
  classical
  intro D budget erased Hgraph failures event
  -- Match the decision procedure in the finite port-fibre sums.
  letI : DecidableEq ↥leafs := fun a b => Classical.propDecidable (a = b)
  let selected := Finset.univ.filter (fun x : leafs => bad x.val ∈ selectedBad)
  obtain ⟨hselcard,hselnear⟩ :=
    codedWitness_selection leafs bad hbadInj coded selectedBad hcode hselection
  let L := leafs.filter (· ∈ real)
  let R := leafs.filter (· ∉ real)
  have hL (x : L) : x.val ∈ leafs ∧ x.val ∈ real := Finset.mem_filter.mp x.property
  have hR (x : R) : x.val ∈ leafs ∧ x.val ∉ real := Finset.mem_filter.mp x.property
  have hg (x) (hx : x ∈ leafs) := witness_leaf_classification hb root ghost hghost base
    (hpoints (hleafs hx)) (hpair x hx).2.2.2 (hpair x hx).1
    (hpair x hx).2.1 (hpair x hx).2.2.1
  choose portI hportI using fun x : L => tileGrid_exists_port (hpair x.val (hL x).1).2.2.1
  have houter (x : R) := (hg x.val (hR x).1).2.2.resolve_left
    (fun he => (hR x).2 (hrealEq ▸ he.1))
  choose portO hportO using fun x : R => (houter x).2
  let axisI (x : L) := (portI x).1
  let sideI (x : L) := (portI x).2
  let axisO (x : R) := (portO x).1
  let sideO (x : R) := (portO x).2
  have hLreal : L ⊆ real := fun _ hx => (Finset.mem_filter.mp hx).2
  let owner : L ↪ real := ⟨fun x => ⟨x.val,hLreal x.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : real => z.val) he)⟩
  have hbadi (x : L) : GridLink.head ((owner x).val,(axisI x,sideI x)) ∉ real := by
    change GridLink.head (x.val,portI x) ∉ real
    rw [hportI,hrealEq]
    exact (hg x.val (hL x).1).2.1
  let I := Σ i : ↥L, X.CompleteFace (owner i) (axisI i)
  let labelI : I ↪ ↥contacts :=
    @witnessFaceContact d width _ V B hcut mark flags known hW A J real X hmark hknown
      (↥L) owner axisI sideI hbadi
  have hi (a : I) : B.graph.tail (labelI a).val ≠ none ∧ B.graph.head (labelI a).val ≠ none := by
    have ht : (tileParent b)^[H] (GridLink.head (a.1.val,portI a.1)) = root :=
      (hportI a.1).symm ▸ (hg a.1.val (hL a.1).1).1
    have hc : cellSites (scaledCellCorner X.origin width
        (GridLink.head ((owner a.1).val,(axisI a.1,sideI a.1)))) width ⊆ V.sites := by
      let S := cellSites (scaledCellCorner X.origin width (GridLink.head (a.1.val,portI a.1))) width
      have hs : S ⊆ rootTileSites b H width X.origin root :=
        neighborCell_subset_rootTileSites hb width X.origin root a.1.val (axisI a.1) (sideI a.1) ht
      exact (congrArg (fun region => S ⊆ region) hvol).mpr hs
    exact @witnessFaceContact_interior d width _ V B hcut mark flags known hW A J real X hmark hknown
      (↥L) owner axisI sideI hbadi a hc
  let corner (x : R) := scaledCellCorner X.origin width (bad x.val)
  have hgeo (x : R) (a : OuterFacePort width (axisO x)) :=
    artificialWitness_outerFace_geometry hb X.origin root ghost (bad x.val) x.val hghost
      (hg x.val (hR x).1).1 (houter x).1 (portO x) (hportO x) a
  have hcell (x : R) (a : OuterFacePort width (axisO x)) :
      (outerFaceDart (corner x) (sideO x) a).1 ∈ V.sites := by
    rw [hvol]
    exact (hgeo x a).1
  have hout (x : R) (a : OuterFacePort width (axisO x)) :
      (reverseState (outerFaceDart (corner x) (sideO x) a)).1 ∉ V.sites := by
    rw [hvol]
    exact (hgeo x a).2
  have hd (x y : R) (he : x ≠ y) : Disjoint (cellSites (corner x) width) (cellSites (corner y) width) :=
    scaledCellCorner_disjoint X.origin (NeZero.pos width)
      (fun hh => he (Subtype.ext (hbadInj (hR x).1 (hR y).1 hh)))
  let O := Σ i, OuterFacePort width (axisO i)
  let po : O ↪ ↥contacts := witnessOuterContact B X.origin corner axisO sideO hcell hout hd
  let label := B.graph.mixedContactEmbedding labelI po hi
    (witnessOuterContact_terminal B X.origin corner axisO sideO hcell hout hd)
  let N := (width:ℝ)^(d-1)
  let wi : I → ℝ := @witnessFaceWeight d width _ V B mark flags known A J real X (↥L) owner axisI
  let wo : O → ℝ := fun _ => 1/N
  let w : I ⊕ O → ℝ := Sum.elim wi wo
  have hmassR := witnessOuterWeight_moments (width := width) axisO
  have hIpos (x : L) : 0 < Fintype.card (X.CompleteFace (owner x) (axisI x)) :=
    Nat.cast_pos.mp (hK.trans_le (hports (owner x) (axisI x)))
  let left : L ↪ leafs := ⟨fun x => ⟨x.val,(hL x).1⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : leafs => z.val) he)⟩
  let right : R ↪ leafs := ⟨fun x => ⟨x.val,(hR x).1⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : leafs => z.val) he)⟩
  let ownerLeaf : I ⊕ O → ↥leafs :=
    Sum.elim (fun a => left a.1) (fun a => right a.1)
  have hunitI (x : L) : (∑ i : X.CompleteFace (owner x) (axisI x), wi ⟨x,i⟩) = 1 := by
    change (∑ _ : X.CompleteFace (owner x) (axisI x),
      (1:ℝ) / (Fintype.card (X.CompleteFace (owner x) (axisI x)) : ℝ)) = 1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hIpos x).ne')
  have hunitO (x : R) : (∑ i : OuterFacePort width (axisO x), wo ⟨x,i⟩) = 1 := by
    change (∑ _ : OuterFacePort width (axisO x), 1/N) = 1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_outerFacePort,Nat.cast_pow,mul_comm]
    have hn : (0:ℝ) < (width:ℝ)^(d-1) := pow_pos (Nat.cast_pos.mpr (NeZero.pos width)) _
    exact div_mul_cancel₀ _ hn.ne'
  have hunits (x : leafs) :
      (∑ a ∈ Finset.univ.filter (fun a => ownerLeaf a = x), w a) = 1 := by
    have hsplit :
        (∑ a ∈ Finset.univ.filter (fun a => ownerLeaf a = x), w a) =
        (∑ a ∈ Finset.univ.filter (fun a : I => left a.1 = x), wi a) +
        (∑ a ∈ Finset.univ.filter (fun a : O => right a.1 = x), wo a) := by
      simp only [Finset.sum_filter]
      exact Fintype.sum_sum_type _
    have hfI : (∑ a ∈ Finset.univ.filter (fun a : I => left a.1 = x), wi a) =
        if x ∈ Set.range left then 1 else 0 := by
      exact ArrowGraph.witnessPort_fibre_mass left wi hunitI x
    have hfO : (∑ a ∈ Finset.univ.filter (fun a : O => right a.1 = x), wo a) =
        if x ∈ Set.range right then 1 else 0 := by
      exact ArrowGraph.witnessPort_fibre_mass right wo hunitO x
    rw [hsplit,hfI,hfO]
    by_cases hx : x.val ∈ real
    · have hl : x ∈ Set.range left :=
        ⟨⟨x.val,Finset.mem_filter.mpr ⟨x.property,hx⟩⟩,Subtype.ext rfl⟩
      have hr : x ∉ Set.range right := by
        rintro ⟨y,he⟩
        exact (hR y).2 ((congrArg (fun z : leafs => z.val) he).symm ▸ hx)
      simp [hl,hr]
    · have hr : x ∈ Set.range right :=
        ⟨⟨x.val,Finset.mem_filter.mpr ⟨x.property,hx⟩⟩,Subtype.ext rfl⟩
      have hl : x ∉ Set.range left := by
        rintro ⟨y,he⟩
        exact hx ((congrArg (fun z : leafs => z.val) he) ▸ (hL y).2)
      simp [hl,hr]
  have hbadLoad (a : I ⊕ O) :
      let cell := cellSites (scaledCellCorner X.origin width (bad (ownerLeaf a).val)) width
      let s := B.travel (label a).val
      s.1 ∈ cell ∨ (reverseState s).1 ∈ cell := by
    cases a with
    | inl a =>
      let s := B.travel (labelI a).val
      change s.1 ∈ cellSites (scaledCellCorner X.origin width (bad a.1.val)) width ∨
        (reverseState s).1 ∈ cellSites (scaledCellCorner X.origin width (bad a.1.val)) width
      have he := @witnessFaceContact_touches_neighbor d width _ V B hcut mark flags known hW A J real X
        hmark hknown (↥L) owner axisI sideI hbadi a
      change s.1 ∈ cellSites (scaledCellCorner X.origin width (GridLink.head (a.1.val,portI a.1))) width ∨
        (reverseState s).1 ∈ cellSites (scaledCellCorner X.origin width (GridLink.head (a.1.val,portI a.1))) width at he
      rw [hportI] at he
      exact he
    | inr a =>
      have hb' := witnessOuterContact_bond B X.origin corner axisO sideO hcell hout hd a
      have hm : (outerFaceDart (corner a.1) (sideO a.1) a.2).1 ∈ cellSites (corner a.1) width :=
        a.2.val.site_mem_cell _ _
      rcases physicalBond_eq_iff.mp hb' with he | he
      · exact Or.inl (he ▸ hm)
      · exact Or.inr (he ▸ hm)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdu (u : (C).graph.OccupiedSite → ℝ) :
      (∑ a, w a * u (B.physicalContactSite flags known hW X.origin width (label a)))^2 ≤
        budget * (C).graph.supportGraph.edgeEnergy u := by
    have hLgood : L ⊆ points.filter good := fun x hx =>
      Finset.mem_filter.mpr ⟨hleafs (hL ⟨x,hx⟩).1,(hpair x (hL ⟨x,hx⟩).1).1⟩
    have houtside : ∀ x ∈ points, good x → x ∉ real → (tileParent b)^[H] x ∉ ({root} : Finset _) := by
      intro x _ hx hn hr
      have hr' := Finset.mem_singleton.mp hr
      have hx' := hx.resolve_right (fun he => hghost (hr'.symm.trans he))
      apply hn
      rw [hrealEq]
      exact Finset.mem_filter.mpr ⟨(mem_fullTileSupport_iff hb {root} H x).mpr hr,hx'⟩
    have hdiv' (x : (positiveTileLevel points).Vertex) (hx : x.val ∈ real) :
        (positiveTileLevel points).divergence flow x = (if x.val ∈ L then 1 else 0) - Gnd x.val := by
      simpa only [L,Finset.mem_filter,hx,and_true] using hdiv x hx
    have volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[H] x ∈ ({root} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner X.origin width x) width := by
      intro z hz
      rw [hvol] at hz
      exact (mem_rootTileSites_iff hb H width X.origin root z).mp hz
    have boundsOuter (i : real) (v : Port d)
        (hv : (tileParent b)^[H] (GridLink.head (i.val,v)) ∉ ({root} : Finset _)) :
        K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) v.1).card :=
      outer i v (fun he => hv (Finset.mem_singleton.mpr he))
    have boundsPorts (x : L) : K ≤ (Fintype.card (X.CompleteFace
        ⟨x.val,hLreal x.property⟩ (axisI x)) : ℝ) := hports (owner x) (axisI x)
    let E : ℝ := (C).graph.supportGraph.edgeEnergy u
    have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let KI : ℝ := 2*((positiveTileLevel points).energy flow + (L.card:ℝ))*D
    have hi' : (∑ a : I, wi a * u (B.physicalContactSite flags known hW X.origin width (labelI a)))^2 ≤ KI*E :=
      @witnessCompleteFaces_dual d width _ V B hcut mark flags known hW A J real X hmark hknown
        b H {root} points L good houtside hLgood hLreal Gnd hground flow hflow hdiv' axisI sideI hbadi
        volume K M h α β hK hM hmarks hα hβ hh hwidth shared boundsOuter boundsPorts expand u
    have hmix := B.graph.mixedContact_dual (I := I) (O := O) («contacts» := B.physicalFaceContacts X.origin width)
      (R := B.physicalReports flags known) (B.physicalContactFeasible flags known hW) labelI po hi
      (witnessOuterContact_terminal B X.origin corner axisO sideO hcell hout hd) wi wo KI u hi'
    rw [show (∑ a, (wo a)^2) = _ from hmassR.2,Fintype.card_coe] at hmix
    refine hmix.trans (mul_le_mul_of_nonneg_right ?_ hE)
    have hsI : (L.card:ℝ) ≤ leafs.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hsO : (R.card:ℝ) ≤ leafs.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    change 2*(KI+(R.card:ℝ)/N) ≤ budget
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add _ (div_le_div_of_nonneg_right hsO (by dsimp [N]; positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hsI _) (by norm_num)) hD
  have hw (a : I ⊕ O) : 0 ≤ w a := by
    cases a with
    | inl a => exact witnessFaceWeight_nonneg B flags known A J X owner axisI a
    | inr a => change 0 ≤ 1/N; positivity
  have hbudget : 0 ≤ budget := by
    have he : 0 ≤ (positiveTileLevel points).energy flow :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    dsimp only [budget]
    positivity
  let Index := {a : I ⊕ O // ownerLeaf a ∈ selected}
  let embed : Index ↪ ↥contacts := (Function.Embedding.subtype _).trans label
  have ⟨hmass, hselectedDual⟩ := (C).graph.supportGraph.selectedWitnessPorts_dual
    (fun a => B.physicalContactSite flags known hW X.origin width (label a)) ownerLeaf w
    selected budget hbudget hw hunits hdu
  have hm : (∑ a : Index, w a.val) = (selectedBad.card:ℝ) := by
    exact hmass.trans (congrArg (fun n : ℕ => (n:ℝ)) hselcard)
  have hmasspos : 0 < ∑ a : Index, w a.val := by
    rw [hm]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hselected)
  have hhit (P : B.ActiveCompletions flags known) (a : Index) :
      ∃ hit ∈ erased, P.val.Follows B.graph hit (embed a).val := by
    have hc := hcover (bad (ownerLeaf a.val).val) (hselnear (ownerLeaf a.val) a.property)
    exact B.witnessContact_has_erasedArrival_on_path P.val inside hinside (embed a).val
      ((hbadLoad a.val).imp (fun h => hc h) (fun h => hc h))
  have htail := B.inactiveSlice_few_contact_firstEntries_of_path_hit flags known hW X.origin width
    p J hpos embed (fun a => w a.val) budget k (fun a => hw a.val) hbudget hmasspos hselectedDual erased hhit
  simpa only [hm] using htail

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
