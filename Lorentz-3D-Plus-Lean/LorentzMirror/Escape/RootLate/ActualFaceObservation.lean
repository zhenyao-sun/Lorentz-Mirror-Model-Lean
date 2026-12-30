import LorentzMirror.Escape.RootLate.ContactPathTail
import LorentzMirror.Escape.RootLate.ActualFaceExterior
import LorentzMirror.Escape.RootLate.ActualRootTile

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

variable {d : ℕ}

/-- A finite observation region reads all oriented bonds touching it.
Its labels depend only on that physical region, independently of the
outer box, the retained height, and the fair path orientations. -/
noncomputable def touchingObservation (sites : Finset (Site d)) : Finset (State d) :=
  let out := sites ×ˢ (Finset.univ : Finset (Port d))
  out ∪ out.image reverseState

theorem mem_touchingObservation (sites : Finset (Site d)) (s : State d) :
    s ∈ touchingObservation sites ↔ s.1 ∈ sites ∨ (reverseState s).1 ∈ sites := by
  simp only [touchingObservation, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
    and_true, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    simpa only [reverseState_reverseState] using ha
  · intro hs
    exact ⟨reverseState s, hs, reverseState_reverseState s⟩

theorem touchingObservation_card_le (sites : Finset (Site d)) :
    (touchingObservation sites).card ≤ 2 * sites.card * Fintype.card (Port d) := by
  let out := sites ×ˢ (Finset.univ : Finset (Port d))
  calc
    _ ≤ out.card + (out.image reverseState).card := Finset.card_union_le _ _
    _ ≤ out.card + out.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [out, Finset.card_product]; ring

/-- The physical path count on a bounded observation region accepts
the complete ports of an interior face on either orientation. -/
theorem inactiveSlice_few_paths_touchingObservation
    {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts) (flags : ↥region → Bool)
    (known : ↥region → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)
    (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (sites : Finset (Site d)) (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (hkept : ∀ i, physicalBond (B.travel (label i).val) ∈ keptBonds region cuts)
    (hobs : ∀ i, (B.travel (label i).val).1 ∈ sites ∨
      (reverseState (B.travel (label i).val)).1 ∈ sites) :
    ((fairProfileLaw region cuts p)[
      {v | ¬ ObservesPaths (profileEnvironment region v.1) (keptBonds region cuts)
        (touchingObservation sites) (k+1)} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      4*K*k/(∑ i, w i)^2 :=
  B.inactiveSlice_few_face_contact_paths flags known hW origin width p J hpos label w
    (touchingObservation sites) K k hw hK hWpos hdual hkept
    (fun i => (mem_touchingObservation sites _).2 (hobs i))

end LorentzMirror.Escape.RootLate

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open scoped Classical

/-- A complete physical port issued from the observed level-j tile
is kept in every larger enclosing tile and touches the level-j
observation region in either fair orientation. -/
theorem levelCompleteFace_kept_and_touches {d width : ℕ} [NeZero width]
    {V : CutVolume d} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d)))
    (hcut : ∀ e, V.cut e = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {b j above : ℕ} (hb : 3 ≤ b) (ha : 0 < above)
    (hvol : V.sites = rootTileSites b (above+j) width X.origin 0)
    {i : real} {axis : Fin d} (a : X.CompleteFace i axis) (side : Bool)
    (hi : (tileParent b)^[j] i.val = (fun _ => (b : ℤ)^above/2)) :
    let sites := rootTileSites b j width X.origin (fun _ => (b : ℤ)^above/2)
    let s := B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val
    physicalBond s ∈ keptBonds V.sites ∅ ∧ s ∈ touchingObservation sites := by
  intro sites s
  have hc : cellSites (X.corner i) width ⊆ sites := fun z hz =>
    (mem_rootTileSites_iff (by omega) j width X.origin _ z).2
      ⟨i.val, Finset.mem_singleton.mpr hi, hz⟩
  have hn : (reverseState (X.faceDart a side)).1 ∈ V.sites := by
    let arrival := (reverseState (X.faceDart a side)).1
    apply Eq.mpr (congrArg (fun R : Finset (Site d) => arrival ∈ R) hvol)
    exact neighborCell_subset_rootTileSites (by omega) width X.origin 0 i.val axis side
      (centralObservation_neighbor_ancestor hb ha i.val (axis,side) hi)
      (completeFace_arrival_mem_neighbor B flags known A J X a side)
  have hh := X.completeFaceContact_kept_and_visits B hcut flags known hW A J
    hmark hknown a side sites hc hn
  exact ⟨hh.1, (mem_touchingObservation sites s).2 hh.2⟩

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
