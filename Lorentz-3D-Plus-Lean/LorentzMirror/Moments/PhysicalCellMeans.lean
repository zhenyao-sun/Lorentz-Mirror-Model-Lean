import LorentzMirror.Moments.SelectedFaceCharge
import LorentzMirror.Moments.FullCellExpansion
import LorentzMirror.Moments.ProjectionPhysicalGrid

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators

/-- The deterministic cell tests used in the physical mean comparison.
Line labels are all complete lines of the cell. -/
structure PhysicalCellMeans {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (mark : Site d → Bool) (B : ℕ) [NeZero B] (real : Finset (Site d)) where
  origin : Site d
  inside : ∀ i : real, cellSites (scaledCellCorner origin B i.val) B ⊆ V.sites
  markCount : ∀ (i : real) (L : CellLine d B),
    V.CompleteLine ω (inside i) L → ℕ
  marks : ∀ (i : real) (L : CellLine d B) (p : V.CompleteLine ω (inside i) L),
    (lineMarks (c := scaledCellCorner origin B i.val) L mark).card = markCount i L p + 1
  maxMarks : ℕ
  count_le : ∀ i L p, markCount i L p ≤ maxMarks
  blank : ∀ x, mark x = false → ω x = Matching.straight d

namespace PhysicalCellMeans

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

abbrev corner (i : real) := scaledCellCorner X.origin B i.val

noncomputable def corners : Finset (Site d) := real.image (scaledCellCorner X.origin B)

theorem corner_mem (i : real) : X.corner i ∈ X.corners :=
  Finset.mem_image_of_mem _ i.property

theorem corner_injective : Function.Injective X.corner :=
  fun _ _ h => Subtype.ext (scaledCellCorner_injective X.origin (NeZero.pos B) h)

theorem corners_inside : ∀ c ∈ X.corners, cellSites c B ⊆ V.sites := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  exact X.inside ⟨x,hx⟩

theorem corners_disjoint : ∀ c ∈ X.corners, ∀ c' ∈ X.corners, c ≠ c' →
    Disjoint (cellSites c B) (cellSites c' B) := by
  intro c hc c' hc' hne
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc'
  exact scaledCellCorner_disjoint X.origin (NeZero.pos B) (fun h => hne (congrArg _ h))

abbrev Lines (i : real) := {L : CellLine d B // V.CompleteLine ω (X.inside i) L}

noncomputable instance (i : real) : Fintype (X.Lines i) := Fintype.ofFinite _

noncomputable abbrev core := V.retainedCore ω mark X.corners X.corners_inside

def point {i : real} (L : X.Lines i) :=
  (lineMarks (c := X.corner i) L.val mark).orderEmbOfFin (X.marks i L.val L.property)

theorem marks_nonempty {i : real} (L : X.Lines i) :
    (lineMarks (c := X.corner i) L.val mark).Nonempty :=
  Finset.card_pos.mp (by rw [X.marks i L.val L.property]; omega)

abbrev Contacts (i : real) :=
  MarkedContact (fun _ => X.corner i) (fun L : X.Lines i => L.val) (fun L k => X.point L k)

noncomputable instance (i : real) : Fintype (X.Contacts i) := Fintype.ofFinite _

/-- The marked-contact expansion test in the physical retained cell. -/
def Expands (h : ℝ) : Prop :=
  ∀ i (S : Finset (X.Lines i)), 2 * S.card ≤ Fintype.card (X.Lines i) →
    h * (S.card : ℝ) ≤ (contactBoundary (fun e : X.Contacts i => e.val.1.1)
      (fun e : X.Contacts i => e.val.2.1) S).card

noncomputable def vertex (i : real) (L : X.Lines i) (k : Fin B)
    (hk : mark (L.val.site (X.corner i) k) = true) : V.Interior ω X.core :=
  V.markedLineVertex ω mark X.corners X.corners_inside (X.corner_mem i)
    L.val L.property k hk

noncomputable def mean (u : V.Interior ω X.core → ℝ) (i : real) : ℝ :=
  (∑ L : X.Lines i,
    (∑ j, u (X.vertex i L (X.point L j) (lineMarks_isMarked L.val mark (X.marks i L.val L.property) j))) /
      (X.markCount i L.val L.property + 1 : ℝ)) / Fintype.card (X.Lines i)

noncomputable def outwardVertex (i : real) (L : X.Lines i) (side : Bool) : V.Interior ω X.core :=
  X.vertex i L (outerMark L.val mark (X.marks_nonempty L) side)
    (outerMark_isMarked L.val mark (X.marks_nonempty L) side)

theorem faceEndpoint_charge_on {A : Type*} [Fintype A]
    (tag : A ↪ (Σ i, X.Lines i)) (side : A → Bool)
    (u : V.Interior ω X.core → ℝ) {C₀ : ℝ}
    (budget : V.LineJumpBudget ω mark X.corners X.corners_inside u C₀)
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h) :
    (∑ a, (u (X.outwardVertex (tag a).1 (tag a).2 (side a)) - X.mean u (tag a).1)^2) ≤
      (8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) *
        C₀ := by
  classical
  have hex (a : A) : outerMark (tag a).2.val mark (X.marks_nonempty (tag a).2) (side a) ∈
      Set.range (X.point (tag a).2) := by
    change _ ∈ Set.range ((lineMarks (c := X.corner (tag a).1) (tag a).2.val mark).orderEmbOfFin (X.marks (tag a).1 (tag a).2.val (tag a).2.property))
    rw [Finset.range_orderEmbOfFin]
    exact (mem_lineMarks (tag a).2.val mark _).mpr
      (outerMark_isMarked (tag a).2.val mark (X.marks_nonempty (tag a).2) (side a))
  let pick (a : A) := (hex a).choose
  have hp (a : A) := (hex a).choose_spec
  have hb := actualFaceMarkSubset_charge V ω mark X.corner X.corner_injective X.corners X.corner_mem
    X.corners_inside X.corners_disjoint (fun i (j : X.Lines i) => j.val) (fun _ _ _ => Subtype.ext)
    (fun _ j => j.property) X.blank (fun i L => X.markCount i L.val L.property)
    (fun i L => X.marks i L.val L.property) X.maxMarks (fun i L => X.count_le i L.val L.property)
    tag pick u budget hh expand
  have hv (a : A) :
      X.vertex (tag a).1 (tag a).2 (X.point (tag a).2 (pick a))
        (lineMarks_isMarked (tag a).2.val mark (X.marks _ _ _) (pick a)) =
        X.outwardVertex (tag a).1 (tag a).2 (side a) := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg ((tag a).2.val.site (X.corner (tag a).1)) (hp a)
  change (∑ a, (u (X.vertex (tag a).1 (tag a).2 (X.point (tag a).2 (pick a)) _) - X.mean u (tag a).1)^2) ≤ _ at hb
  simpa only [hv] using hb

/-- The same comparison using the full physical jump energy. -/
theorem faceEndpoint_charge {A : Type*} [Fintype A]
    (tag : A ↪ (Σ i, X.Lines i)) (side : A → Bool)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ)
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h) :
    (∑ a, (u (X.outwardVertex (tag a).1 (tag a).2 (side a)) - X.mean u (tag a).1)^2) ≤
      (8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) *
        (V.directed ω X.core O).energy u := by
  exact X.faceEndpoint_charge_on tag side u (V.totalLineJumpBudget ω mark X.corners X.corners_inside O u)
    hh expand

end PhysicalCellMeans
end LorentzMirror.Moments.CutVolume
