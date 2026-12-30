import LorentzMirror.Moments.PhysicalInteriorFaces

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open scoped BigOperators Classical
variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)
    {F : Type*} [Fintype F]

/-- For each exterior face with a fixed sign, the physical ground
energy pays for the squared means of all its incident cells.
The final dart on a complete row is the actual terminating dart. -/
theorem exteriorFaceMeans_charge (cell : F → real) (axis : F → Fin d) (side : Bool)
    (unique : Function.Injective (fun f => (cell f, axis f)))
    (endTest : ∀ f (L : FacePort (axis f) B) (k : Fin B),
      (if side then k.val + 1 = B else k.val = 0) →
        V.IsTerminated (V.lineDart (X.inside (cell f)) L.val k side))
    (K : ℝ) (hK : 0 < K)
    (ports : ∀ f, K ≤ (V.completeFacePorts ω (X.inside (cell f)) (axis f)).card)
    (u : V.Interior ω X.core → ℝ) {C₀ : ℝ}
    (budget : V.FaceJumpBudget ω mark X.corners X.corners_inside u C₀) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    (∑ f, (X.mean u (cell f))^2) ≤
      (2 / K) * ((8 * (X.maxMarks : ℝ) +
        128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) + 2) *
        C₀ := by
  classical
  let P (f : F) := ↥(V.completeFacePorts ω (X.inside (cell f)) (axis f))
  let A := Σ f, P f
  let L (a : A) := a.2.val.val
  have haxis (a : A) : (L a).axis = axis a.1 := a.2.val.property
  have hc (a : A) : V.CompleteLine ω (X.inside (cell a.1)) (L a) :=
    (V.mem_completeFacePorts ω _ _ _).mp a.2.property
  let tag (a : A) : Σ i, X.Lines i := ⟨cell a.1, ⟨L a, hc a⟩⟩
  have hp : Function.Injective (fun a : A => (X.corner (cell a.1), L a)) := by
    rintro ⟨f,p⟩ ⟨g,q⟩ he
    have hl : cell f = cell g := X.corner_injective (congrArg Prod.fst he)
    have hl' : L ⟨f,p⟩ = L ⟨g,q⟩ := congrArg Prod.snd he
    have ha : axis f = axis g :=
      (haxis ⟨f,p⟩).symm.trans ((congrArg CellLine.axis hl').trans (haxis ⟨g,q⟩))
    have hfg : f = g := unique (Prod.ext hl ha)
    subst g
    exact congrArg (Sigma.mk f) (Subtype.ext (Subtype.ext hl'))
  have htag : Function.Injective tag := fun _ _ he =>
    hp (Prod.ext (congrArg (fun z : Σ i, X.Lines i => X.corner z.1) he)
      (congrArg (fun z : Σ i, X.Lines i => z.2.val) he))
  choose idx N hzero hend hnext hblank using
    (fun a : A => outerMark_boundaryInterval (L a) mark (X.marks_nonempty (tag a).2) side)
  have hm (a : A) : mark ((L a).site (X.corner (cell a.1)) (idx a 0)) = true := by
    rw [hzero]
    exact outerMark_isMarked (L a) mark (X.marks_nonempty (tag a).2) side
  have ht (a : A) : V.IsTerminated (V.lineDart (X.inside (cell a.1)) (L a) (idx a (N a)) side) :=
    endTest a.1 a.2.val _ (hend a)
  have henergy := boundaryFaces_cellMean_charge V ω mark X.corners X.corners_inside
    (fun f => X.corner (cell f)) L (fun _ => side) (fun _ _ h => hp (congrArg (fun z : Site d × CellLine d B × Bool => (z.1,z.2.1)) h)) (fun f => X.corner_mem (cell f)) X.corners_disjoint
    hc idx N hm hnext hblank X.blank ht u budget (fun f => X.mean u (cell f)) K hK
    (fun f => by simpa only [P, Fintype.card_coe] using ports f)
  have heq (a : A) : V.markedLineVertex ω mark X.corners X.corners_inside (X.corner_mem (cell a.1))
      (L a) (hc a) (idx a 0) (hm a) = X.outwardVertex (cell a.1) (tag a).2 side := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg ((L a).site (X.corner (cell a.1))) (hzero a)
  simp only [heq] at henergy
  let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 *
    X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
  let E := C₀
  have he := X.faceEndpoint_charge_on ⟨tag, htag⟩ (fun _ => side) u budget.toLineJumpBudget hh expand
  calc
    _ ≤ (2 / K) * ((∑ a : A, (u (X.outwardVertex (cell a.1) (tag a).2 side)
        - X.mean u (cell a.1))^2) + 2 * E) := by
      simpa only [sub_sq_comm (X.mean u (cell _))] using henergy
    _ ≤ (2 / K) * (Q * E + 2 * E) :=
      mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)
    _ = _ := by change _ = (2 / K) * (Q + 2) * E; ring

/-- The same comparison using the full physical jump energy. -/
theorem exteriorFaceMeans_energy (cell : F → real) (axis : F → Fin d) (side : Bool)
    (unique : Function.Injective (fun f => (cell f, axis f)))
    (endTest : ∀ f (L : FacePort (axis f) B) (k : Fin B),
      (if side then k.val + 1 = B else k.val = 0) →
        V.IsTerminated (V.lineDart (X.inside (cell f)) L.val k side))
    (K : ℝ) (hK : 0 < K)
    (ports : ∀ f, K ≤ (V.completeFacePorts ω (X.inside (cell f)) (axis f)).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    (∑ f, (X.mean u (cell f))^2) ≤
      (2 / K) * ((8 * (X.maxMarks : ℝ) +
        128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) + 2) *
        (V.directed ω X.core O).energy u := by
  exact X.exteriorFaceMeans_charge cell axis side unique endTest K hK ports u (V.totalFaceJumpBudget ω mark X.corners X.corners_inside O u)
    hh expand

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
