import LorentzMirror.Moments.PhysicalCellMeans

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open scoped BigOperators Classical
variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)
    {F : Type*} [Fintype F]

/-- Exact physical shared ports of the ordered pair of retained cells. -/
noncomputable def sharedPorts (i j : real) (axis : Fin d) : Finset (FacePort axis B) :=
  V.completeFacePorts ω (X.inside i) axis ∩ V.completeFacePorts ω (X.inside j) axis

/-- All interior face differences, compared simultaneously to the
physical jump energy using the two families of nearest marks. -/
theorem interiorFaceMeans_charge (left right : F → real) (axis : F → Fin d)
    (neighbor : ∀ f, X.corner (right f) = faceNeighbor (X.corner (left f)) (axis f) B)
    (unique : Function.Injective (fun f => (left f, axis f)))
    (K : ℝ) (hK : 0 < K) (ports : ∀ f, K ≤ (X.sharedPorts (left f) (right f) (axis f)).card)
    (u : V.Interior ω X.core → ℝ) {C₀ : ℝ}
    (budget : V.FaceJumpBudget ω mark X.corners X.corners_inside u C₀) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    (∑ f, (X.mean u (left f) - X.mean u (right f))^2) ≤
      (3 / K) * (2 * (8 * (X.maxMarks : ℝ) +
        128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) + 4) *
        C₀ := by
  classical
  let P (f : F) := ↥(X.sharedPorts (left f) (right f) (axis f))
  let A := Σ f, P f
  let L (a : A) := a.2.val.val
  have haxis (a : A) : (L a).axis = axis a.1 := a.2.val.property
  have hcL (a : A) : V.CompleteLine ω (X.inside (left a.1)) (L a) :=
    (V.mem_completeFacePorts ω _ _ _).mp (Finset.mem_inter.mp a.2.property).1
  have hcR (a : A) : V.CompleteLine ω (X.inside (right a.1)) (L a) :=
    (V.mem_completeFacePorts ω _ _ _).mp (Finset.mem_inter.mp a.2.property).2
  let tagL (a : A) : Σ i, X.Lines i := ⟨left a.1, ⟨L a, hcL a⟩⟩
  let tagR (a : A) : Σ i, X.Lines i := ⟨right a.1, ⟨L a, hcR a⟩⟩
  have hpair : Function.Injective (fun a : A => (X.corner (left a.1), L a)) := by
    rintro ⟨f,p⟩ ⟨g,q⟩ he
    have hl : left f = left g := X.corner_injective (congrArg Prod.fst he)
    have hl' : L ⟨f,p⟩ = L ⟨g,q⟩ := congrArg Prod.snd he
    have ha : axis f = axis g :=
      (haxis ⟨f,p⟩).symm.trans ((congrArg CellLine.axis hl').trans (haxis ⟨g,q⟩))
    have hfg : f = g := unique (Prod.ext hl ha)
    subst g
    exact congrArg (Sigma.mk f) (Subtype.ext (Subtype.ext hl'))
  have htagL : Function.Injective tagL := fun _ _ he =>
    hpair (Prod.ext (congrArg (fun z : Σ i, X.Lines i => X.corner z.1) he)
      (congrArg (fun z : Σ i, X.Lines i => z.2.val) he))
  have htagR : Function.Injective tagR := by
    intro a b he
    have hL : L a = L b := congrArg (fun z : Σ i, X.Lines i => z.2.val) he
    have ha : axis a.1 = axis b.1 :=
      (haxis a).symm.trans ((congrArg CellLine.axis hL).trans (haxis b))
    have hc := congrArg (fun z : Σ i, X.Lines i => X.corner z.1) he
    change X.corner (right a.1) = X.corner (right b.1) at hc
    rw [neighbor, neighbor, ha] at hc
    have hs : X.corner (left a.1) = X.corner (left b.1) := by
      funext k
      exact add_right_cancel (congrFun hc k)
    exact hpair (Prod.ext hs hL)
  let lv (a : A) := X.outwardVertex (left a.1) (tagL a).2 true
  let rv (a : A) := X.outwardVertex (right a.1) (tagR a).2 false
  have hleft := X.faceEndpoint_charge_on ⟨tagL, htagL⟩ (fun _ => true) u budget.toLineJumpBudget hh expand
  have hright := X.faceEndpoint_charge_on ⟨tagR, htagR⟩ (fun _ => false) u budget.toLineJumpBudget hh expand
  let l (a : A) := outerMark (L a) mark (X.marks_nonempty (tagL a).2) true
  let r (a : A) := outerMark (L a) mark (X.marks_nonempty (tagR a).2) false
  have hrc (a : A) : faceNeighbor (X.corner (left a.1)) (L a).axis B ∈ X.corners := by
    rw [haxis, ← neighbor]; exact X.corner_mem _
  have hcR' (a : A) : V.CompleteLine ω (X.corners_inside _ (hrc a)) (L a) := by
    simpa only [haxis, ← neighbor] using hcR a
  have hr (a : A) : mark ((L a).site (faceNeighbor (X.corner (left a.1)) (L a).axis B) (r a)) = true := by
    simpa only [haxis, ← neighbor] using outerMark_isMarked (L a) mark (X.marks_nonempty (tagR a).2) false
  have hbr (a : A) (k : Fin B) (hk : k < r a) :
      mark ((L a).site (faceNeighbor (X.corner (left a.1)) (L a).axis B) k) = false := by
    simpa only [haxis, ← neighbor] using outerMark_blank_negative (L a) mark (X.marks_nonempty (tagR a).2) k hk
  have henergy := sharedFaces_cellMean_charge V ω mark X.corners X.corners_inside
    (fun f => X.corner (left f)) L hpair (fun f => X.corner_mem (left f)) hrc
    X.corners_disjoint hcL hcR' l r
    (fun a => outerMark_isMarked (L a) mark (X.marks_nonempty (tagL a).2) true) hr
    (fun a => outerMark_blank_positive (L a) mark (X.marks_nonempty (tagL a).2))
    hbr X.blank u budget (fun f => X.mean u (left f)) (fun f => X.mean u (right f)) K hK
    (fun f => by simpa only [P, Fintype.card_coe] using ports f)
  have heq (a : A) : V.markedLineVertex ω mark X.corners X.corners_inside (hrc a)
      (L a) (hcR' a) (r a) (hr a) = rv a := by
    apply Subtype.ext
    apply Subtype.ext
    change (L a).site (faceNeighbor (X.corner (left a.1)) (L a).axis B) (r a) =
      (L a).site (X.corner (right a.1)) (r a)
    rw [haxis, neighbor]
  simp only [heq] at henergy
  change _ ≤ (3 / K) * ((∑ a : A, ((X.mean u (left a.1) - u (lv a))^2 +
    (u (rv a) - X.mean u (right a.1))^2)) + 4 * _) at henergy
  let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 *
    X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
  let E := C₀
  change (∑ a : A, (u (lv a) - X.mean u (left a.1))^2) ≤ Q * E at hleft
  change (∑ a : A, (u (rv a) - X.mean u (right a.1))^2) ≤ Q * E at hright
  rw [Finset.sum_add_distrib] at henergy
  calc
    _ ≤ (3 / K) * ((∑ a : A, (u (lv a) - X.mean u (left a.1))^2) +
        (∑ a : A, (u (rv a) - X.mean u (right a.1))^2) + 4 * E) := by
      simpa only [sub_sq_comm (X.mean u (left _))] using henergy
    _ ≤ (3 / K) * (Q * E + Q * E + 4 * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hleft hright) le_rfl) (by positivity)
    _ = _ := by change _ = (3 / K) * (2 * Q + 4) * E; ring

/-- The same comparison using the full physical jump energy. -/
theorem interiorFaceMeans_energy (left right : F → real) (axis : F → Fin d)
    (neighbor : ∀ f, X.corner (right f) = faceNeighbor (X.corner (left f)) (axis f) B)
    (unique : Function.Injective (fun f => (left f, axis f)))
    (K : ℝ) (hK : 0 < K) (ports : ∀ f, K ≤ (X.sharedPorts (left f) (right f) (axis f)).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    (∑ f, (X.mean u (left f) - X.mean u (right f))^2) ≤
      (3 / K) * (2 * (8 * (X.maxMarks : ℝ) +
        128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2) + 4) *
        (V.directed ω X.core O).energy u := by
  exact X.interiorFaceMeans_charge left right axis neighbor unique K hK ports u (V.totalFaceJumpBudget ω mark X.corners X.corners_inside O u)
    hh expand

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
