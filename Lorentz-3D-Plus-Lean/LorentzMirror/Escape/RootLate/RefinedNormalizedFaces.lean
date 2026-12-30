import LorentzMirror.Escape.RootLate.RefinedFaceLegs

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.ArrowGraph
open LorentzMirror.Escape.RootLate
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ b, V.cut b = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "ω" => B.extendField (B.complete A.val J.val)
local notation "contacts" => B.physicalFaceContacts X.origin width
local notation "FEASIBLE" => B.physicalContactFeasible flags known hW
local notation "C" => B.physicalContactCompression flags known hW X.origin width

include hcut

/-- The actual uniformly averaged midpoint tests differ from their
marked cell means by the normalized face error. All hypotheses about
the chosen sample are geometric and do not involve the potential. -/
theorem normalized_refined_face_error
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {X₀ : Type*} [Fintype X₀] {I : X₀ → Type*} [∀ x, Fintype (I x)]
    (owner : X₀ → real) (tag : (Σ x, I x) ↪ Σ i, X.Lines i)
    (htag : ∀ a, (tag a).1 = owner a.1)
    (side : (Σ x, I x) → Bool) (port : (Σ x, I x) ↪ ↥contacts)
    (hport : ∀ a, physicalBond (B.travel (port a).val) =
      physicalBond ((tag a).2.val.site (X.corner (tag a).1)
        (if side a then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0),
          ((tag a).2.val.axis,side a)))
    (K M h α β : ℝ) (hK : 0 < K) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(d-1) ≤ K)
    (hports : ∀ x, K ≤ (Fintype.card (I x) : ℝ))
    (expand : X.Expands h) (u : (C).graph.OccupiedSite → ℝ) :
    let face x := (∑ i, u (B.physicalContactSite flags known hW X.origin width (port ⟨x,i⟩))) /
      (Fintype.card (I x) : ℝ)
    let E := (C).graph.supportGraph.edgeEnergy u
    let D := (8 * (100 + 1280*(d : ℝ)^2 / α^2)/β) * (M/(width : ℝ)^(d-1))
    (∑ x, (face x - X.refinedMean B flags known hW A J u (owner x))^2) ≤ D*E := by
  intro face E D
  have hh' : 0 < h := (mul_pos hα (by linarith)).trans_le hh
  let w : V.Interior ω X.core → ℝ := B.contactMarkedPotential flags known hW X.origin width u
  let U := (C).graph.extendOccupied u
  let markValue (a : Σ x, I x) := w (X.outwardVertex (tag a).1 (tag a).2 (side a))
  let faceValue (a : Σ x, I x) := u (B.physicalContactSite flags known hW X.origin width (port a))
  have hlegChoice (a : Σ x, I x) : ∃ before : Bool,
      (if before then (C).graph.tail (ContactCompression.arrive FEASIBLE (port a))
        else (C).graph.head (ContactCompression.depart FEASIBLE (port a))) =
          some (.inl (X.outwardVertex (tag a).1 (tag a).2 (side a)).val.val) := by
    obtain ⟨c,b,hb,he⟩ := X.completeFaceLeg B hcut flags known hW A J hmark hknown
      (tag a).1 (tag a).2 (side a)
    have hc : c = port a := Subtype.ext (B.physicalBond_travel_injective (hb.trans (hport a).symm))
    subst c
    exact ⟨b,he⟩
  choose before hnear using hlegChoice
  let edge (a : Σ x, I x) := if before a then ContactCompression.arrive FEASIBLE (port a)
    else ContactCompression.depart FEASIBLE (port a)
  have hterm (a : Σ x, I x) :
      U (.inr (port a).val) = faceValue a :=
    (C).graph.extendOccupied_eq u (B.physicalContactSite flags known hW X.origin width (port a))
  have hdrop (a : Σ x, I x) :
      (faceValue a-markValue a)^2 =
        (grounded U ((C).graph.tail (edge a)) - grounded U ((C).graph.head (edge a)))^2 := by
    cases hb : before a with
    | false =>
      have hl : (C).graph.head (edge a) = some (.inl (X.outwardVertex (tag a).1 (tag a).2 (side a)).val.val) :=
        by simpa only [edge,hb,Bool.false_eq_true,ite_false] using hnear a
      have ht : (C).graph.tail (edge a) = some (.inr (port a).val) := by
        simp only [edge,hb,Bool.false_eq_true,ite_false]
        exact ContactCompression.depart_tail FEASIBLE (port a)
      rw [ht,hl]
      change (faceValue a-markValue a)^2 = (U (.inr (port a).val)-markValue a)^2
      rw [hterm]
    | true =>
      have ht : (C).graph.tail (edge a) = some (.inl (X.outwardVertex (tag a).1 (tag a).2 (side a)).val.val) :=
        by simpa only [edge,hb,ite_true] using hnear a
      have hl : (C).graph.head (edge a) = some (.inr (port a).val) := by
        simp only [edge,hb,ite_true]
        exact ContactCompression.arrive_head FEASIBLE (port a)
      rw [ht,hl]
      change (faceValue a-markValue a)^2 = (markValue a-U (.inr (port a).val))^2
      rw [hterm,sub_sq_comm]
  let Q := 8 * (X.maxMarks : ℝ) + 128*(d : ℝ)^2*X.maxMarks*(X.maxMarks+1 : ℝ)^2/h^2
  have hmarkErr := X.faceEndpoint_charge_on tag side w
    (X.refinedFaceJumpBudget B hcut flags known hW A J hmark hknown u).toLineJumpBudget hh' expand
  have hlocal : (∑ x, ∑ a, (markValue ⟨x,a⟩ - X.refinedMean B flags known hW A J u (owner x))^2) ≤
      (8*Q)*E := by
    rw [← Fintype.sum_sigma']
    change (∑ a : Σ x,I x, (markValue a - X.mean w (owner a.1))^2) ≤ _
    simp_rw [← htag]
    exact hmarkErr.trans_eq (by dsimp only [Q,E]; ring)
  have hlegs : (∑ x, ∑ i, (faceValue ⟨x,i⟩-markValue ⟨x,i⟩)^2) ≤ 2*E := by
    rw [← Fintype.sum_sigma']
    simp_rw [hdrop]
    have he := B.graph.faceLeg_energy_charge FEASIBLE port before U
    have hp := (B.physicalContactAssignments flags known hW X.origin width) (Classical.choice hW)
    exact he.trans_eq (congrArg (fun z : ℝ => 2*z) ((C).graph.extendOccupied_energy hp.val u))
  have hnorm := normalized_face_error_of_legs (fun x i => faceValue ⟨x,i⟩) (fun x i => markValue ⟨x,i⟩)
    (fun x => X.refinedMean B flags known hW A J u (owner x)) K (8*Q) E hK hports hlegs hlocal
  change (∑ x, (face x - X.refinedMean B flags known hW A J u (owner x))^2) ≤ D*E
  apply hnorm.trans
  have hcoef := retainedComparisonCoefficient_le d width M X.maxMarks h α β K hM
    (Nat.cast_nonneg _) hmarks hα hβ hK hh hwidth (NeZero.pos _)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  apply mul_le_mul_of_nonneg_right _ hE
  calc
    _ ≤ (8*(10*Q+20))/K := div_le_div_of_nonneg_right (by nlinarith only [hQ]) hK.le
    _ = 8*((10*Q+20)/K) := by ring
    _ ≤ 8 * (((100 + 1280*(d : ℝ)^2/α^2)/β) * (M/(width : ℝ)^(d-1))) := by
      exact mul_le_mul_of_nonneg_left hcoef (by norm_num : (0:ℝ) ≤ 8)
    _ = D := by dsimp only [D]; ring

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
