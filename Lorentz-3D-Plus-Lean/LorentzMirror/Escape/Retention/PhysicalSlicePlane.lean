import LorentzMirror.Escape.Retention.ClippedPhysicalIncompletePlane
import LorentzMirror.Escape.Retention.CompleteLinePhysicalActivity
import LorentzMirror.Moments.FullCellExpansion
import LorentzMirror.Escape.Retention.ClippedTripleGeometry

namespace LorentzMirror.Retention

open LorentzMirror.Moments.CutVolume ClippedUnionExterior
open scoped Classical BigOperators

variable {d k B : ℕ} [NeZero B]

/-- The anchor of the physical two-plane through a fixed line. Both
varying coordinates start at the elementary cell's lower face. -/
def physicalSlicePlaneOrigin (corner : Site d) (frame : Fin k ⊕ Bool ≃ Fin d)
    (L : CellLine d B) : Site d :=
  fun i => corner i + if i = frame (.inr false) ∨ i = frame (.inr true) then 0 else (L.base i).val

/-- Every initial probe site of the corresponding physical plane is
in the elementary cell, including at an outer face. -/
theorem physicalSlicePlaneStart_mem_cell (corner : Site d) (frame : Fin k ⊕ Bool ≃ Fin d)
    (L : CellLine d B) (u : Fin B × Fin B) :
    probePlaneStart frame (physicalSlicePlaneOrigin corner frame L) u ∈ cellSites corner B := by
  apply mem_cellSites_iff_coordinates.mpr
  intro i
  rcases h : frame.symm i with j | t
  · have hne (b : Bool) : i ≠ frame (.inr b) := by
      intro he
      rw [he,frame.symm_apply_apply] at h
      cases h
    have ht := (L.base i).isLt
    simp [probePlaneStart,probePlaneFrame,physicalSlicePlaneOrigin,h,hne]
  · have hi : i = frame (.inr t) := (frame.apply_symm_apply i).symm.trans (congrArg frame h)
    subst i
    cases t
    · have ht := u.2.isLt
      simp [probePlaneStart,probePlaneFrame,physicalSlicePlaneOrigin]
    · have ht := u.1.isLt
      simp [probePlaneStart,probePlaneFrame,physicalSlicePlaneOrigin]

theorem incomingPlaneRow_eq_completeLineOrigin (corner : Site d) (frame : Fin k ⊕ Bool ≃ Fin d)
    (L : CellLine d B) (hL : L.axis = frame (.inr false)) (u : Fin B) :
    (incomingPlaneRow frame (physicalSlicePlaneOrigin corner frame L) u).val =
      completeLineOrigin corner
        (CellLine.atOffset (frame (.inr true)) (Function.update L.base L.axis u)) := by
  let side := frame (.inr false)
  let forward := frame (.inr true)
  have hne : side ≠ forward := fun h => by cases frame.injective h
  funext i
  by_cases hs : i = side
  · subst i
    simp [incomingPlaneRow,completeLineOrigin,physicalSlicePlaneOrigin,CellLine.atOffset,hL,
      side,forward,hne,Port.displacement]
  · by_cases hf : i = forward
    · subst i
      simp [incomingPlaneRow,completeLineOrigin,physicalSlicePlaneOrigin,CellLine.atOffset,hL,
        side,forward,Ne.symm hne,Port.displacement]
    · simp [incomingPlaneRow,completeLineOrigin,physicalSlicePlaneOrigin,CellLine.atOffset,hL,
        side,forward,hs,hf,Port.displacement]

/-- The physical incoming rows of the probe plane are injectively
indexed by their transverse cell offsets. -/
theorem incomingPlaneRow_injective (frame : Fin k ⊕ Bool ≃ Fin d) (origin : Site d) :
    Function.Injective (incomingPlaneRow (B := B) frame origin) := by
  intro a b h
  have he := congrArg (fun x => x.val (frame (.inr false))) h
  have hne : frame (.inr false) ≠ frame (.inr true) := fun h => by cases frame.injective h
  have hv : (a.val:ℤ) = b.val := by
    simpa [incomingPlaneRow,Port.displacement,hne] using he
  exact Fin.ext (by exact_mod_cast hv)

theorem incomplete_slice_eq_fullPlane_count (V : LorentzMirror.Moments.CutVolume d)
    (ω : Environment d) (corner : Site d) (hcell : cellSites corner B ⊆ V.sites)
    (frame : Fin k ⊕ Bool ≃ Fin d) (L : CellLine d B) (hL : L.axis = frame (.inr false)) :
    let origin := physicalSlicePlaneOrigin corner frame L
    let rows := incomingPlaneRows frame origin B
    (Finset.univ.filter (fun u : Fin B =>
      ¬V.CompleteLine ω hcell
        (CellLine.atOffset (frame (.inr true)) (Function.update L.base L.axis u)))).card =
      (rows.filter fun r => ((Finset.range (B+1)).filter fun t =>
        ¬Active ω (keptBonds V.sites V.cuts) (lineBond r.val (frame (.inr true),true) t)).Nonempty).card := by
  classical
  intro origin rows
  let select (u : Fin B) := CellLine.atOffset (frame (.inr true)) (Function.update L.base L.axis u)
  let row := incomingPlaneRow (B := B) frame origin
  let miss (r : {x : Site d // x (frame (.inr true)) = origin (frame (.inr true))-1}) :=
    ((Finset.range (B+1)).filter fun t =>
      ¬Active ω (keptBonds V.sites V.cuts) (lineBond r.val (frame (.inr true),true) t)).Nonempty
  have he (u : Fin B) : ¬V.CompleteLine ω hcell (select u) ↔ miss (row u) := by
    rw [completeLine_iff_fullRowActive V ω corner hcell _ (NeZero.pos B)]
    unfold select row
    rw [← incomingPlaneRow_eq_completeLineOrigin corner frame L hL u]
    simp [miss,origin,Finset.Nonempty,CellLine.atOffset,not_forall]
  have himage : rows.filter miss =
      ((Finset.univ : Finset (Fin B)).filter (fun u => ¬V.CompleteLine ω hcell (select u))).image row := by
    ext r
    simp only [rows,incomingPlaneRows,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨u,rfl⟩,hr⟩
      exact ⟨u,(he u).mpr hr,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,rfl⟩,(he u).mp hu⟩
  change _ = (rows.filter miss).card
  rw [himage,Finset.card_image_of_injective _ (incomingPlaneRow_injective _ _)]


/-- The complete incoming-row spacing window stays in the original
triple, even if its first bond starts immediately outside the ambient
volume. The final outgoing port uses the last central site. -/
theorem physicalSliceFullRow_mem_originalTriple (corner : Site d) (frame : Fin k ⊕ Bool ≃ Fin d)
    (L : CellLine d B)
    (x : {s : Site d // s (frame (.inr true)) =
      (physicalSlicePlaneOrigin corner frame L) (frame (.inr true))-1})
    (hx : x ∈ incomingPlaneRows frame (physicalSlicePlaneOrigin corner frame L) B)
    (t : ℕ) (ht : t < B+1) :
    (lineBond x.val (frame (.inr true),true) t).1 ∈
      cellSites (fun i => corner i-(B:ℤ)) (3*B) := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
  let offset := physicalSlicePlaneOrigin corner frame L
  let x := (incomingPlaneRow frame offset v).val
  let a : Port d := (frame (.inr true),true)
  have hstep (t : ℕ) : (lineBond x a (t+1)).1 = (reverseState (lineBond x a t)).1 := by
    unfold lineBond reverseState
    simp only [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel
  have hin (u : Fin B × Fin B) : (lineBond x a (u.1.val+1)).1 ∈ cellSites corner B := by
    have h : reverseState (lineBond x a u.1.val) = (probePlaneStart frame offset (u.1,v),a.opposite) :=
      reversedLineBond_planeStart frame offset (u.1,v)
    rw [hstep,h]
    exact physicalSlicePlaneStart_mem_cell corner frame L (u.1,v)
  apply mem_cellSites_iff_coordinates.mpr
  intro i
  cases t with
  | zero =>
      let u : Fin B × Fin B := (0,v)
      have h := (mem_cellSites_iff_coordinates.mp (hin u)) i
      change corner i ≤ (lineBond x a 1).1 i ∧ (lineBond x a 1).1 i < corner i+(B:ℤ) at h
      have he : (lineBond x a 1).1 i = x i + a.displacement i := by simp [lineBond]
      rw [he] at h
      have hh : (0:ℤ) ≤ a.displacement i ∧ a.displacement i ≤ 1 := by
        simp [a,Port.displacement]
        split <;> omega
      have hB : 0 < B := NeZero.pos _
      simp only [lineBond, Nat.cast_zero, zero_smul, add_zero]
      change corner i-(B:ℤ) ≤ x i ∧ x i < corner i-(B:ℤ)+((3*B:ℕ):ℤ)
      push_cast
      omega
  | succ t =>
      let u : Fin B × Fin B := (⟨t,by omega⟩,v)
      have h := (mem_cellSites_iff_coordinates.mp (hin u)) i
      change corner i ≤ (lineBond x a (t+1)).1 i ∧
        (lineBond x a (t+1)).1 i < corner i+(B:ℤ) at h
      change corner i-(B:ℤ) ≤ (lineBond x a (t+1)).1 i ∧
        (lineBond x a (t+1)).1 i < corner i-(B:ℤ)+((3*B:ℕ):ℤ)
      push_cast
      omega

end LorentzMirror.Retention
