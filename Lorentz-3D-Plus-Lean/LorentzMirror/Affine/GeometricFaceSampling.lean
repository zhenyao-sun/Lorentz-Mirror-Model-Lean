import LorentzMirror.Affine.PhysicalFaceScoreAverage
import LorentzMirror.Moments.CompletePorts
import LorentzMirror.Moments.ProjectionPhysicalGrid
import LorentzMirror.Moments.FullCellExpansion

open scoped Classical

namespace LorentzMirror.Affine.CutVolume

open Moments

private theorem cellIndex_with_offset (B : ℤ) {z q r : ℤ}
    (hB : 0 < B) (hz : z = r + B*q) (hr : 0 ≤ r) (hr' : r < B) : z/B = q := by
  rw [hz, Int.add_mul_ediv_left _ _ hB.ne', Int.ediv_eq_zero_of_lt hr hr', zero_add]

private theorem ediv_step_ne_iff (B : ℤ) (hB : 0 < B) (z : ℤ) :
    z/B ≠ (z+1)/B ↔ z%B+1 = B := by
  have hz := Int.emod_add_mul_ediv z B
  have h₀ := Int.emod_nonneg z hB.ne'
  have h₁ := Int.emod_lt_of_pos z hB
  have hstep : (z+1)/B = (z%B+1)/B+z/B := by
    calc
      _ = (z%B+1+B*(z/B))/B := by congr 1; omega
      _ = _ := Int.add_mul_ediv_left _ _ hB.ne'
  rw [hstep]
  by_cases h : z%B+1 = B
  · rw [h, Int.ediv_self hB.ne']
    omega
  · have hzero : (z%B+1)/B = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [hzero,h]

variable {d B : ℕ} [NeZero B] (V : Moments.CutVolume d) (origin center : Site d) (axis : Fin d)

private def lastOffset : Fin B := ⟨B-1, by have := NeZero.pos B; omega⟩

private theorem lastOffset_int : ((lastOffset (B := B)).val : ℤ) = (B : ℤ)-1 := by
  have := NeZero.pos B
  dsimp [lastOffset]
  omega

/-- Each actual positive face bond is indexed once by its transverse
coordinates, including cut or inactive bonds with zero score. -/
noncomputable def geometricFaceBondEquiv
    (hcell : Moments.CutVolume.cellSites (Moments.scaledCellCorner origin B center) B ⊆ V.sites) :
    Moments.CutVolume.FacePort axis B ≃ ↥(faceBonds V origin B (center,axis)) := by
  let corner := Moments.scaledCellCorner origin B center
  let hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  let r (x : Site d) (j : Fin d) : ℤ := (x j - origin j) % (B : ℤ)
  have hr₀ (x j) : 0 ≤ r x j := Int.emod_nonneg _ hB.ne'
  have hrB (x j) : r x j < (B : ℤ) := Int.emod_lt_of_pos _ hB
  have hdecomp (x : Site d) (j : Fin d) :
      x j = origin j + (B : ℤ)*gridCell origin B x j + r x j := by
    dsimp [r,gridCell]
    linarith [Int.emod_add_mul_ediv (x j - origin j) (B : ℤ)]
  have hidx (z : Fin d → Fin B) :
      gridCell origin B (fun j => corner j + (z j).val) = center := by
    funext j
    have h₀ : (0 : ℤ) ≤ (z j).val := by positivity
    have h₁ : ((z j).val : ℤ) < B := by exact_mod_cast (z j).isLt
    apply cellIndex_with_offset _ hB _ h₀ h₁
    change origin j + (B : ℤ)*center j + (z j).val - origin j = _
    ring
  have hStep (x : V.PortAt) (hp : x.2 = (axis,true)) :
      gridCell origin B x.1.val ≠ gridCell origin B x.neighbor ↔ r x.1.val axis + 1 = B := by
    have ht (j : Fin d) (hj : j ≠ axis) :
        gridCell origin B x.1.val j = gridCell origin B x.neighbor j := by
      simp [gridCell,Moments.CutVolume.PortAt.neighbor,hp,Port.displacement,hj]
    have ha : gridCell origin B x.1.val axis ≠ gridCell origin B x.neighbor axis ↔
        r x.1.val axis + 1 = B := by
      unfold gridCell r
      simp only [Moments.CutVolume.PortAt.neighbor,hp, Pi.add_apply, Port.displacement,
        ite_true]
      rw [show x.1.val axis + 1 - origin axis = x.1.val axis - origin axis + 1 by ring]
      exact ediv_step_ne_iff _ hB _
    constructor
    · intro h
      apply ha.mp
      intro h'
      apply h
      exact funext (fun j => if hj : j = axis then hj.symm ▸ h' else ht j hj)
    · intro h he
      exact (ha.mpr h) (congrFun he axis)
  let toFace (L : Moments.CutVolume.FacePort axis B) : ↥(faceBonds V origin B (center,axis)) := by
    let z := Function.update L.val.base L.val.axis lastOffset
    let x : V.PortAt :=
      (⟨L.val.site corner lastOffset,hcell (L.val.site_mem_cell _ _)⟩,(axis,true))
    have hg : gridCell origin B x.1.val = center := hidx z
    have hlast : r x.1.val axis + 1 = B := by
      have ht := hdecomp x.1.val axis
      rw [hg] at ht
      have hx : x.1.val axis = corner axis + ((lastOffset (B := B)).val : ℤ) := by
        simp [x,Moments.CutVolume.CellLine.site,L.property]
      rw [hx,lastOffset_int] at ht
      change origin axis + (B : ℤ)*center axis + ((B : ℤ)-1) = _ at ht
      omega
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,?_⟩⟩
    rw [bondFace, if_neg ((hStep x rfl).mpr hlast), hg]
  refine Equiv.ofBijective toFace ⟨?_,?_⟩
  · intro L R h
    have hsites := congrArg (fun x : ↥(faceBonds V origin B (center,axis)) => x.val.1.val) h
    apply Subtype.ext
    have haxis := L.property.trans R.property.symm
    have hbase : L.val.base = R.val.base := by
      funext j
      by_cases hj : j = axis
      · subst j
        exact Fin.ext ((L.property ▸ L.val.axial_zero).trans (R.property ▸ R.val.axial_zero).symm)
      · have he := congrFun hsites j
        change L.val.site corner lastOffset j = R.val.site corner lastOffset j at he
        simp [Moments.CutVolume.CellLine.site,L.property,R.property,hj] at he
        exact Fin.ext he
    cases L with
    | mk L hL =>
      cases R with
      | mk R hR =>
        cases L
        cases R
        exact (Moments.CutVolume.CellLine.mk.injEq ..).mpr ⟨haxis,hbase⟩
  · intro y
    have hy := (Finset.mem_filter.mp y.property).2
    have hb : gridCell origin B y.val.1.val ≠ gridCell origin B y.val.neighbor ∧
        (gridCell origin B y.val.1.val,y.val.2.1) = (center,axis) := by
      unfold bondFace at hy
      split at hy
      · simp at hy
      · next h => exact ⟨h, Option.some.inj hy.2⟩
    have hp : y.val.2 = (axis,true) :=
      Prod.ext (congrArg Prod.snd hb.2) hy.1
    let z (j : Fin d) : Fin B := ⟨(r y.val.1.val j).toNat, by
      have h₀ := hr₀ y.val.1.val j
      have h₁ := hrB y.val.1.val j
      omega⟩
    let L := Moments.CutVolume.CellLine.atOffset axis z
    refine ⟨⟨L,rfl⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext j
      have ht := hdecomp y.val.1.val j
      have hcenter : gridCell origin B y.val.1.val = center := congrArg Prod.fst hb.2
      rw [hcenter] at ht
      change L.site corner lastOffset j = y.val.1.val j
      by_cases hj : j = axis
      · subst j
        have hlast := (hStep y.val hp).mp hb.1
        simp only [Moments.CutVolume.CellLine.site,L,Moments.CutVolume.CellLine.atOffset,
          Function.update_self,lastOffset_int]
        change origin axis + (B : ℤ)*center axis + ((B : ℤ)-1) = _
        omega
      · simp only [Moments.CutVolume.CellLine.site,L,Moments.CutVolume.CellLine.atOffset,
          Function.update_of_ne hj]
        change origin j + (B : ℤ)*center j + ((z j).val : ℤ) = _
        rw [show ((z j).val : ℤ) = r y.val.1.val j by exact Int.toNat_of_nonneg (hr₀ _ _)]
        exact ht.symm
    · exact hp.symm

theorem geometricFaceBond_card
    (hcell : Moments.CutVolume.cellSites (Moments.scaledCellCorner origin B center) B ⊆ V.sites) :
    (faceBonds V origin B (center,axis)).card = B^(d-1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (geometricFaceBondEquiv V origin center axis hcell),
    Moments.CutVolume.card_facePort]

/-- The roots selected by the actual geometric index fit in the
reference cell and lie on its last coordinate plane. -/
theorem geometricFaceBond_root_geometry
    (hcell : Moments.CutVolume.cellSites (Moments.scaledCellCorner origin B center) B ⊆ V.sites)
    (L : Moments.CutVolume.FacePort axis B) :
    let x := (geometricFaceBondEquiv V origin center axis hcell L).val.1.val
    x ∈ Moments.CutVolume.cellSites (Moments.scaledCellCorner origin B center) B ∧
      x axis = Moments.scaledCellCorner origin B center axis + (B : ℤ)-1 := by
  intro x
  change L.val.site (Moments.scaledCellCorner origin B center) lastOffset ∈ _ ∧ _
  refine ⟨L.val.site_mem_cell _ _,?_⟩
  change L.val.site (Moments.scaledCellCorner origin B center) lastOffset axis = _
  rw [Moments.CutVolume.CellLine.site, L.property,Function.update_self,lastOffset_int]
  ring

/-- Different physical bonds of the face differ on at least one
tangential coordinate, the input for the normalized raw scan. -/
theorem geometricFaceBond_transverse_separation
    (hcell : Moments.CutVolume.cellSites (Moments.scaledCellCorner origin B center) B ⊆ V.sites)
    {L R : Moments.CutVolume.FacePort axis B} (hne : L ≠ R) :
    let x := (geometricFaceBondEquiv V origin center axis hcell L).val.1.val
    let y := (geometricFaceBondEquiv V origin center axis hcell R).val.1.val
    ∃ j, j ≠ axis ∧ x j ≠ y j := by
  intro x y
  by_contra! h
  have hxy : x = y := by
    funext j
    by_cases hj : j = axis
    · subst j
      exact (geometricFaceBond_root_geometry V origin center axis hcell L).2.trans
        ((geometricFaceBond_root_geometry V origin center axis hcell R).2.symm)
    · exact h j hj
  apply hne
  apply (geometricFaceBondEquiv V origin center axis hcell).injective
  exact Subtype.ext (Prod.ext (Subtype.ext hxy) rfl)

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Affine

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Uniform sampling with replacement counts the discarded repeated
face bond, including the diagonal exactly. -/
theorem uniformFace_pair_diagonal {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    uniformOn (Set.univ : Set (A × A)) {z | z.1 = z.2} = ((Fintype.card A : ℕ) : ℝ≥0∞)⁻¹ := by
  let g : A ↪ A × A := ⟨fun a => (a,a),fun _ _ h => congrArg Prod.fst h⟩
  have hS : {z : A × A | z.1 = z.2} = ↑(Finset.univ.map g) := by
    ext ⟨a,b⟩
    constructor
    · intro he
      have he' : a = b := he
      subst b
      exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨u,_,he⟩ := Finset.mem_map.mp h
      change (u,u) = (a,b) at he
      exact (congrArg Prod.fst he).symm.trans (congrArg Prod.snd he)
  rw [uniformOn_univ,hS,Measure.count_apply_finset,Finset.card_map,Finset.card_univ,Fintype.card_prod]
  push_cast
  have h0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by positivity
  have ht : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ENNReal.mul_inv_cancel_left h0 ht]

end LorentzMirror.Affine
