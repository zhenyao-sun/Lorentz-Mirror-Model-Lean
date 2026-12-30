import LorentzMirror.Affine.BoxRoutedFaceAction
import LorentzMirror.Affine.OrderedMarkedBoundary

open Filter
open scoped Classical BigOperators Topology

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d S B : ℕ}

/-- A face is exceptional when its physical row's inside cell cannot
fit a translated inspection shell on the coarse grid. This includes
both outer faces, with their genuine inside endpoints. -/
def boxBoundaryFaces (d S radius : ℕ) : Finset (BoxFaceIndex d S) :=
  Finset.univ.filter fun j =>
    (boxFaceLink j).1 ∈ markedShellBoundary (0 : Site d) S radius

theorem boxBoundaryFaces_card_le (radius : ℕ) :
    (boxBoundaryFaces d S radius).card ≤ (markedShellBoundary (0 : Site d) S radius).card*(2*d) := by
  have hc := Finset.card_le_card_of_injOn boxFaceLink (s := boxBoundaryFaces d S radius)
    (t := (markedShellBoundary (0 : Site d) S radius).product (Finset.univ : Finset (Port d)))
    (fun j hj => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hj).2,Finset.mem_univ _⟩)
    ((boxFaceLinkEmbedding (d := d) (S := S)).injective.injOn)
  have he := Finset.card_product (markedShellBoundary (0 : Site d) S radius) (Finset.univ : Finset (Port d))
  change ((markedShellBoundary (0 : Site d) S radius).product (Finset.univ : Finset (Port d))).card = _ at he
  rw [he] at hc
  simpa only [Finset.card_univ,Port,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.mul_comm d 2] using hc

theorem boxBoundaryFaces_fraction_tendsto (radius b : ℕ) (hb : 1 < b) :
    Tendsto (fun top : ℕ => ((boxBoundaryFaces d (b^top) radius).card : ℝ) / ((b^top : ℕ) : ℝ)^d)
      atTop (𝓝 0) := by
  have h := (markedShellBoundary_fraction_tendsto (0 : Site d) radius).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hbnd := h.mul_const ((2*d : ℕ) : ℝ)
  rw [zero_mul] at hbnd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbnd (fun _ => by positivity) ?_
  intro top
  change _ ≤ (_ / _) * _
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp only
  exact_mod_cast boxBoundaryFaces_card_le (d := d) (S := b^top) radius

private theorem coarseShell_margin {cell : Site d} {radius : ℕ}
    (hs : HasShell (Moments.CutVolume.cellSites (0 : Site d) S) (inspectionBox cell radius))
    (i : Fin d) :
    (radius : ℤ)+1 ≤ cell i ∧ cell i + radius + 1 < (S : ℤ) := by
  let shift : Site d := fun j => if j = i then (radius : ℤ) else 0
  have hminus : cell-shift ∈ inspectionBox cell radius := by
    apply mem_inspectionBox.mpr
    intro j
    change |cell j - shift j - cell j| ≤ _
    rw [show cell j-shift j-cell j = -shift j by ring,abs_neg]
    by_cases he : j = i <;> simp [shift,he]
  have hplus : cell+shift ∈ inspectionBox cell radius := by
    apply mem_inspectionBox.mpr
    intro j
    change |cell j+shift j-cell j| ≤ _
    rw [show cell j+shift j-cell j = shift j by ring]
    by_cases he : j = i <;> simp [shift,he]
  have hlo := (mem_cellSites_iff_coordinates.mp (hs.2 _ hminus (i,false))) i
  have hhi := (mem_cellSites_iff_coordinates.mp (hs.2 _ hplus (i,true))) i
  simp only [Pi.zero_apply,Pi.add_apply,Pi.sub_apply,zero_add,shift,Port.displacement,ite_true,
    Bool.false_eq_true,ite_false] at hlo hhi
  omega

/-- The coarse inspection margin fits the full physical shell for
each transverse label, with no alignment or cut assumption. -/
theorem physical_shell_of_coarse_shell (origin cell x : Site d) (hB : 0 < B)
    (radius : ℕ) (hx : x ∈ Moments.CutVolume.cellSites (scaledCellCorner origin B cell) B)
    (hs : HasShell (Moments.CutVolume.cellSites (0 : Site d) S) (inspectionBox cell radius)) :
    HasShell (Moments.CutVolume.cellSites origin (B*S)) (inspectionBox x radius) := by
  have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have hpoint (y : Site d) (hy : y ∈ inspectionBox x radius) (i : Fin d) :
      origin i + 1 ≤ y i ∧ y i + 1 < origin i + (B : ℤ)*S := by
    have ⟨hlo,hhi⟩ := coarseShell_margin hs i
    have ⟨hxl,hxu⟩ := (mem_cellSites_iff_coordinates.mp hx) i
    change origin i + (B : ℤ)*cell i ≤ x i at hxl
    change x i < origin i + (B : ℤ)*cell i + B at hxu
    have hnear := abs_le.mp (mem_inspectionBox.mp hy i)
    have hmul₀ : (radius : ℤ)+1 ≤ (B : ℤ)*cell i :=
      hlo.trans (le_mul_of_one_le_left (by omega) hB')
    have hmul₁ : (B : ℤ)*(cell i+1) + radius+1 ≤ (B : ℤ)*S := by
      have hm := mul_le_mul_of_nonneg_left (show cell i+1+(radius : ℤ)+1 ≤ S by omega)
        (by omega : (0 : ℤ) ≤ B)
      nlinarith only [hm,mul_nonneg (show (0 : ℤ) ≤ (B : ℤ)-1 by omega)
        (show 0 ≤ (radius : ℤ)+1 by positivity)]
    rw [mul_add,mul_one] at hmul₁
    omega
  constructor
  · intro y hy
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    obtain ⟨hlo,hhi⟩ := hpoint y hy i
    push_cast
    omega
  · intro y hy v
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    obtain ⟨hlo,hhi⟩ := hpoint y hy i
    have hv : -1 ≤ v.displacement i ∧ v.displacement i ≤ 1 := by
      rcases v with ⟨a,b⟩
      by_cases h : i = a <;> cases b <;> simp [Port.displacement,h]
    change origin i ≤ y i+v.displacement i ∧ y i+v.displacement i < origin i + ((B*S : ℕ) : ℤ)
    push_cast
    omega

theorem boxFaceTail_shell (radius : ℕ) (hS : 0 < S) (j : BoxFaceIndex d S)
    (h : j ∉ boxBoundaryFaces d S radius) :
    j.2.val ≠ 0 ∧ HasShell (Moments.CutVolume.cellSites (0 : Site d) S)
      (inspectionBox (boxFaceIndex d S j).1 radius) := by
  have htail := boxFaceLink_tail_mem j hS
  have hs : HasShell (Moments.CutVolume.cellSites (0 : Site d) S)
      (inspectionBox (boxFaceLink j).1 radius) := by
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨htail,hn⟩⟩)
  have hn : j.2.val ≠ 0 := by
    intro hz
    have hh := coarseShell_margin hs j.1.1
    simp [boxFaceLink,hz,boxRowSite] at hh
    omega
  refine ⟨hn,?_⟩
  simpa only [boxFaceLink,hn,ite_false,boxFaceIndex,Function.Embedding.coeFn_mk] using hs

theorem fullBox_cellIndex_iff (b top : ℕ) (hb : 0 < b) (x : Site d) :
    (tileParent b)^[top] x ∈ ({0} : Finset (Site d)) ↔
      x ∈ Moments.CutVolume.cellSites (0 : Site d) (b^top) := by
  have hside : (0 : ℤ) < ((b^top : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos hb
  rw [Finset.mem_singleton,mem_cellSites_iff_coordinates]
  constructor
  · intro h i
    have hi := congrFun h i
    rw [iterate_tileParent_apply] at hi
    simp only [Pi.zero_apply,zero_add] at hi ⊢
    have hp : (0 : ℤ) < (b : ℤ)^top := by exact_mod_cast Nat.pow_pos hb
    have hlo := (Int.le_ediv_iff_mul_le hp).mp (show 0 ≤ x i / (b : ℤ)^top by rw [hi])
    have hhi := (Int.ediv_lt_iff_lt_mul hp).mp (show x i / (b : ℤ)^top < 1 by rw [hi]; decide)
    simpa only [zero_mul,one_mul,Nat.cast_pow] using And.intro hlo hhi
  · intro h
    funext i
    rw [iterate_tileParent_apply]
    apply Int.ediv_eq_zero_of_lt
    · exact (h i).1
    · simpa only [Pi.zero_apply,zero_add,Nat.cast_pow] using (h i).2

theorem boxCellSites_subset (origin cell : Site d)
    (hcell : cell ∈ Moments.CutVolume.cellSites (0 : Site d) S) :
    Moments.CutVolume.cellSites (scaledCellCorner origin B cell) B ⊆
      Moments.CutVolume.cellSites origin (B*S) := by
  intro x hx
  apply mem_cellSites_iff_coordinates.mpr
  intro i
  have ⟨hl,hu⟩ := (mem_cellSites_iff_coordinates.mp hcell) i
  simp only [Pi.zero_apply,zero_add] at hl hu
  have ⟨hxl,hxu⟩ := (mem_cellSites_iff_coordinates.mp hx) i
  change origin i + (B : ℤ)*cell i ≤ x i at hxl
  change x i < origin i + (B : ℤ)*cell i+B at hxu
  have hB : (0 : ℤ) ≤ B := by positivity
  have hm := mul_le_mul_of_nonneg_left (show cell i+1 ≤ S by omega) hB
  have hm' := mul_nonneg hB (show 0 ≤ cell i from hl)
  push_cast
  constructor <;> nlinarith

end
end LorentzMirror.Affine.Raw
