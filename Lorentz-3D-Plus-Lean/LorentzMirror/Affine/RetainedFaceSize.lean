import LorentzMirror.Affine.AdaptiveFaceMultiplicity
import LorentzMirror.Moments.PhysicalCellMeans
import LorentzMirror.Moments.CoreMarkSelection
import LorentzMirror.Moments.SupersetExpansion

open scoped Classical BigOperators
namespace LorentzMirror.Affine.Raw

open Moments CutVolume

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- Count the actual retained marks in the inspection region by their
booked cells and their occurrences on complete lines. -/
theorem retainedCore_inter_card_le (hd : 0 < d) (region cells : Finset (Site d))
    (hcover : ∀ i : real, ∀ x ∈ region, x ∈ cellSites (X.corner i) B → i.val ∈ cells) :
    (X.core ∩ region).card ≤ cells.card * (d * B^(d-1)) * (X.maxMarks+1) := by
  let S := (Finset.univ : Finset real).filter fun i => i.val ∈ cells
  let points (i : real) (L : X.Lines i) :=
    (lineMarks (c := X.corner i) L.val mark).image (L.val.site (X.corner i))
  let U (i : real) := (Finset.univ : Finset (X.Lines i)).biUnion (points i)
  have hsub : X.core ∩ region ⊆ S.biUnion U := by
    intro x hx
    obtain ⟨hx,hreg⟩ := Finset.mem_inter.mp hx
    simp only [PhysicalCellMeans.core, retainedCore, Finset.mem_filter] at hx
    obtain ⟨_,hm,c,hc,L,k,hcomplete,hxk⟩ := hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    let i : real := ⟨j,hj⟩
    have hcell : x ∈ cellSites (X.corner i) B := hxk ▸ L.site_mem_cell (X.corner i) k
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcover i x hreg hcell⟩,?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨L,hcomplete⟩,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,?_,hxk⟩⟩
    exact (mem_lineMarks L mark k).mpr (hxk.symm ▸ hm)
  have hLine (i : real) : Fintype.card (X.Lines i) ≤ d * B^(d-1) := by
    rw [← card_cellLine hd]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hU (i : real) : (U i).card ≤ (d * B^(d-1)) * (X.maxMarks+1) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : X.Lines i, (X.maxMarks+1) := by
        apply Finset.sum_le_sum
        intro L _
        have hh := (Finset.card_image_le (s := lineMarks (c := X.corner i) L.val mark)
          (f := L.val.site (X.corner i)))
        rw [X.marks i L.val L.property] at hh
        exact hh.trans (Nat.succ_le_succ (X.count_le i L.val L.property))
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ]
        change Fintype.card (X.Lines i) * (X.maxMarks+1) ≤ _
        exact Nat.mul_le_mul_right (X.maxMarks+1) (hLine i)
  have hS : S.card ≤ cells.card := by
    exact Finset.card_le_card_of_injOn (s := S) (t := cells) (fun i : real => i.val)
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => Subtype.ext h)
  calc
    _ ≤ (S.biUnion U).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ S, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, (d * B^(d-1)) * (X.maxMarks+1) := Finset.sum_le_sum fun i _ => hU i
    _ ≤ _ := by
      rw [Finset.sum_const]
      change S.card * ((d * B^(d-1)) * (X.maxMarks+1)) ≤ _
      rw [Nat.mul_assoc cells.card]
      exact Nat.mul_le_mul_right ((d * B^(d-1)) * (X.maxMarks+1)) hS

/-- Unlike the lattice-volume estimate, this count is on exactly
the oriented jump labels in the common retained graph. -/
theorem selectedFaceJumps_card_retained (hd : 0 < d) (region cells : Finset (Site d))
    (hcover : ∀ i : real, ∀ x ∈ region, x ∈ cellSites (X.corner i) B → i.val ∈ cells) :
    (selectedFaceJumps (V := V) (ω := ω) (core := X.core) region).card ≤
      cells.card * (d * B^(d-1)) * (X.maxMarks+1) * (2*d) := by
  have he : selectedFaceJumps (V := V) (ω := ω) (core := X.core) region =
      selectedFaceJumps (V := V) (ω := ω) (core := X.core) (X.core ∩ region) := by
    ext j
    simp only [selectedFaceJumps,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,hr⟩
      have htail : V.tail ω X.core j = .inl a.1 := by simp [CutVolume.tail,ha,CutVolume.endpoint]
      exact ⟨a,ha,Finset.mem_inter.mpr ⟨interior_site_mem_core (⟨a.1,⟨j,htail⟩⟩ :
        V.Interior ω X.core),hr⟩⟩
    · rintro ⟨a,ha,hr⟩
      exact ⟨a,ha,(Finset.mem_inter.mp hr).2⟩
  rw [he]
  exact (selectedFaceJumps_card (V := V) (ω := ω) (core := X.core) (X.core ∩ region)).trans
    (Nat.mul_le_mul_right _ (retainedCore_inter_card_le X hd region cells hcover))

/-- A face contained in one reference cell inspects only a polynomial
number of elementary cells, even though its lattice inspection
region has diameter proportional to the kinetic length. -/
theorem faceInspection_cells {R : Type*} [Fintype R] {B : ℕ}
    (hB : 0 < B) (root : R → Site d) (origin center : Site d) (K cutoff : ℕ)
    (hcutoff : cutoff ≤ B)
    (hroot : ∀ r, root r ∈ cellSites (scaledCellCorner origin B center) B)
    {c x : Site d} (hx : x ∈ faceInspectionRegion root ((K+1)*cutoff+1))
    (hc : x ∈ cellSites (scaledCellCorner origin B c) B) :
    c ∈ inspectionBox center (K+3) := by
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hx
  have hnear := mem_inspectionBox.mp hr
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hc
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (hroot r)
  apply mem_inspectionBox.mpr
  intro j
  have hj := abs_le.mp (hnear j)
  have hdist : (K+1)*cutoff+1 ≤ (K+2)*B := by
    calc
      _ ≤ (K+1)*B+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcutoff) _
      _ ≤ (K+1)*B+B := Nat.add_le_add_left hB _
      _ = _ := (Nat.succ_mul (K+1) B).symm
  have hb : (0 : ℤ) < B := by exact_mod_cast hB
  have hdist' : (((K+1)*cutoff+1 : ℕ) : ℤ) ≤ ((K+2 : ℕ) : ℤ)* (B : ℤ) := by
    exact_mod_cast hdist
  have huj := congrFun hu j
  have hvj := congrFun hv j
  change origin j + (B : ℤ)*c j + ((u j).val : ℤ) = x j at huj
  change origin j + (B : ℤ)*center j + ((v j).val : ℤ) = root r j at hvj
  have hU : ((u j).val : ℤ) < (B : ℤ) := by exact_mod_cast (u j).isLt
  have hV : ((v j).val : ℤ) < (B : ℤ) := by exact_mod_cast (v j).isLt
  have hu0 : 0 ≤ ((u j).val : ℤ) := Int.natCast_nonneg _
  have hv0 : 0 ≤ ((v j).val : ℤ) := Int.natCast_nonneg _
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hb).mp
    push_cast at *
    nlinarith only [hj.1,hdist',huj,hvj,hU,hV,hu0,hv0]
  · apply (mul_le_mul_iff_right₀ hb).mp
    push_cast at *
    nlinarith only [hj.2,hdist',huj,hvj,hU,hV,hu0,hv0]

/-- The exact transcript envelope contributes only a face-order number
of selected jump labels, even when all sampled roots are taken together. -/
theorem selectedFaceJumps_card_inspection {R : Type*} [Fintype R]
    (hd : 0 < d) (root : R → Site d) (origin center : Site d) (K cutoff : ℕ)
    (hcutoff : cutoff ≤ B)
    (hroot : ∀ r, root r ∈ cellSites (scaledCellCorner origin B center) B)
    (hcorner : ∀ i : real, X.corner i = scaledCellCorner origin B i.val) :
    (selectedFaceJumps (V := V) (ω := ω) (core := X.core)
      (faceInspectionRegion root ((K+1)*cutoff+1))).card ≤
      (2*(K+3)+1)^d * (d * B^(d-1)) * (X.maxMarks+1) * (2*d) := by
  refine (selectedFaceJumps_card_retained X hd _ (inspectionBox center (K+3)) ?_).trans ?_
  · intro i x hx hc
    rw [hcorner i] at hc
    exact faceInspection_cells (NeZero.pos B) root origin center K cutoff hcutoff hroot hx hc
  · gcongr
    exact inspectionBox_card center (K+3)

end LorentzMirror.Affine.Raw
