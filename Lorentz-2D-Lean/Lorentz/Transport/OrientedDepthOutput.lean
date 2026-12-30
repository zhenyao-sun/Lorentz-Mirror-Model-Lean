module

public import Lorentz.Transport.ChosenDepthOutput
public import Lorentz.Transport.ContactRotation

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory Network.PhysicalEnergy ScaleParameterBudget Function
open scoped Classical ENNReal

/-- The physical cut of a rounded slab chart, pulled back to the
unchanged energy graph. There is no rotation of any electrical edge. -/
def orientedDepthSlab (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ) : Finset Vertex :=
  (transportDepthSlab r v unit row).image (rotateVertex.symm^[turn.val])

theorem mem_orientedDepthSlab (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ) (y : Vertex) :
    y ∈ orientedDepthSlab r v turn unit row ↔
    (rotateVertex^[turn.val]) y ∈ transportDepthSlab r v unit row := by
  have hV : Function.LeftInverse (rotateVertex.symm^[turn.val]) (rotateVertex^[turn.val]) :=
    Function.LeftInverse.iterate (Equiv.symm_apply_apply rotateVertex) _
  have hR : Function.RightInverse (rotateVertex.symm^[turn.val]) (rotateVertex^[turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    simpa only [hR z] using hz
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,hV y⟩

/-- Pull a horizontal depth of the rotated chart back to its actual
vertical or horizontal coordinate in the physical square. -/
noncomputable def orientedSlabDepth (v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ) : CutLine :=
  let k := row * (transportRouteUnit v unit : ℤ) + 12 * (transportRouteUnit v unit : ℤ)
  ![halfIntegerCut .vertical k,halfIntegerCut .horizontal k,
    halfIntegerCut .vertical (-k-1),halfIntegerCut .horizontal (-k-1)] turn

theorem orientedSlabDepth_straddles (v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ) (e : Dart) :
    (orientedSlabDepth v turn unit row).Straddles e ↔
      (transportSlabDepth v unit row).Straddles ((Dart.rotate^[turn.val]) e) := by
  let k := row * (transportRouteUnit v unit : ℤ) + 12 * (transportRouteUnit v unit : ℤ)
  unfold CutLine.Straddles
  rw [iterated_rotatedDart_head,iterated_rotatedDart_tail]
  fin_cases turn
  · rfl
  · rfl
  · change ((e.tail.2 : ℝ) < (-k-1 : ℤ) + 1/2 ∧ (-k-1 : ℤ) + 1/2 < (e.head.2 : ℝ) ∨
      (e.head.2 : ℝ) < (-k-1 : ℤ) + 1/2 ∧ (-k-1 : ℤ) + 1/2 < (e.tail.2 : ℝ)) ↔ _
    have hk : ((-k-1 : ℤ) : ℝ) + 1/2 = -((k : ℝ) + 1/2) := by push_cast; ring
    rw [hk]
    change (_ ∨ _) ↔ ((-e.tail.2 : ℤ) : ℝ) < (k : ℝ)+1/2 ∧ (k : ℝ)+1/2 < ((-e.head.2 : ℤ) : ℝ) ∨
      ((-e.head.2 : ℤ) : ℝ) < (k : ℝ)+1/2 ∧ (k : ℝ)+1/2 < ((-e.tail.2 : ℤ) : ℝ)
    push_cast
    constructor
    · rintro (⟨ht,hh⟩ | ⟨hh,ht⟩)
      · exact Or.inr ⟨by linarith only [hh],by linarith only [ht]⟩
      · exact Or.inl ⟨by linarith only [ht],by linarith only [hh]⟩
    · rintro (⟨ht,hh⟩ | ⟨hh,ht⟩)
      · exact Or.inr ⟨by linarith only [hh],by linarith only [ht]⟩
      · exact Or.inl ⟨by linarith only [ht],by linarith only [hh]⟩
  · change ((e.tail.1 : ℝ) < (-k-1 : ℤ) + 1/2 ∧ (-k-1 : ℤ) + 1/2 < (e.head.1 : ℝ) ∨
      (e.head.1 : ℝ) < (-k-1 : ℤ) + 1/2 ∧ (-k-1 : ℤ) + 1/2 < (e.tail.1 : ℝ)) ↔ _
    have hk : ((-k-1 : ℤ) : ℝ) + 1/2 = -((k : ℝ) + 1/2) := by push_cast; ring
    rw [hk]
    change (_ ∨ _) ↔ ((-e.tail.1 : ℤ) : ℝ) < (k : ℝ)+1/2 ∧ (k : ℝ)+1/2 < ((-e.head.1 : ℤ) : ℝ) ∨
      ((-e.head.1 : ℤ) : ℝ) < (k : ℝ)+1/2 ∧ (k : ℝ)+1/2 < ((-e.tail.1 : ℤ) : ℝ)
    push_cast
    constructor
    · rintro (⟨ht,hh⟩ | ⟨hh,ht⟩)
      · exact Or.inr ⟨by linarith only [hh],by linarith only [ht]⟩
      · exact Or.inl ⟨by linarith only [ht],by linarith only [hh]⟩
    · rintro (⟨ht,hh⟩ | ⟨hh,ht⟩)
      · exact Or.inr ⟨by linarith only [hh],by linarith only [ht]⟩
      · exact Or.inl ⟨by linarith only [ht],by linarith only [hh]⟩

theorem orientedDepthSlab_overlap_le (r v : ℕ) (hv : 530 ≤ v) (turn : Fin 4) (unit : Fin 256)
    (rows : Finset ℤ) (y : Vertex) :
    (rows.filter fun k ↦ y ∈ orientedDepthSlab r v turn unit k).card ≤ transportLineBound := by
  simp only [mem_orientedDepthSlab]
  exact transportDepthSlab_overlap_le r v hv unit rows ((rotateVertex^[turn.val]) y)

/-- The original field decoded from the first hit in the selected
oriented slab. The four-field bound still applies for its fixed stub. -/
noncomputable def orientedDepthStubCandidates {cut : Finset Vertex} (stub : CutStub cut)
    (turn : Fin 4) (output : Config) (depth : CutLine) : Finset Config :=
  (depthStubCircuitCandidates stub ((rotateConfig^[turn.val]) output) depth).image
    (unrotateConfig^[turn.val])

theorem orientedDepthStubCandidates_card_le {cut : Finset Vertex} (stub : CutStub cut)
    (turn : Fin 4) (output : Config) (depth : CutLine) :
    (orientedDepthStubCandidates stub turn output depth).card ≤ 4 :=
  Finset.card_image_le.trans (depthStubCircuitCandidates_card_le stub _ depth)

theorem mem_orientedDepthStubCandidates {cut : Finset Vertex} (stub : CutStub cut)
    (turn : Fin 4) (output old : Config) (depth : CutLine)
    (h : (rotateConfig^[turn.val]) old ∈ depthStubCircuitCandidates stub ((rotateConfig^[turn.val]) output) depth) :
    old ∈ orientedDepthStubCandidates stub turn output depth :=
  Finset.mem_image.mpr ⟨(rotateConfig^[turn.val]) old,h,unrotate_iterate_rotate_iterate old turn.val⟩

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- The actual chosen-law score budget also holds for any physical
normal. The exploration reads the correct oriented cut in the original
network, including active memory on the pre-hit prefix. -/
theorem chosenOrientedDepthSlabs_atoms_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024 * 2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
        x.toPoint ≤ mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/4)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (axis : Bool) (region : Set Point)
    (r v : ℕ) (hv : 530 ≤ v) (turn : Fin 4) (unit : Fin 256) (rows : Finset ℤ) :
    let inside := square input.anchor (energyRadius n j)
    let geo := energyGeometry q hq n input.anchor j
    let cap := depthScoreCap (moderate q hq n j)
    (∑ a : InsertionLawAtom input.tile input.sites,
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
      ∫⁻ t in a.clockFiber (startTime q hq n j), ENNReal.ofReal (∑ k ∈ rows,
        completedDepthScore inside (chosenInsertionAtomSample input s a t).active geo axis
          (orientedDepthSlab r v turn unit k) (orientedSlabDepth v turn unit k) region cap
          (fill input.sites input.exterior a.field)) ∂clockLaw (Center q hq n j)) ≤
      ENNReal.ofReal ((300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4)) *
        input.expectedEnergy s) := by
  intro inside geo cap
  let score (active : Finset Vertex) (base : Config) (p : ↥(inside ∩ active) → Pairing) :=
    ∑ k ∈ rows, physicalDepthFillingScore (inside := inside) (active := active) geo axis
      (orientedDepthSlab r v turn unit k) (orientedSlabDepth v turn unit k) region base cap p
  let C : ℝ := 300 * transportLineBound * (2 + (4 / Real.log 3 + 5) / 4)
  have hcap : (cap : ℝ) * geo.weak ≤ 4 / Real.log 3 + 5 :=
    (depthScoreCap_mul_weak_le hM).trans (div_le_self (by positivity) hM)
  have hC : 2 + (cap : ℝ) * geo.weak / 4 ≤ 2 + (4 / Real.log 3 + 5) / 4 := by
    linarith only [hcap]
  have hmean (active : Finset Vertex) (base : Config) :
      (∫ p, score active base p ∂ProbabilityTheory.uniformOn Set.univ) ≤
        C * D (inside := inside) (active := active) geo base := by
    refine (depthFillingCutFamily_uniform_le inside active geo axis region base rows
      (orientedDepthSlab r v turn unit) (orientedSlabDepth v turn unit) cap transportLineBound
      (orientedDepthSlab_overlap_le r v hv turn unit rows)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (D_nonneg geo base)
  have hnon (active : Finset Vertex) (base : Config) (p : ↥(inside ∩ active) → Pairing) :
      0 ≤ score active base p := by
    apply Finset.sum_nonneg
    intro k _
    unfold physicalDepthFillingScore
    exact Finset.sum_nonneg fun _ _ ↦ depthScoreChargeAt_nonneg _ _ _ _ _ _
  exact chosenCompletedScore_atoms_le input hanchor hb hpad htile hM hα hs C
    (by unfold C; positivity) score hmean hnon

end Lorentz.Transport
