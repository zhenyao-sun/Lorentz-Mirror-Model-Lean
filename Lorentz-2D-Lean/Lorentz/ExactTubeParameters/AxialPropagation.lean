module

public import Lorentz.ExactTubeParameters.TubeMeans
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.LocalCounts
  Lorentz.RankedSeedBridge

private theorem gate_int_iff (a x : ℤ) : (a : ℝ)-1/2 < x ↔ a ≤ x := by
  constructor
  · intro h
    by_contra! hh
    have h' : (x : ℝ) ≤ (a : ℝ)-1 := by exact_mod_cast (show x ≤ a-1 by omega)
    linarith only [h,h']
  · intro h
    have h' : (a : ℝ) ≤ x := by exact_mod_cast h
    linarith only [h']

private theorem gate_int_iff_right (a x : ℤ) : (x : ℝ) < (a : ℝ)+1/2 ↔ x ≤ a := by
  constructor
  · intro hl
    by_contra! hh
    have h' : (a : ℝ)+1 ≤ x := by exact_mod_cast (show a+1 ≤ x by omega)
    linarith only [hl,h']
  · intro hl
    have hl' : (x : ℝ) ≤ a := by exact_mod_cast hl
    linarith only [hl']

theorem axialSeedBox_cut_of_subset (s top : ℤ) (W : Finset Vertex)
    (hW : axialRectangle 0 (20*s) (-s) top ⊆ W) :
    boxCut W axialDirection (axialSeedBox s top) = axialRectangle 0 (20*s) (-s) top := by
  have he : boxCut (axialRectangle 0 (20*s) (-s) top) axialDirection (axialSeedBox s top) =
      axialRectangle 0 (20*s) (-s) top := by
    rw [boxCut_eq_seedCut]
    exact AxialSeed.axialTemplate_cut s top
  ext v
  constructor
  · intro hv
    obtain ⟨_,hL,hR,hB,hT⟩ := mem_boxCut.mp hv
    apply (AxialSeed.mem_rectangle_iff_depth .left _ _ _ v).mpr
    simp only [axialSeedBox,axialDirection,seedLong,seedShort,Vertex.toPoint,one_mul,
      zero_mul,neg_zero,add_zero,zero_add] at hL hR hB hT
    change (0 ≤ v.1 ∧ v.1 ≤ 20*s) ∧ -s ≤ v.2 ∧ v.2 ≤ top
    exact ⟨⟨(gate_int_iff 0 v.1).mp (by simpa using hL),
      (gate_int_iff_right (20*s) v.1).mp (by simpa only [Int.cast_mul,Int.cast_ofNat] using hR)⟩,
      (gate_int_iff (-s) v.2).mp (by simpa only [Int.cast_neg] using hB),(gate_int_iff_right top v.2).mp hT⟩
  · intro hv
    have hv' : v ∈ boxCut (axialRectangle 0 (20*s) (-s) top) axialDirection (axialSeedBox s top) :=
      he.symm ▸ hv
    exact mem_boxCut.mpr ⟨hW hv,(mem_boxCut.mp hv').2⟩

theorem axial_seed_ambient {s top : ℤ} (hs : 1 ≤ s) (ht₀ : 11*s ≤ top) (ht₁ : top ≤ 15*s) :
    axialRectangle 0 (20*s) (-s) top ⊆ square 0 (42*s.toNat) := by
  intro v hv
  have h := (AxialSeed.mem_rectangle_iff_depth .left _ _ _ v).mp hv
  change (0 ≤ v.1 ∧ v.1 ≤ 20*s) ∧ -s ≤ v.2 ∧ v.2 ≤ top at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  apply (mem_square _ _ _).mpr
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add,Nat.cast_mul,Int.cast_ofNat_Int,
    Int.toNat_of_nonneg (show 0 ≤ s by omega)]
  omega

/-- Every axial destination with a fixed positive proportional width and
height admits the same linear lower bound, in both lattice orientations.
Lattice translates use the same bound via the iid translation law. -/
theorem exists_axial_destination_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ (out threshold : ℝ) (R : ℕ), 0 < out ∧ 0 < threshold ∧ 0 < R ∧
      ∀ (u : ℕ) (m α : ℝ), 27 ≤ u → 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        TiltedSeedInput q hq u c d m α →
        ∀ (T : ProjectedBox), BoxBounds T (100*scale u) →
          scale u/100000000 ≤ boxWidth T → boxWidth T ≤ 100*scale u →
          scale u/32768 ≤ boxHeight T →
          ∀ (axis : SeedData), axis = axialDirection ∨ axis = rotateSeed axialDirection →
          ∀ (center : Vertex), out*κ q hq u ≤
            boxMean q hq (square center (R*2^u)) axis (shiftedBox axis center T) := by
  obtain ⟨ca,K1,hca,hK1,hSeed⟩ := exists_axial_seed_mean q hq c d hc hd
  obtain ⟨out,K2,R,ho,hK2,hR,hProp⟩ := exists_uniform_seed_propagation q hq (1/100000000) 100 ca
    (by norm_num) (by norm_num) hca
  refine ⟨out,max K1 K2,R,ho,hK1.trans_le (le_max_left _ _),hR,?_⟩
  intro u m α hu hm hm₁ hα hα₁ hUnit hReg hLarge S T hBounds hTW hTW' hTH axis hAxis center
  let s := tubeS u
  let top := axialTop s m
  let A := axialSeedBox s top
  let r := 42*s.toNat
  have hs : 1 ≤ s := (by omega : (1 : ℤ) ≤ 20).trans (tubeS_large hu)
  have hs₀ : 0 ≤ s := by omega
  obtain ⟨ht₀,ht₁⟩ := axialTop_bounds hs₀ m
  have hscale := tubeS_scale (by omega : 24 ≤ u)
  have hsu := scale_pos u
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨hAW,hAH,hAH',hAB⟩ := axial_seed_box_size s top hs ht₀ ht₁
  have hMean := hSeed u m α hu hm hm₁ hα hα₁ hUnit hReg ((le_max_left _ _).trans hLarge) S
  have hCut := axialSeedBox_cut_of_subset s top (square 0 r) (axial_seed_ambient hs ht₀ ht₁)
  have hCut₀ := axialSeedBox_cut_of_subset s top (axialRectangle 0 (20*s) (-s) top) (fun _ h ↦ h)
  have hCut' := hCut₀.trans hCut.symm
  have hSource : ca*κ q hq u ≤ boxMean q hq (square 0 r) axialDirection A :=
    hMean.trans_eq (boxMean_congr_window q hq _ _ axialDirection A hCut')
  have hAB' : 21*(s : ℝ) ≤ 100*scale u := by linarith only [hscale,hsu]
  have hr : 2*(21*(s : ℝ)) ≤ (r : ℝ) := by
    dsimp [r]
    push_cast
    have h : ((s.toNat : ℕ) : ℝ) = s := by exact_mod_cast (Int.toNat_of_nonneg hs₀)
    rw [h]
    ring_nf
    exact le_rfl
  have hAheight : (1/100000000 : ℝ)*scale u ≤ boxHeight A := by linarith only [hscale,hAH,hsu]
  have hAgap : (1/100000000 : ℝ)*scale u ≤ boxWidth A-boxHeight A := by linarith only [hscale,hAW,hAH',hsu]
  have hMargin : (1/100000000 : ℝ)*scale u ≤ boxHeight T-boxHeight A := by
    linarith only [hscale,hAH',hTH,hsu]
  have hUnitAxis : axis.1.1^2+axis.1.2^2=1 := by
    rcases hAxis with rfl | rfl <;> norm_num [rotateSeed,axialDirection]
  have hSource' : ca*κ q hq u ≤ boxMean q hq (square 0 r) axis A := by
    rcases hAxis with rfl | rfl
    · exact hSource
    · exact hSource.trans_eq (mean_projected_rotate r axialDirection A q hq).symm
  have hDst : out*κ q hq u ≤ boxMean q hq (square 0 (R*2^u)) axis T :=
    hProp u r A T axis (21*(s : ℝ)) hReg ((le_max_right _ _).trans hLarge) hUnitAxis
      (by linarith) hAB' hr hAB hBounds hAheight hAgap (by simpa [div_eq_mul_inv,mul_comm] using hTW)
      hTW' hMargin hSource'
  exact hDst.trans_eq (mean_projected_translate center (R*2^u) axis T q hq).symm

end Lorentz.ExactTubeParameters
