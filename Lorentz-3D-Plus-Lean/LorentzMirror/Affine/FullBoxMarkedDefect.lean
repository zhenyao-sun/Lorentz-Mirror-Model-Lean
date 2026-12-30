import LorentzMirror.Affine.OriginalMarkedGapDefect
import LorentzMirror.Moments.FullBoxAnnealedHeat
import LorentzMirror.Moments.ProjectionDepthBudget

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section

variable {d B b top : ℕ} [NeZero B] [Nontrivial (Fin d)]

/-- All genuine bottom cells cover the conditioned marked-root report.
Their (B^d) intensities sum to at most the original physical volume,
so the local defect term keeps the original density after averaging. -/
theorem fullBox_originalMarkedGapHit_le_of_witness
    (hd : 2 ≤ d) (haxis : Nonempty (Fin d)) (anchor : Site d)
    (p rate : I) (hp : 0 < (p : ℝ)) (htop : 0 < top) (hb : 0 < b)
    (L sliceCap M K : ℕ) (h κ ζ : ℝ)
    (hL : (L : ℝ) ≤ 2*(p : ℝ)*B) (hK : (sliceCap : ℝ) ≤ ζ*B)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L sliceCap M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let sites := CutVolume.cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L sliceCap M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    ∃ cells : Finset (Site d),
      (∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) ∧
      let A := originalMarkedGapHit corners inside cells (K+1)
      (∫ z, A.indicator (1 : Affine.MarkedRootSample sites → ℝ) z
          ∂cond (Affine.finiteRootLaw sites p rate) (Affine.finiteRootMarked sites)) ≤
        (((2*d+1)^(K+1) : ℕ) : ℝ) * (2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)) := by
  intro sites base corners inside
  let roots : Finset (Site d) := {0}
  let indices := fullBottomSites b top roots
  let cells := indices.image (tileLower anchor B)
  refine ⟨cells, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,hm⟩ := fullBox_cell_cover anchor x hx
    exact ⟨tileLower anchor B i,Finset.mem_image_of_mem _ ((mem_fullBottomSites hb roots i).mpr hi),
      by simpa only [scaledCellCorner_eq_tileLower] using hm⟩
  · have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
    have hsites : sites.card = (B*b^top)^d := fullBox_card anchor
    have hvol : (0 : ℝ) < sites.card := by
      rw [hsites]
      have hpos : 0 < (B*b^top)^d := Nat.pow_pos (Nat.mul_pos (NeZero.pos B) (Nat.pow_pos hb))
      exact_mod_cast hpos
    have := Fintype.card_pos_iff.mp (show 0 < Fintype.card sites by
      rw [Fintype.card_coe]
      exact_mod_cast hvol)
    have hcell (i : Site d) (hi : i ∈ cells) : CutVolume.cellSites i B ⊆ sites := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact cellSites_tileLower_subset_fullBox anchor hb j ((mem_fullBottomSites hb roots j).mp hj)
    have hζ : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((show (0 : ℝ) ≤ sliceCap by positivity).trans hK) hB
    let ε := 2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hsum :
        (∑ x ∈ cells, ∫ z, physicalCellDefects corners inside x z ∂markedFiniteLaw sites p rate) ≤
          ε*((p : ℝ)*sites.card) := by
      calc
        _ ≤ ∑ _x ∈ cells, ε*((p : ℝ)*(B : ℝ)^d) := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
          let j' : FullBottom b top roots := ⟨j,(mem_fullBottomSites hb roots j).mp hj⟩
          exact (div_le_iff₀ (by positivity : 0 < (p : ℝ)*(B : ℝ)^d)).mp
            (fullBox_normalizedDefects_of_witness hd haxis anchor p hp rate htop hb L sliceCap M h κ ζ hL hK hκ w j')
        _ = (cells.card : ℝ)*(ε*((p : ℝ)*(B : ℝ)^d)) := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ((b^d)^top : ℕ)*(ε*((p : ℝ)*(B : ℝ)^d)) := by
          have hcnt : cells.card ≤ roots.card * (b^d)^top :=
            (Finset.card_image_le (f := tileLower anchor B) (s := indices)).trans
              (fullBottomSites_card_le b top roots)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Nat.cast_le.mpr (by simpa [roots] using hcnt)
        _ = _ := by
          rw [hsites]
          push_cast
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d top]
          ring
    refine (integral_originalMarkedGapHit_le p rate hp p.property.2 corners inside cells hcell (K+1)).trans ?_
    apply (div_le_iff₀ (mul_pos hp hvol)).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)

end
end LorentzMirror.Affine.Raw
