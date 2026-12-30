module

public import Lorentz.RectangleElongation.Boxes
public import Lorentz.RectangleElongation.Weights
public import Lorentz.AxialSeed.RankStripTemplate

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical MeasureTheory Lorentz.Geometry Lorentz.RankedSeedBridge

/-- Projected box counts use the same physical traces as seed templates. -/
theorem projected_crossing_card (W : Finset Vertex) (axis : SeedData) (R : ProjectedBox)
    (ω : Config) :
    (crossingStarts (boxCut W axis R) (LeftGate axis R) (RightGate axis R) ω).card =
      (seedCrossings W (0,0) 1 0 (boxTemplate axis R) ω).card := by
  unfold seedCrossings
  rw [← boxCut_eq_seedCut]
  unfold crossingStarts
  congr 1
  exact Finset.filter_congr fun a _ ↦ leftRight_iff_seed axis R a ω

def axialDirection : SeedData := ((1,0),(0,0),(0,0))

noncomputable def axialSeedBox (s top : ℤ) : ProjectedBox :=
  ⟨-(1/2 : ℝ),20*(s : ℝ)+1/2,-(s : ℝ)-1/2,(top : ℝ)+1/2⟩

theorem axial_projection_card (s top : ℤ) (ω : Config) :
    (crossingStarts (boxCut (axialRectangle 0 (20*s) (-s) top)
      axialDirection (axialSeedBox s top)) (LeftGate axialDirection (axialSeedBox s top))
      (RightGate axialDirection (axialSeedBox s top)) ω).card =
        (AxialSeed.axialStarts (inside := axialRectangle 0 (20*s) (-s) top) s ω).card := by
  rw [projected_crossing_card]
  exact AxialSeed.axialTemplate_card s top ω

noncomputable def canonicalRankBox (u : ℕ) : ProjectedBox :=
  ⟨-((2^u : ℕ) : ℝ)-1/2,((2^u : ℕ) : ℝ)+1/2,
    -((2^u/32 : ℕ) : ℝ)-1/2,((2^u/32 : ℕ) : ℝ)+1/2⟩

theorem canonicalRankBox_template (u : ℕ) :
    boxTemplate axialDirection (canonicalRankBox u) = AxialSeed.rankStripTemplate u 1 0 := by
  simp [boxTemplate,axialDirection,canonicalRankBox,AxialSeed.rankStripTemplate]

theorem canonicalRankBox_card (u : ℕ) (ω : Config) :
    (crossingStarts (boxCut (AxialSeed.rankStripCut u) axialDirection (canonicalRankBox u))
      (LeftGate axialDirection (canonicalRankBox u)) (RightGate axialDirection (canonicalRankBox u)) ω).card =
        (AxialSeed.rankStripStarts u ω).card := by
  rw [projected_crossing_card,canonicalRankBox_template]
  exact AxialSeed.rankStripTemplate_card u (by norm_num) ω

/-- The destination of axial elongation feeds the actual backward-rank
statistic at the exact lattice columns and rows of its finite strip. -/
theorem mean_canonicalRankBox_le_stripCount (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) :
    (∫ ω, ((crossingStarts (boxCut (AxialSeed.rankStripCut u) axialDirection (canonicalRankBox u))
      (LeftGate axialDirection (canonicalRankBox u)) (RightGate axialDirection (canonicalRankBox u)) ω).card : ℝ)
      ∂iidLaw q hq) ≤ ∫ ω, stripCount u ω ∂iidLaw q hq := by
  simpa only [canonicalRankBox_card] using AxialSeed.mean_rankStrip_le_canonical q hq u


/-- A larger working window has the same exact rank cut provided it
contains the canonical integer rectangle. -/
theorem canonicalRankBox_cut_of_subset (u : ℕ) (W : Finset Vertex)
    (hW : AxialSeed.rankStripCut u ⊆ W) :
    boxCut W axialDirection (canonicalRankBox u) = AxialSeed.rankStripCut u := by
  have he := boxCut_eq_seedCut (AxialSeed.rankStripCut u) axialDirection (canonicalRankBox u)
  rw [canonicalRankBox_template,AxialSeed.rankStripTemplate_cut u (by norm_num)] at he
  ext v
  constructor
  · intro hv
    obtain ⟨_,hL,hR,hB,hT⟩ := mem_boxCut.mp hv
    simp only [canonicalRankBox,axialDirection,seedLong,seedShort,Vertex.toPoint,
      one_mul,zero_mul,neg_zero,add_zero,zero_add] at hL hR hB hT
    have hIntLo (x : ℤ) (n : ℕ) (h : -(n : ℝ)-1/2 < x) : -(n : ℤ) ≤ x := by
      by_contra! hh
      have h' : (x : ℝ) ≤ -(n : ℝ)-1 := by exact_mod_cast (show x ≤ -(n : ℤ)-1 by omega)
      linarith only [h,h']
    have hIntHi (x : ℤ) (n : ℕ) (h : (x : ℝ) < (n : ℝ)+1/2) : x ≤ (n : ℤ) := by
      by_contra! hh
      have h' : (n : ℝ)+1 ≤ x := by exact_mod_cast (show (n : ℤ)+1 ≤ x by omega)
      linarith only [h,h']
    exact (AxialSeed.mem_rankStripCut u v).mpr
      ⟨hIntLo _ _ hL,hIntHi _ _ hR,abs_le.mpr ⟨hIntLo _ _ hB,hIntHi _ _ hT⟩⟩
  · intro hv
    have hv' : v ∈ boxCut (AxialSeed.rankStripCut u) axialDirection (canonicalRankBox u) := he.symm ▸ hv
    exact mem_boxCut.mpr ⟨hW hv,(mem_boxCut.mp hv').2⟩

theorem mean_canonicalRankBox_in_window_le_stripCount (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u : ℕ) (W : Finset Vertex) (hW : AxialSeed.rankStripCut u ⊆ W) :
    (∫ ω, ((crossingStarts (boxCut W axialDirection (canonicalRankBox u))
      (LeftGate axialDirection (canonicalRankBox u)) (RightGate axialDirection (canonicalRankBox u)) ω).card : ℝ)
      ∂iidLaw q hq) ≤ ∫ ω, stripCount u ω ∂iidLaw q hq := by
  have he := canonicalRankBox_cut_of_subset u W hW
  have h₀ := canonicalRankBox_cut_of_subset u (AxialSeed.rankStripCut u) (fun _ h ↦ h)
  have h := mean_canonicalRankBox_le_stripCount q hq u
  rw [h₀] at h
  rw [he]
  exact h

end Lorentz.RectangleElongation
