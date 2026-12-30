import LorentzMirror.Homogenization.RareRoot.InfiniteGroundedCharge

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d B : ℕ} [NeZero B]

/-- The physical comparison radius that covers the coarse `4L`
observation cube from each root slot inside its base cell. -/
def groundedComparisonRadius (B L : ℕ) : ℕ := B * (4*L+1)

theorem coarseWindow_inside_groundedComparison (root x : Site d) (L : ℕ)
    (hroot : root ∈ CutVolume.cellSites 0 B)
    (hx : cellWithin (4*L) (gridCellIndex B x) 0) :
    cellWithin (groundedComparisonRadius B L) x root := by
  intro i
  have hb : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  have hr := mem_cellSites_iff_coordinates.mp hroot i
  simp only [Pi.zero_apply,zero_add] at hr
  have hi := abs_le.mp (hx i)
  simp only [Pi.zero_apply,sub_zero] at hi
  change -((4*L : ℕ) : ℤ) ≤ x i / (B : ℤ) ∧ x i / (B : ℤ) ≤ ((4*L : ℕ) : ℤ) at hi
  have h₁ := (Int.le_ediv_iff_mul_le hb).mp hi.1
  have h₂ := (Int.ediv_lt_iff_lt_mul hb).mp (show x i / (B : ℤ) < ((4*L : ℕ) : ℤ)+1 by omega)
  change |x i-root i| ≤ (groundedComparisonRadius B L : ℤ)
  rw [abs_le]
  unfold groundedComparisonRadius
  push_cast at h₁ h₂ ⊢
  constructor <;> nlinarith [hr.1,hr.2]

theorem groundedCutCap_inside_coarseWindow (root x : Site d) (L : ℕ) (hL : 0 < L)
    (hroot : root ∈ CutVolume.cellSites 0 B)
    (hx : cellWithin (groundedComparisonRadius B L+groundedComparisonRadius B L) x root) :
    cellWithin (10*L) (gridCellIndex B x) 0 := by
  intro i
  have hb : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  have hl : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hr := mem_cellSites_iff_coordinates.mp hroot i
  simp only [Pi.zero_apply,zero_add] at hr
  have hi := abs_le.mp (hx i)
  change |x i / (B : ℤ) - (0 : Site d) i| ≤ ((10*L : ℕ) : ℤ)
  simp only [Pi.zero_apply,sub_zero]
  rw [abs_le]
  constructor
  · apply (Int.le_ediv_iff_mul_le hb).mpr
    unfold groundedComparisonRadius at hi
    push_cast at hi ⊢
    nlinarith [hi.1,hr.1,mul_nonneg (sub_nonneg.mpr hl) hb.le]
  · suffices x i / (B : ℤ) < ((10*L : ℕ) : ℤ) + 1 by omega
    apply (Int.ediv_lt_iff_lt_mul hb).mpr
    unfold groundedComparisonRadius at hi
    push_cast at hi ⊢
    nlinarith [hi.2,hr.2,mul_nonneg (sub_nonneg.mpr hl) hb.le]

/-- The original physical cut slots incident to the coarse
`D_{10L}` box, using the positive base site for each bond. The
containing physical cube is only a finite enumeration of these slots. -/
noncomputable def groundedCoarseCutSlots (B L : ℕ) (cut : PhysicalBond d → Bool) : Finset (PositiveRootSlot d) :=
  (physicalRootWindow 0 (groundedComparisonRadius B (3*L))).filter fun a =>
    cut a.bond = true ∧ cellWithin (10*L) (gridCellIndex B a.1) 0

theorem groundedPhysicalCutCount_le_coarse (root : Site d) (L : ℕ) (hL : 0 < L)
    (hroot : root ∈ CutVolume.cellSites 0 B) (cut : PhysicalBond d → Bool) :
    ((physicalRootWindow root (groundedComparisonRadius B L+groundedComparisonRadius B L)).filter
      fun a => cut a.bond = true).card ≤ (groundedCoarseCutSlots B L cut).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha,hcut⟩ := Finset.mem_filter.mp ha
  have hwindow := (mem_physicalRootWindow root _ a).mp ha
  have hcoarse := groundedCutCap_inside_coarseWindow root a.1 L hL hroot hwindow
  refine Finset.mem_filter.mpr ⟨(mem_physicalRootWindow 0 _ a).mpr ?_,hcut,hcoarse⟩
  intro i
  have hri := mem_cellSites_iff_coordinates.mp hroot i
  simp only [Pi.zero_apply,zero_add] at hri
  have hi := abs_le.mp (hwindow i)
  have hbi : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  have hl : (1 : ℤ) ≤ L := by exact_mod_cast hL
  change |a.1 i - (0 : Site d) i| ≤ (groundedComparisonRadius B (3*L) : ℤ)
  simp only [Pi.zero_apply,sub_zero]
  rw [abs_le]
  unfold groundedComparisonRadius at hi ⊢
  push_cast at hi ⊢
  constructor <;> nlinarith [hi.1,hi.2,hri.1,hri.2,mul_nonneg (sub_nonneg.mpr hl) hbi.le]

variable {b : ℕ} [NeZero b]

/-- The original grounded squared energy of all physical jumps with
at least one end in the coarse observation window `D_{4L}`. -/
noncomputable def rootedInfiniteCoarseEnergy (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (scale : ℕ) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  let A := rootedInfiniteChart (B := B) L M K h rank z
  ∑' a : PhysicalDart d, if rootedInfiniteArrowName (B := B) L M K h rank z a then
    let c := rootedInfiniteArrowEnd (B := B) L M K h z a
    if cellWithin (4*scale) (gridCellIndex B (namedChargeSite a)) 0 ∨
      cellWithin (4*scale) (gridCellIndex B (namedChargeSite c)) 0 then
      ENNReal.ofReal (Complex.normSq (groundedChartValue A f c - groundedChartValue A f a))
    else 0 else 0

/-- The stationary grounded-energy half of (25) on the actual
escaping two-source law. The hypothesis on the supplied good event is
exactly its coarse cut cap. The constant is uniform in the physical
cut rate and can be used at the cap-one fixed windows for the split
limit. -/
theorem escapingSignedPalm_coarseEnergy_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale H : ℕ) (hscale : 0 < scale)
    (G : Set (RootedSignedSample b d))
    (hG : ∀ z ∈ G, (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ H) :
    (∫⁻ z, if z ∈ G then rootedInfiniteCoarseEnergy (B := B) L M K h rank
      (groundedFourierPayoff k ε) scale z else 0
      ∂escapingSignedPalm (b := b) p rate r.state rank) ≤
      ENNReal.ofReal ((24*d*H : ℝ) * (B : ℝ)^d) /
        (environmentLaw d p {ω | Nonreturning ω r.state}) := by
  refine (lintegral_mono_ae ?_).trans (escapingSignedPalm_groundedChargeAt_le_uniform
    L M K h rank hr hb p rate hpos k ε r hrCell (groundedComparisonRadius B scale) H)
  filter_upwards [escapingSignedPalm_ae_graphSources (B := B) rank hr hb p rate r.state] with z hz
  by_cases hg : z ∈ G
  · rw [ite_eq_left hg]
    have hcap := (groundedPhysicalCutCount_le_coarse r.1 scale hscale hrCell (sampleCut z.1)).trans (hG z hg)
    unfold rootedInfiniteCoarseEnergy rootedInfiniteGroundedChargeAt
    dsimp only
    rw [ite_eq_left ⟨hz.1,hz.2,hcap⟩]
    apply ENNReal.tsum_le_tsum
    intro a
    split_ifs with ha hw
    · apply ENNReal.ofReal_le_ofReal
      unfold namedGroundedCost
      dsimp only
      rcases hw with h₁ | h₂
      · rw [ite_eq_left (coarseWindow_inside_groundedComparison r.1 _ scale hrCell h₁)]
        exact le_add_of_nonneg_right (by split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl)
      · rw [ite_eq_left (coarseWindow_inside_groundedComparison r.1 _ scale hrCell h₂)]
        exact le_add_of_nonneg_left (by split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl)
    · exact bot_le
    · exact le_rfl
  · simp [hg]

end LorentzMirror.Homogenization
