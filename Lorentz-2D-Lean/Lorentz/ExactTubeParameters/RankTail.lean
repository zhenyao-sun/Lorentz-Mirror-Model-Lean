module

public import Lorentz.ExactTubeParameters.AxialPropagation
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.LocalCounts
  Lorentz.RankedSeedBridge Lorentz.PackingExits

theorem shiftedBox_zero (axis : SeedData) (T : ProjectedBox) :
    shiftedBox axis 0 T = T := by
  have h : (0 : Vertex).toPoint = (0,0) := by
    change ((↑(0 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ)) = (0,0)
    simp
  cases T
  simp [shiftedBox,h,seedLong,seedShort]

theorem rank_cut_in_work_window (u R : ℕ) (hR : 0 < R) :
    AxialSeed.rankStripCut u ⊆ square 0 (R*2^u) := by
  intro v hv
  obtain ⟨hx₀,hx₁,hy⟩ := (AxialSeed.mem_rankStripCut u v).mp hv
  have hSmall : (2^u/32 : ℕ) ≤ 2^u := Nat.div_le_self _ _
  have hBig : (2^u : ℕ) ≤ R*2^u := by
    have h := Nat.mul_le_mul_right ((2 : ℕ)^u) (show 1 ≤ R by omega)
    simpa only [one_mul] using h
  have hS : ((2^u/32 : ℕ) : ℤ) ≤ ((2^u : ℕ) : ℤ) := by exact_mod_cast hSmall
  have hB : ((2^u : ℕ) : ℤ) ≤ ((R*2^u : ℕ) : ℤ) := by exact_mod_cast hBig
  have h := abs_le.mp hy
  apply (mem_square _ _ _).mpr
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
  omega

/-- The physical rank-strip mean and its lower tail, with every finite
cover and scale constant supplied by the common parameter choice. -/
theorem exists_canonical_rank_strip_supply (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ out threshold : ℝ, 0 < out ∧ 0 < threshold ∧
      ∀ (u : ℕ) (m α : ℝ), 0 ≤ m → m ≤ 1 → 1/2 ≤ α → α ≤ 1 →
        α^2+(m*α)^2=1 → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        TiltedSeedInput q hq u c d m α →
        (out*κ q hq u ≤ ∫ ω, stripCount u ω ∂iidLaw q hq) ∧
        ((iidLaw q hq).real {ω | stripCount u ω ≤ out*κ q hq u/2} ≤
          Real.exp (-(out*κ q hq u)/1536)) := by
  obtain ⟨out,L,R,ho,hL,hR,hA⟩ := exists_axial_destination_mean q hq c d hc hd
  let L' := 723*(1+(smallPackingCap : ℝ))*scale 27+1
  let threshold := max L L'
  refine ⟨out,threshold,ho,hL.trans_le (le_max_left _ _),?_⟩
  intro u m α hm hm₁ hα hα₁ hUnit hReg hLarge S
  have hu := fine_index_of_kappa q hq u 27 ((le_max_right _ _).trans hLarge)
  have hs := scale_one_le u
  obtain ⟨hWidth,hHeight,hBounds⟩ := canonical_rank_box_size (by omega : 5 ≤ u)
  let W := square 0 (R*2^u)
  let T := canonicalRankBox u
  have hCut : AxialSeed.rankStripCut u ⊆ W := rank_cut_in_work_window u R hR
  have hDst := hA u m α hu hm hm₁ hα hα₁ hUnit hReg ((le_max_left _ _).trans hLarge) S
    T (hBounds.mono (by linarith only [hs]))
    (by change _ ≤ boxWidth (canonicalRankBox u); linarith only [hWidth,hs])
    (by change boxWidth (canonicalRankBox u) ≤ _; linarith only [hWidth,hs])
    (by change _ ≤ boxHeight (canonicalRankBox u); linarith only [hHeight,hs])
    axialDirection (Or.inl rfl) 0
  rw [shiftedBox_zero] at hDst
  refine ⟨hDst.trans (mean_canonicalRankBox_in_window_le_stripCount q hq u W hCut),?_⟩
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (gate_count_lower_tail (boxCut W axialDirection T) (LeftGate axialDirection T)
      (RightGate axialDirection T) q hq (out*κ q hq u) hDst)
  intro ω hω
  change stripCount u ω ≤ out*κ q hq u/2 at hω
  apply Set.mem_ofPred_eq.mpr
  have hCard : (crossingStarts (boxCut W axialDirection T) (LeftGate axialDirection T)
      (RightGate axialDirection T) ω).card = (AxialSeed.rankStripStarts u ω).card := by
    have h := canonicalRankBox_card u ω
    rw [canonicalRankBox_cut_of_subset u _ (fun _ h ↦ h)] at h
    rw [show T = canonicalRankBox u from rfl,canonicalRankBox_cut_of_subset u W hCut]
    exact h
  rw [hCard]
  exact (AxialSeed.rankStripCount_le_canonical u ω).trans hω

/-- The bounded-mean exceptions are absorbed into one prefactor of the
exponential failure bound. A seed is needed only above that threshold. -/
theorem canonical_rank_tail_of_normalized_seed_provider (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ out threshold C : ℝ, 0 < out ∧ 0 < threshold ∧ 0 < C ∧
      ∀ (u : ℕ), RegularOne (κ q hq) u →
        (threshold ≤ κ q hq u → ∃ m α : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ 1/2 ≤ α ∧ α ≤ 1 ∧
          α^2+(m*α)^2=1 ∧ Nonempty (TiltedSeedInput q hq u c d m α)) →
        (iidLaw q hq).real {ω | stripCount u ω ≤ out*κ q hq u/2} ≤
          C * Real.exp (-(out*κ q hq u)/1536) := by
  obtain ⟨out,L,ho,hL,h⟩ := exists_canonical_rank_strip_supply q hq c d hc hd
  let C := Real.exp (out*L/1536)
  have hC : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨out,L,C,ho,hL,Real.exp_pos _,?_⟩
  intro u hReg hSeed
  by_cases hLarge : L ≤ κ q hq u
  · obtain ⟨m,α,hm,hm₁,hα,hα₁,hUnit,⟨S⟩⟩ := hSeed hLarge
    exact (h u m α hm hm₁ hα hα₁ hUnit hReg hLarge S).2.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hC)
  · refine measureReal_le_one.trans ?_
    rw [show C = Real.exp (out*L/1536) from rfl,← Real.exp_add]
    apply Real.one_le_exp
    have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge hLarge).le ho.le
    linarith only [hh]

end Lorentz.ExactTubeParameters
