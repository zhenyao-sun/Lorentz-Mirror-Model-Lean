import LorentzMirror.Affine.IdealPortLaw

open ProbabilityTheory MeasureTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

variable {d : ℕ}

/-- Changing the coin of the pair containing the specified port. -/
noncomputable def reversePairCoin (m : Matching d) (v : Port d) (c : Port d → Bool) :
    Port d → Bool :=
  fun j => orientCoin (decide (j = pairLeader m v)) (c j)

theorem pairLeader_eq_iff (m : Matching d) (v w : Port d) :
    pairLeader m v = pairLeader m w ↔ v = w ∨ v = m w := by
  constructor
  · unfold pairLeader
    split <;> split <;> intro h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by simpa only [Matching.apply_apply] using congrArg m h)
    · exact Or.inl (m.property.1.injective h)
  · rintro (rfl | rfl)
    · rfl
    · exact pairLeader_mate m w

theorem childOut_reversePairCoin (m : Matching d) (v : Port d) (c : Port d → Bool) :
    childOut m (reversePairCoin m v c) v = childOut m c v := by
  funext w
  by_cases hw : w = v
  · simp [childOut, hw]
  by_cases hm : w = m v
  · simp [childOut, hm]
  have h := not_or.mpr ⟨hw, hm⟩
  have hn : pairLeader m w ≠ pairLeader m v := fun he => h ((pairLeader_eq_iff m w v).mp he)
  simp [childOut, hw, hm, rootOut, reversePairCoin, hn, orientCoin]

theorem rootOut_reversePairCoin_at (m : Matching d) (v : Port d) (c : Port d → Bool) :
    rootOut m (reversePairCoin m v c) v = !(rootOut m c v) := by
  unfold rootOut reversePairCoin orientCoin
  simp only [decide_true, ite_true]
  cases (decide (v ≠ pairLeader m v)) <;> cases (c (pairLeader m v)) <;> rfl

theorem rootOut_eq_childOut_of_inward (m : Matching d) (v : Port d)
    (c : Port d → Bool) (h : rootOut m c v = false) :
    rootOut m c = childOut m c v := by
  funext w
  by_cases hw : w = v
  · simpa [childOut, hw] using h
  by_cases hm : w = m v
  · simp [hm, childOut, m.apply_ne v, rootOut_mate, h]
  simp [childOut, hw, hm]

/-- With a specified inward port at the marked root, conditioning its
fair pair signs gives exactly the forward-arrival local law. The test
may depend on the whole outgoing set. -/
theorem inward_rootOut_integral (m : Matching d) (v : Port d)
    (F : (Port d → Bool) → ℝ) :
    (∫ c, if rootOut m c v = false then F (rootOut m c) else 0 ∂localCoinLaw (Port d)) =
      1/2 * ∫ c, F (childOut m c v) ∂localCoinLaw (Port d) := by
  let μ := localCoinLaw (Port d)
  let g (c : Port d → Bool) := F (childOut m c v)
  let gIn (c : Port d → Bool) := if rootOut m c v = false then g c else 0
  let gOut (c : Port d → Bool) := if rootOut m c v = true then g c else 0
  have hflip : μ.map (reversePairCoin m v) = μ := flip_ideal_coins_law _
  have h (c : Port d → Bool) : gOut c = gIn (reversePairCoin m v c) := by
    change _ = if rootOut m (reversePairCoin m v c) v = false then
      F (childOut m (reversePairCoin m v c) v) else 0
    rw [rootOut_reversePairCoin_at, childOut_reversePairCoin]
    cases h : rootOut m c v <;> simp [gOut,g,h]
  have hi (f : (Port d → Bool) → ℝ) : Integrable f μ :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hsum : (fun c => gIn c + gOut c) = g := by
    funext c
    cases h : rootOut m c v <;> simp [gIn,gOut,h]
  have he : (∫ c, gIn c ∂μ) = ∫ c, gOut c ∂μ := by
    simp_rw [h]
    rw [← integral_map (measurable_of_countable (reversePairCoin m v)).aemeasurable
      (measurable_of_countable gIn).aestronglyMeasurable, hflip]
  have hadd : (∫ c, g c ∂μ) = (∫ c, gIn c ∂μ) + ∫ c, gOut c ∂μ := by
    rw [← hsum,integral_add (hi gIn) (hi gOut)]
  have hid : (fun c => if rootOut m c v = false then F (rootOut m c) else 0) = gIn := by
    funext c
    by_cases hh : rootOut m c v = false
    · rw [ite_eq_left hh]
      change _ = if rootOut m c v = false then F (childOut m c v) else 0
      rw [ite_eq_left hh,rootOut_eq_childOut_of_inward m v c hh]
    · simp [gIn,hh]
  rw [hid]
  change (∫ c, gIn c ∂μ) = 1 / 2 * ∫ c, g c ∂μ
  linarith only [he,hadd]

theorem card_inward_ports (m : Matching d) (c : Port d → Bool) :
    (Finset.univ.filter fun v => rootOut m c v = false).card = d := by
  apply card_outgoing_ports_eq m (fun v => !rootOut m c v)
  intro v
  simp [rootOut_mate]

/-- Summing the arrival law over specified ports reroots the marked
root cost with the indegree-d factor. This identity is valid for
arbitrary tests of the whole matching and outgoing set at the head. -/
theorem inward_palm_sum (m : Matching d) (F : (Port d → Bool) → ℝ) :
    (∑ v, (1/2 : ℝ) * ∫ c, F (childOut m c v) ∂localCoinLaw (Port d)) =
      (d : ℝ) * ∫ c, F (rootOut m c) ∂localCoinLaw (Port d) := by
  simp_rw [← inward_rootOut_integral]
  have hi (f : (Port d → Bool) → ℝ) : Integrable f (localCoinLaw (Port d)) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  rw [← integral_finsetSum Finset.univ (fun _ _ => hi _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with c
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card_inward_ports]

end LorentzMirror.Affine
