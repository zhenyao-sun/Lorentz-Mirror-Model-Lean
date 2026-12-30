module

public import Lorentz.EntranceRouteCount
public import Lorentz.LowerULongCap
public import Lorentz.ArmCollisionSums.Scales

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory LocalCounts Adaptive

private theorem entrance_orientedCount_agree {inside : Finset Vertex} (test : List Dart → Prop)
    {ω Ω : Config} (h : ∀ v ∈ inside, ω v = Ω v) :
    orientedWindowCount inside test ω = orientedWindowCount inside test Ω := by
  classical
  unfold orientedWindowCount windowCount terminalCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  change test (a.trace ω) ↔ test (a.trace Ω)
  rw [a.trace_eq_of_agree h]

/-- A half-mean tail for the physically joined left-oriented routes. -/
theorem entranceTube_lower_tail_half (q : ℝ) (hq : 0 < q ∧ q < 1) (c : Vertex) (R g K : ℝ)
    (hMean : K ≤ ∫ ω, (entranceTubeCount c R g ω : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | (entranceTubeCount c R g ω : ℝ) ≤ K/2} ≤ Real.exp (-K/1536) := by
  let U := entranceUnionCut (entranceLegCut c R g)
  exact windowCount_lower_tail_half_scale (sites := U)
    (fun _ : CutStub U ↦ ()) (fun _ ↦ U) id (fun _ ↦ entranceTubeTraceTest c R g)
    (fun _ ↦ Finset.Subset.rfl) (fun a b hn ↦ (hn (Subsingleton.elim a b)).elim)
    (fun _ _ h ↦ stub_eq_of_dart_eq h) q hq K hMean

/-- Seven given *individual axial leg means* suffice for the lower mean and
lower tail of the actual joined trace. The rectangles may overlap. -/
theorem entranceTube_mean_tail_from_leg_means (q : ℝ) (hq : 0 < q ∧ q < 1) (c : Vertex) {R g : ℝ}
    (hR : 1000 ≤ R) (hg : |g| ≤ 0.4) (k M : ℕ)
    (hMeans : ∀ j : Fin 7, 2*(k:ℝ) ≤ ∫ ω, (orientedWindowCount (entranceLegCut c R g j)
      (entranceLegTest c R g j) ω : ℝ) ∂iidLaw q hq)
    (hCap : (∫ ω, (longCount (entranceUnionCut (entranceLegCut c R g)) Set.univ (R/1000) ω : ℝ)
      ∂iidLaw q hq) ≤ M)
    (hBudget : 7 * Real.exp (-(k : ℝ)/768) + Real.exp (-(M : ℝ)/192) ≤ 1/2) :
    let K := (k : ℝ)^7 / (2*(2*(finiteEnergy q).toReal)^6*(2*(2*(M:ℝ)+12))^6)
    (K ≤ ∫ ω, (entranceTubeCount c R g ω : ℝ) ∂iidLaw q hq) ∧
    (iidLaw q hq).real {ω | (entranceTubeCount c R g ω : ℝ) ≤ K/2} ≤ Real.exp (-K/1536) := by
  classical
  let μ := iidLaw q hq
  let U := entranceUnionCut (entranceLegCut c R g)
  let L (j : Fin 7) := orientedWindowCount (entranceLegCut c R g j) (entranceLegTest c R g j)
  let N := longCount U Set.univ (R/1000)
  let good := (Finset.univ : Finset (U → Pairing)).filter fun f ↦
    let Ω := extendFilling U f
    (∀ j : Fin 7, k ≤ L j Ω) ∧ N Ω ≤ 2*M
  let read (ω : Config) (v : U) := ω v
  let G := read ⁻¹' (good : Set (U → Pairing))
  have hGe (ω : Config) : ω ∈ G ↔ (∀ j : Fin 7, k ≤ L j ω) ∧ N ω ≤ 2*M := by
    let Ω := extendFilling U (read ω)
    have he (z : Vertex) (hz : z ∈ U) : Ω z = ω z := extendFilling_apply _ ⟨z,hz⟩
    have hl (j : Fin 7) : L j Ω = L j ω := entrance_orientedCount_agree _
      (fun z hz ↦ he z (entranceCut_subset_union _ j hz))
    have hn : N Ω = N ω := by
      have h := entrance_orientedCount_agree (spanTest Set.univ (R/1000)) he
      rw [orientedLongCount_eq, orientedLongCount_eq] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide) h
    simp only [G, Set.mem_preimage, Finset.mem_coe, good, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((∀ j : Fin 7, k ≤ L j Ω) ∧ N Ω ≤ 2*M) ↔ _
    simp only [hl, hn]
  let E (j : Fin 7) := {ω | L j ω < k}
  have hLower (j : Fin 7) : μ.real (E j) ≤ Real.exp (-(k:ℝ)/768) := by
    let cut := entranceLegCut c R g j
    have h := windowCount_lower_tail_half_scale (sites := cut)
      (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id (fun _ ↦ entranceLegTest c R g j)
      (fun _ ↦ Finset.Subset.rfl) (fun a b hn ↦ (hn (Subsingleton.elim a b)).elim)
      (fun _ _ h ↦ stub_eq_of_dart_eq h) q hq (2*(k:ℝ)) (hMeans j)
    have hle : E j ⊆ {ω | (L j ω : ℝ) ≤ (2*(k:ℝ))/2} := by
      intro ω hω
      change L j ω < k at hω
      change (L j ω : ℝ) ≤ _
      have h' : (L j ω : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt hω)
      linarith
    exact (measureReal_mono (μ := μ) hle).trans (by convert h using 1 <;> ring_nf)
  have hUpper : μ.real {ω | 2*M < N ω} ≤ Real.exp (-(M:ℝ)/192) := by
    have h := longCount_upper_tail_twice_scale U Set.univ (R/1000) q hq (M:ℝ) (Nat.cast_nonneg _) hCap
    refine (measureReal_mono (μ := μ) ?_).trans h
    intro ω hw
    change 2*M < N ω at hw
    change 2*(M:ℝ) ≤ (N ω : ℝ)
    exact_mod_cast (Nat.le_of_lt hw)
  have hUnion : μ.real (⋃ j, E j) ≤ 7 * Real.exp (-(k:ℝ)/768) := calc
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin 7, Real.exp (-(k:ℝ)/768) := Finset.sum_le_sum fun j _ ↦ hLower j
    _ = _ := by simp
  have hMiss : Gᶜ ⊆ (⋃ j, E j) ∪ {ω | 2*M < N ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, hGe, not_and_or, not_forall, not_le] at hω
    rcases hω with ⟨j, hj⟩ | h
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j,hj⟩)
    · exact Or.inr h
  have hHalf : (1/2 : ℝ) ≤ μ.real G := by
    have hm := (measureReal_mono (μ := μ) hMiss).trans (measureReal_union_le _ _)
    have hOne := measureReal_union_le (μ := μ) G Gᶜ
    rw [Set.union_compl_self, probReal_univ] at hOne
    linarith
  have h := entranceTube_mean_from_good q hq c hR hg k (2*M) good
    (fun f hf ↦ (Finset.mem_filter.mp hf).2)
  let D := (2*(finiteEnergy q).toReal)^6*(2*(2*(M:ℝ)+12))^6
  let K := (k : ℝ)^7 / (2*D)
  have hc : (1/2 : ℝ)*(k:ℝ)^7 ≤ D * ∫ ω, (entranceTubeCount c R g ω : ℝ) ∂μ := by
    refine (mul_le_mul_of_nonneg_right hHalf (by positivity : 0 ≤ (k:ℝ)^7)).trans ?_
    simpa [μ, D, G, read] using h
  have he : 0 < (finiteEnergy q).toReal := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  have hd : 0 < D := by dsimp [D]; positivity
  have hK : K ≤ ∫ ω, (entranceTubeCount c R g ω : ℝ) ∂μ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
    linarith
  have hResult := And.intro hK (entranceTube_lower_tail_half q hq c R g K hK)
  simpa [K, D, μ, mul_assoc] using hResult

/-- The actual entrance union cut has a uniform mean cap at its six
leftover span threshold. This uses the global backward comparison and
works for both the entrance cell and the rooted annulus radii. -/
theorem entranceTube_longCount_mean_le (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ)
    (hback : Lorentz.ArmCollisionSums.BackwardPackingBound q hq B) (c : Vertex)
    (v r : ℕ) (hv : 14 ≤ v) (hrlo : 2^(v-1) ≤ r) (hrhi : r ≤ 8*2^v) (g : ℝ) (hg : |g| ≤ 0.4) :
    let R : ℝ := (r : ℝ) + 1/2
    (∫ ω, (longCount (entranceUnionCut (entranceLegCut c R g)) Set.univ (R/1000) ω : ℝ) ∂iidLaw q hq) ≤
      (Fintype.card (ForwardPacking.DyadicGrid 32768) : ℝ) * B * (2 : ℝ)^14 * κ q hq v := by
  let w := v-14
  let R : ℝ := (r : ℝ)+1/2
  let U := entranceUnionCut (entranceLegCut c R g)
  have hvw : w+14 = v := by dsimp [w]; omega
  have hs : U ⊆ square c (8*(2^w*32768)) := by
    apply (entranceUnionCut_subset_square c r g hg).trans
    apply square_mono
    rw [← hvw, pow_add] at hrhi
    exact hrhi.trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (2 ^ w) (by decide : (2 : ℕ)^14 ≤ 32768)))
  have hSpan : 4*(2 : ℝ)^w ≤ R/1000 := by
    have h : (2 : ℝ)^(v-1) ≤ r := by exact_mod_cast hrlo
    rw [show v-1 = w+13 by omega, pow_add] at h
    norm_num at h
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr
    dsimp [R]
    linarith
  have hmon (ω : Config) : longCount U Set.univ (R/1000) ω ≤ longCount U Set.univ (4*(2:ℝ)^w) ω := by
    classical
    apply Finset.card_le_card
    intro a ha
    obtain ⟨hm, ⟨x, hx, y, hy, hspan⟩, hsmall⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm, ⟨x, hx, y, hy, hSpan.trans hspan⟩, hsmall⟩
  have hb := hback w v (by omega)
  rw [show v-w = 14 by omega] at hb
  calc
    _ ≤ ∫ ω, (longCount U Set.univ (4*(2:ℝ)^w) ω : ℝ) ∂iidLaw q hq :=
      integral_mono (integrable_longCount_comp _ _ _ _ Nat.cast) (integrable_longCount_comp _ _ _ _ Nat.cast)
        (fun ω ↦ Nat.cast_le.mpr (hmon ω))
    _ ≤ (Fintype.card (ForwardPacking.DyadicGrid 32768) : ℝ) * κ q hq w :=
      mean_longCount_le_dyadic_cover_local q hq w 32768 (by decide) U c Set.univ hs
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity :
        0 ≤ (Fintype.card (ForwardPacking.DyadicGrid 32768) : ℝ))

end Lorentz.Geometry
