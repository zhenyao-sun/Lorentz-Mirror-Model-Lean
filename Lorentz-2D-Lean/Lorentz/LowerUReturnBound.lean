module

public import Lorentz.LowerUMean

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery Lorentz.LocalCounts Lorentz.Adaptive MeasureTheory

private theorem orientedCount_eq_of_agree {inside : Finset Vertex} (test : List Dart → Prop)
    {ω ω' : Config} (h : ∀ v ∈ inside, ω v = ω' v) :
    orientedWindowCount inside test ω = orientedWindowCount inside test ω' := by
  classical
  unfold orientedWindowCount windowCount terminalCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro a _
  change test (a.trace ω) ↔ test (a.trace ω')
  rw [a.trace_eq_of_agree h]

private theorem longCount_eq_of_agree {inside : Finset Vertex} (region : Set Point) (span : ℝ)
    {ω ω' : Config} (h : ∀ v ∈ inside, ω v = ω' v) :
    longCount inside region span ω = longCount inside region span ω' := by
  have he := orientedCount_eq_of_agree (spanTest region span) h
  rw [orientedLongCount_eq, orientedLongCount_eq] at he
  omega

/-- The actual fixed axial U-return count has an exponential lower tail from
three individual rectangle mean lower bounds and the long-path mean upper
bound for their common cut. No independence of the rectangles is required. -/
theorem lowerU_return_bound_from_rectangle_means (near : Vertex) (m : ℕ) (hm : 0 < m)
    (inside : Finset Vertex) (q : ℝ) (hq : 0 < q ∧ q < 1) (k M : ℕ)
    (hsub : lowerUCut (supportingTangentIndex near.1 (16*m) * (16*m : ℕ))
      (lowerSupportRow near.2 (16*m)) m ⊆ inside)
    (hline : ∀ z ∈ inside, lowerSupportRow near.2 (16*m) < z.2)
    (hMeans : let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
      let y := lowerSupportRow near.2 (16*m)
      (2*(k:ℝ) ≤ ∫ ω, (orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (2*(k:ℝ) ≤ ∫ ω, (orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (2*(k:ℝ) ≤ ∫ ω, (orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω : ℝ) ∂iidLaw q hq) ∧
      (∫ ω, (longCount (lowerUCut x y m) Set.univ m ω : ℝ) ∂iidLaw q hq) ≤ M)
    (hBudget : 3 * Real.exp (-(k : ℝ)/768) + Real.exp (-(M : ℝ)/192) ≤ 1/2) :
    let K := (k : ℝ)^3 / (8 * (finiteEnergy q).toReal^2 * (2*(2*(M:ℝ)+4))^2)
    K ≤ (∫ ω, ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ∂iidLaw q hq) ∧
    (iidLaw q hq).real {ω | ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ≤ K/2} ≤
      Real.exp (-K/1536) := by
  classical
  let x : ℤ := supportingTangentIndex near.1 (16*m) * (16*m : ℕ)
  let y := lowerSupportRow near.2 (16*m)
  let μ := iidLaw q hq
  let L := orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m)
  let C := orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m)
  let R := orientedWindowCount (lowerURight x y m) (lowerURightTest x y m)
  let N := longCount (lowerUCut x y m) Set.univ (m : ℝ)
  let good := (Finset.univ : Finset (inside → Pairing)).filter fun f ↦
    let ω := extendFilling inside f
    k ≤ L ω ∧ k ≤ C ω ∧ k ≤ R ω ∧ N ω ≤ 2*M
  let read (ω : Config) (v : inside) := ω v
  let G := read ⁻¹' (good : Set (inside → Pairing))
  have hG : MeasurableSet G := good.finite_toSet.measurableSet.preimage
    (.of_eval fun v ↦ measurable_pi_apply v.val)
  have hGe (ω : Config) : ω ∈ G ↔ k ≤ L ω ∧ k ≤ C ω ∧ k ≤ R ω ∧ N ω ≤ 2*M := by
    let Ω := extendFilling inside (read ω)
    have he (z : Vertex) (hz : z ∈ inside) : Ω z = ω z := extendFilling_apply _ ⟨z,hz⟩
    have hl : L Ω = L ω := orientedCount_eq_of_agree _ (fun z hz ↦ he z (hsub (lowerULeftSub x y m hz)))
    have hc : C Ω = C ω := orientedCount_eq_of_agree _ (fun z hz ↦ he z (hsub (lowerUCenterSub x y m hz)))
    have hr : R Ω = R ω := orientedCount_eq_of_agree _ (fun z hz ↦ he z (hsub (lowerURightSub x y m hz)))
    have hn : N Ω = N ω := longCount_eq_of_agree _ _ (fun z hz ↦ he z (hsub hz))
    simp only [G, Set.mem_preimage, Finset.mem_coe, good, Finset.mem_filter, Finset.mem_univ, true_and]
    change (k ≤ L Ω ∧ k ≤ C Ω ∧ k ≤ R Ω ∧ N Ω ≤ 2*M) ↔ _
    rw [hl,hc,hr,hn]
  have hLower (cut : Finset Vertex) (test : List Dart → Prop)
      (hmean : 2*(k:ℝ) ≤ ∫ ω, (orientedWindowCount cut test ω : ℝ) ∂μ) :
      μ.real {ω | orientedWindowCount cut test ω < k} ≤ Real.exp (-(k:ℝ)/768) := by
    have h := windowCount_lower_tail_half_scale (sites := cut)
      (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id (fun _ ↦ test)
      (fun _ ↦ Finset.Subset.refl _) (fun a b hn ↦ (hn (Subsingleton.elim a b)).elim)
      (fun _ _ h ↦ stub_eq_of_dart_eq h) q hq (2*(k:ℝ)) hmean
    have hle : {ω | orientedWindowCount cut test ω < k} ⊆
        {ω | (orientedWindowCount cut test ω : ℝ) ≤ (2*(k:ℝ))/2} := by
      intro ω hω
      change (orientedWindowCount cut test ω : ℝ) ≤ _
      have h' : (orientedWindowCount cut test ω : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt hω)
      linarith
    exact (measureReal_mono (μ := μ) hle).trans (by
      convert h using 1
      ring_nf)
  have hL := hLower (lowerULeft x y m) (lowerULeftTest x y m) hMeans.1
  have hC := hLower (lowerUCenter x y m) (lowerUCenterTest x y m) hMeans.2.1
  have hR := hLower (lowerURight x y m) (lowerURightTest x y m) hMeans.2.2.1
  have hN : μ.real {ω | 2*M < N ω} ≤ Real.exp (-(M:ℝ)/192) := by
    have h := longCount_upper_tail_twice_scale (lowerUCut x y m) Set.univ (m:ℝ) q hq (M:ℝ)
      (Nat.cast_nonneg _) hMeans.2.2.2
    refine (measureReal_mono (μ := μ) ?_).trans h
    intro ω hω
    change 2*(M:ℝ) ≤ (N ω : ℝ)
    exact_mod_cast (Nat.le_of_lt hω)
  have hmiss : Gᶜ ⊆ {ω | L ω < k} ∪ ({ω | C ω < k} ∪ ({ω | R ω < k} ∪ {ω | 2*M < N ω})) := by
    intro ω hω
    simp only [Set.mem_compl_iff, hGe] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hFail : μ.real Gᶜ ≤ 1/2 := by
    refine (measureReal_mono (μ := μ) hmiss).trans ?_
    have ha := measureReal_union_le (μ := μ) {ω | L ω < k} ({ω | C ω < k} ∪ ({ω | R ω < k} ∪ {ω | 2*M < N ω}))
    have hb := measureReal_union_le (μ := μ) {ω | C ω < k} ({ω | R ω < k} ∪ {ω | 2*M < N ω})
    have hc := measureReal_union_le (μ := μ) {ω | R ω < k} {ω | 2*M < N ω}
    linarith
  have hsum := measureReal_add_measureReal_compl (μ := μ) hG
  have huniv : μ.real Set.univ = 1 := by simp [measureReal_def, μ]
  have hHalf : 1/2 ≤ μ.real G := by linarith
  have hm₀ := lowerU_mean_from_good_rectangles near m hm inside q hq k (2*M) good hsub hline
    (fun f hf ↦ (Finset.mem_filter.mp hf).2)
  have hProd : (1/2 : ℝ)*(k:ℝ)^3 ≤ μ.real G * (k:ℝ)^3 :=
    mul_le_mul_of_nonneg_right hHalf (by positivity)
  let D := 4 * (finiteEnergy q).toReal^2 * (2*(2*(M:ℝ)+4))^2
  let E := ∫ ω, ((lowerReturnStarts inside near (16*m) ω).card : ℝ) ∂μ
  have hm₁ : (1/2 : ℝ)*(k:ℝ)^3 ≤ D * E := hProd.trans (by
    simpa [D,E,G,read,μ] using hm₀)
  have hEnergy : 0 < (finiteEnergy q).toReal := by
    apply ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : (k:ℝ)^3 / (8 * (finiteEnergy q).toReal^2 * (2*(2*(M:ℝ)+4))^2) ≤ E := by
    rw [show 8 * (finiteEnergy q).toReal^2 * (2*(2*(M:ℝ)+4))^2 = 2*D by dsimp [D]; ring]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hm₁]
  exact ⟨hK,lowerReturnStarts_lower_tail_half_mean inside near (16*m) q hq _ hK⟩

end Lorentz.Geometry
