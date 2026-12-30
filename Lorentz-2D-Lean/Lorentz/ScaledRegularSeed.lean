module

public import Lorentz.SeedTranslation

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.ForwardPacking Lorentz.CenteredMean

/-- Fixed cost of returning from the regular target scale to the smaller
seed scale, using the unconditional forward iid comparison. -/
def seedDeficitCost (b : ℕ) : ℕ := 723 * 2^b

/-- The small-piece bound uses a further five-scale gap inside the seed
window. Its cutoff is selected before the physical field is read. -/
def comparisonSeedPieces (b C : ℕ) : ℕ := 4 * (369664 * C) * seedDeficitCost b

noncomputable def comparisonSeedDelta (b C : ℕ) : ℝ :=
  1 / (10000 * (comparisonSeedPieces b C + 1 : ℕ))

def scaledSeedPieces (b : ℕ) : ℕ := comparisonSeedPieces b (2^(b+5))

noncomputable def scaledSeedDelta (b : ℕ) : ℝ := comparisonSeedDelta b (2^(b+5))

/-- Extract a physical seed at a fixed dyadic deficit when the
small-piece packing is compared to the target by a fixed coefficient.
No regularity is required beyond this one comparison. -/
theorem exists_scaled_seed_crossing_mean_of_comparison (b C : ℕ) (hC₀ : 0 < C) :
    ∃ T : Finset (seedDomain (comparisonSeedDelta b C)),
      ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), b + 5 ≤ u →
        let w := u-b
        1 / (2 : ℝ)^w ≤ comparisonSeedDelta b C →
        κ q hq (w-5) ≤ (C : ℝ)*κ q hq u → (4 * seedDeficitCost b : ℕ) ≤ κ q hq u →
        ∃ a ∈ T,
          (1 + comparisonSeedDelta b C/2) * (seedHeight a.val + 4 * (comparisonSeedDelta b C/128)) ≤
            seedWidth a.val - 4 * (comparisonSeedDelta b C/128) ∧
          ∀ c : Vertex, (κ q hq u / (2*seedDeficitCost b)) / T.card ≤
            ∫ ω, ((seedCrossings (square c (64 * 2^w)) c.toPoint
              (regularSeedMesh w) (comparisonSeedDelta b C/128) a.val ω).card : ℝ) ∂iidLaw q hq := by
  let δ := comparisonSeedDelta b C
  let H := seedDeficitCost b
  let J := comparisonSeedPieces b C
  have hH : 0 < H := by dsimp [H,seedDeficitCost]; positivity
  have hJ : 0 < J := by dsimp [J,comparisonSeedPieces,seedDeficitCost]; positivity
  have hδ : 0 < δ := by dsimp [δ,comparisonSeedDelta]; positivity
  have hδ' : δ ≤ 1/10000 := by
    change 1 / (10000 * ((J+1 : ℕ) : ℝ)) ≤ 1 / 10000
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [show (0 : ℝ) ≤ J by positivity]
  have hcount : (999/1000 : ℝ) + 4 * (J : ℝ) * δ ≤ 1 := by
    change _ + 4 * (J:ℝ) * (1/(10000*((J+1 : ℕ):ℝ))) ≤ _
    push_cast
    rw [mul_one_div]
    have hb : ((4 : ℝ) * J) / (10000*((J:ℝ)+1)) ≤ 4/10000 := by
      apply (div_le_iff₀ (show 0 < 10000*((J:ℝ)+1) by positivity)).mpr
      linarith
    linarith
  obtain ⟨T,hT⟩ := exists_seed_crossing_mean_of_squarePacking_at δ hδ hδ' J hJ hcount
  refine ⟨T,?_⟩
  intro q hq u hu w hmesh hCompare hK
  have hw : 5 ≤ w := by dsimp [w]; omega
  let r : ℕ := 2^w
  have hr : 0 < r := by positivity
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcast : (r : ℝ) = (2 : ℝ)^w := by simp [r]
  have hC := kappa_le_forward q hq (u := w) (v := u) (Nat.sub_le _ _)
  have hOff : u-w = b := by dsimp [w]; omega
  rw [hOff] at hC
  have hC' : κ q hq u ≤ (H : ℝ) * κ q hq w := by
    simpa [H,seedDeficitCost] using hC
  have hSm := mean_seedSmallPacking_le_smaller q hq w 32 hw rfl
  let D : ℝ := 369664 * (C : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hUpper : (∫ ω, (seedSmallPacking ω w : ℝ) ∂iidLaw q hq) ≤ D * κ q hq u := by
    exact hSm.trans ((mul_le_mul_of_nonneg_left hCompare (by norm_num : (0 : ℝ) ≤ 369664)).trans_eq
      (by dsimp [D]; ring))
  have hJreal : (J : ℝ) = 4*D*(H : ℝ) := by simp [J,comparisonSeedPieces,D,H]
  have hPosH : (0 : ℝ) < H := by exact_mod_cast hH
  have hBig : 4*(H : ℝ) ≤ κ q hq u := by exact_mod_cast hK
  have hGap : κ q hq u / (2*(H : ℝ)) +
      (∫ ω, (seedSmallPacking ω w : ℝ) ∂iidLaw q hq) / J ≤
        ∫ ω, (scalePacking ω w : ℝ) ∂iidLaw q hq := by
    have hA : (∫ ω, (scalePacking ω w : ℝ) ∂iidLaw q hq) = κ q hq w - 1 := by unfold κ; ring
    rw [hA]
    have hcost : (∫ ω, (seedSmallPacking ω w : ℝ) ∂iidLaw q hq) / J ≤
        κ q hq u / (4*(H : ℝ)) := by
      rw [hJreal]
      refine (div_le_div_of_nonneg_right hUpper (by positivity)).trans_eq ?_
      field_simp
    have hBig' : 1 ≤ κ q hq u / (4*(H : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by simpa using hBig)
    have hLower : κ q hq u / (H : ℝ) ≤ κ q hq w :=
      (div_le_iff₀ hPosH).mpr (by simpa [mul_comm] using hC')
    have hsplit₁ : κ q hq u / (2*(H : ℝ)) = 2*(κ q hq u / (4*(H : ℝ))) := by field_simp; ring
    have hsplit₂ : κ q hq u / (H : ℝ) = 4*(κ q hq u / (4*(H : ℝ))) := by field_simp
    rw [hsplit₁]
    rw [hsplit₂] at hLower
    linarith only [hcost,hBig',hLower]
  have hrmesh : 0 < regularSeedMesh w := by unfold regularSeedMesh; positivity
  have hMesh₁ : regularSeedMesh w ≤ 1/4 := by
    have hInv : (1 : ℝ) / r ≤ 1/10000 := by rw [hcast]; exact hmesh.trans hδ'
    have hInv' : (10000 : ℝ) ≤ r := by
      have h := (div_le_iff₀ hrR).mp hInv
      linarith
    rw [regularSeedMesh,← hcast]
    apply (div_le_iff₀ (show 0 < 4*(r : ℝ) by positivity)).mpr
    linarith
  have hunit : (3/4 : ℝ) ≤ regularSeedMesh w * r := by
    rw [regularSeedMesh,← hcast,div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < 4*(r : ℝ) by positivity)).mpr
    linarith
  have hbox : regularSeedMesh w * ((8*r+1 : ℕ) : ℝ) ≤ 8 := by
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    rw [regularSeedMesh,← hcast,div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 4*(r : ℝ) by positivity)).mpr
    linarith
  have hwin : square 0 (8*r+1) ⊆ square 0 (64*r) := square_mono 0 (by omega)
  obtain ⟨a,ha,hshape,hMean⟩ := hT (iidLaw q hq) 0 (8*r) r hr (hcast.symm ▸ hmesh)
    (regularSeedMesh w) hrmesh hMesh₁ hunit hbox _ hwin (κ q hq u / (2*(H : ℝ))) (by
      exact div_pos (zero_lt_one.trans_le (one_le_κ q hq u)) (by positivity))
    (by simpa only [seedSmallPacking,scalePacking,hcast,r] using hGap)
  exact ⟨a,ha,hshape,fun c ↦ (mean_seedCrossings_translate c _ _ _ _ _ _).symm ▸ hMean⟩


/-- At an exponent-one regular index the charge comparison holds
uniformly over the full fixed deficit. -/
theorem exists_scaled_regular_seed_crossing_mean (b : ℕ) :
    ∃ T : Finset (seedDomain (scaledSeedDelta b)),
      ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), b + 5 ≤ u →
        let w := u-b
        1 / (2 : ℝ)^w ≤ scaledSeedDelta b →
        RegularOne (κ q hq) u → (4 * seedDeficitCost b : ℕ) ≤ κ q hq u →
        ∃ a ∈ T,
          (1 + scaledSeedDelta b/2) * (seedHeight a.val + 4 * (scaledSeedDelta b/128)) ≤
            seedWidth a.val - 4 * (scaledSeedDelta b/128) ∧
          ∀ c : Vertex, (κ q hq u / (2*seedDeficitCost b)) / T.card ≤
            ∫ ω, ((seedCrossings (square c (64 * 2^w)) c.toPoint
              (regularSeedMesh w) (scaledSeedDelta b/128) a.val ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨T,hT⟩ := exists_scaled_seed_crossing_mean_of_comparison b (2^(b+5)) (by positivity)
  refine ⟨T,?_⟩
  intro q hq u hu w hmesh hreg hK
  have hDiff : u-(w-5) = b+5 := by dsimp [w]; omega
  have hCompare : κ q hq (w-5) ≤ (2 : ℝ)^(b+5) * κ q hq u := by
    have h := hreg (w-5) (by dsimp [w]; omega)
    have he : (2 : ℝ)^(w-5) * 2^(b+5) = 2^u := by
      rw [← pow_add,← hDiff,Nat.add_sub_of_le (by dsimp [w]; omega)]
    rw [← he,mul_assoc] at h
    exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2^(w-5) by positivity)).mp h
  have hComp : κ q hq (w-5) ≤ ((2^(b+5) : ℕ) : ℝ) * κ q hq u := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hCompare
  exact hT q hq u hu hmesh hComp hK

/-- The tilted seed supply has the same exponential tail at every lattice
translate. The coefficient is fixed once the deficit and template family
are chosen. -/
theorem exists_scaled_regular_seed_crossing_lower_tail (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), b + 5 ≤ u →
        let w := u-b
        1 / (2 : ℝ)^w ≤ scaledSeedDelta b →
        RegularOne (κ q hq) u → (4 * seedDeficitCost b : ℕ) ≤ κ q hq u →
        ∃ a : seedDomain (scaledSeedDelta b),
          (1 + scaledSeedDelta b/2) * (seedHeight a.val + 4 * (scaledSeedDelta b/128)) ≤
            seedWidth a.val - 4 * (scaledSeedDelta b/128) ∧
          ∀ center : Vertex,
            (iidLaw q hq).real {ω | ((seedCrossings (square center (64 * 2^w)) center.toPoint
              (regularSeedMesh w) (scaledSeedDelta b/128) a.val ω).card : ℝ) ≤
                c * κ q hq u / 2} ≤ Real.exp (-(c * κ q hq u) / 1536) := by
  obtain ⟨T,hT⟩ := exists_scaled_regular_seed_crossing_mean b
  let c : ℝ := 1 / (2 * (seedDeficitCost b : ℝ) * ((T.card : ℝ)+1))
  have hcost : (0 : ℝ) < seedDeficitCost b := by
    dsimp [seedDeficitCost]
    positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro q hq u hu w hmesh hreg hK
  obtain ⟨a,ha,hshape,hM⟩ := hT q hq u hu hmesh hreg hK
  refine ⟨a,hshape,?_⟩
  intro center
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
  have hL : c * κ q hq u ≤ (κ q hq u / (2*(seedDeficitCost b : ℝ))) / T.card := by
    have hk : 0 ≤ κ q hq u := zero_le_one.trans (one_le_κ q hq u)
    have hb : κ q hq u / ((T.card : ℝ)+1) ≤ κ q hq u / T.card :=
      div_le_div_of_nonneg_left hk hTc (by linarith)
    calc
      _ = (1/(2*(seedDeficitCost b : ℝ))) * (κ q hq u / ((T.card : ℝ)+1)) := by
        dsimp [c]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ ≤ (1/(2*(seedDeficitCost b : ℝ))) * (κ q hq u / T.card) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  let W := square center (64 * 2^w)
  let cut := seedCut W center.toPoint (regularSeedMesh w) (scaledSeedDelta b/128) a.val
  let test := SeedGateCrossing center.toPoint (regularSeedMesh w) (scaledSeedDelta b/128) a.val
  have hsub : cut ⊆ W := fun _ h ↦ (Finset.mem_filter.mp h).1
  exact LocalCounts.windowCount_lower_tail_half_scale (sites := W)
    (fun _ : CutStub cut ↦ ()) (fun _ ↦ cut) id (fun _ ↦ test)
    (fun _ ↦ hsub) (fun u v hne ↦ (hne (Subsingleton.elim u v)).elim)
    (fun _ _ h ↦ LocalCounts.stub_eq_of_dart_eq h) q hq _ (hL.trans (hM center))

end Lorentz.Geometry
