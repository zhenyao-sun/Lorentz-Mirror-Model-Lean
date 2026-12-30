module

public import Lorentz.ExactTubeParameters.Crossbar
public import Lorentz.ExactTubeParameters.SeedInput
public import Lorentz.SeedOctant
public import Lorentz.LowerUAxialTemplates
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.ExactTubeParameters

open Classical MeasureTheory Lorentz.Geometry Lorentz.RectangleElongation Lorentz.LocalCounts
  Lorentz.PackingExits

/-- 03's checked normalized initial seed supplies the only probabilistic
input of the rectangle iteration. The deficit is fixed at sixty. -/
theorem exists_checked_tilted_seed_input (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ c d L : ℝ, 0 < c ∧ 0 < d ∧ 0 < L ∧
      ∀ u : ℕ, RegularOne (κ q hq) u → L ≤ κ q hq u →
        ∃ m α : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ 1/2 ≤ α ∧ α ≤ 1 ∧
          α^2+(m*α)^2=1 ∧ Nonempty (TiltedSeedInput q hq u c d m α) := by
  let δ := scaledSeedDelta 60
  have hδ : 0 < δ := by
    unfold δ scaledSeedDelta comparisonSeedDelta
    positivity
  obtain ⟨c,hc,h⟩ := exists_scaled_first_octant_seed 60
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1 : ℝ) < 2)
  let N := max (n+60) 65
  let L₀ := 723*(1+(smallPackingCap : ℝ))*scale N+1
  let L₁ := ((4*seedDeficitCost 60 : ℕ) : ℝ)
  let L := max L₀ L₁
  have hp := scale_pos N
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  refine ⟨c,physicalGapFraction δ,L,hc,physicalGapFraction_pos hδ,hL₀.trans_le (le_max_left _ _),?_⟩
  intro u hReg hLarge
  have hN : N ≤ u := fine_index_of_kappa q hq u N ((le_max_left _ _).trans hLarge)
  have hu : 60+5 ≤ u := (le_max_right _ _).trans hN
  have hn' : n ≤ u-60 := by have := (le_max_left (n+60) 65).trans hN; omega
  have hFine : 1/(2 : ℝ)^(u-60) ≤ δ := by
    have h := (div_lt_iff₀ hδ).mp hn
    have h' : (2 : ℝ)^n ≤ (2 : ℝ)^(u-60) := pow_le_pow_right₀ (by norm_num) hn'
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using h.le.trans (mul_le_mul_of_nonneg_right h' hδ.le)
  obtain ⟨a,m,hα,hα₁,hm,hm₁,hdir,hUnit,hHlo,hHhi,_,hWidth,hAspect,hMean⟩ :=
    h q hq u hu hFine hReg ((le_max_right _ _).trans hLarge)
  have hm0 := hMean 0
  have hz : (0 : Vertex).toPoint = (0,0) := by
    change ((↑(0 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ)) = (0,0)
    simp
  rw [hz] at hm0
  have hAxisUnit : a.1.1^2+(m*a.1.1)^2 = 1 := by rw [← hdir]; exact hUnit
  exact ⟨m,a.1.1,hm,hm₁,hα,hα₁,hAxisUnit,
    tiltedSeedInput_of_first_octant q hq u (by omega) δ c hδ hc a m hdir hUnit hHlo hHhi hWidth hAspect hm0⟩

theorem crossbar_work_window {u R : ℕ} (hu : 15 ≤ u) (hR : 0 < R) :
    lowerUCenter 0 0 (crossbarMesh u) ⊆ square 0 (R*2^u) := by
  intro v hv
  have hh := (mem_latticeBox v _ _ _ _).mp hv
  change 0-90*crossbarMesh u ≤ v.1 ∧ v.1 ≤ 0+90*crossbarMesh u ∧
    0+87*crossbarMesh u ≤ v.2 ∧ v.2 ≤ 0+89*crossbarMesh u at hh
  have hScale : crossbarMesh u*32768 = ((2^u : ℕ) : ℤ) := by
    exact_mod_cast (show (crossbarMesh u : ℝ)*32768 = ((2^u : ℕ) : ℝ) by
      simpa only [scale,Nat.cast_pow,Nat.cast_ofNat] using crossbar_mesh_scale hu)
  have hm : 0 ≤ crossbarMesh u := by unfold crossbarMesh; positivity
  have hr : (2^u : ℕ) ≤ R*2^u := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((2 : ℕ)^u) (show 1 ≤ R by omega)
  have hr' : ((2^u : ℕ) : ℤ) ≤ ((R*2^u : ℕ) : ℤ) := by exact_mod_cast hr
  apply (mem_square _ _ _).mpr
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
  omega

theorem crossbar_template_card_of_contains (m : ℤ) (W : Finset Vertex)
    (hW : lowerUCenter 0 0 m ⊆ W) {mesh ε : ℝ} (hMesh : 0 < mesh) (ω : Config) :
    (crossingStarts (boxCut W axialDirection (crossbarBoxFor m))
      (LeftGate axialDirection (crossbarBoxFor m)) (RightGate axialDirection (crossbarBoxFor m)) ω).card =
      (seedCrossings (lowerUCenter 0 0 m) (0,0) mesh ε
        (lowerUCenterTemplate 0 0 m mesh ε) ω).card := by
  let A := lowerUCenter 0 0 m
  let T := lowerUCenterTemplate 0 0 m 1 0
  have hT : boxTemplate axialDirection (crossbarBoxFor m) = T := by
    unfold T lowerUCenterTemplate axialBoxTemplate axialBoxLimits axialDirection boxTemplate crossbarBoxFor
    dsimp [Direction.step]
    push_cast
    simp
  have hcW : seedCut W (0,0) 1 0 T = A :=
    axialBoxTemplate_cut_of_contains W .east _ _ _ _ (by norm_num) hW
  have hcA : seedCut A (0,0) 1 0 T = A := axialBoxTemplate_cut .east _ _ _ _ (by norm_num)
  rw [projected_crossing_card,hT]
  have he : (seedCrossings W (0,0) 1 0 T ω).card = (seedCrossings A (0,0) 1 0 T ω).card := by
    unfold seedCrossings
    rw [hcW,hcA]
  rw [he]
  exact (lowerUCenterTemplate_card 0 0 m (mesh := 1) (ε := 0) (by norm_num) ω).trans
    (lowerUCenterTemplate_card 0 0 m hMesh ω).symm

theorem crossbar_template_card {u R : ℕ} (hu : 15 ≤ u) (hR : 0 < R)
    {mesh ε : ℝ} (hMesh : 0 < mesh) (ω : Config) :
    (crossingStarts (boxCut (square 0 (R*2^u)) axialDirection (crossbarBox u))
      (LeftGate axialDirection (crossbarBox u)) (RightGate axialDirection (crossbarBox u)) ω).card =
      (seedCrossings (lowerUCenter 0 0 (crossbarMesh u)) (0,0) mesh ε
        (lowerUCenterTemplate 0 0 (crossbarMesh u) mesh ε) ω).card :=
  crossbar_template_card_of_contains _ _ (crossbar_work_window hu hR) hMesh ω

theorem rank_template_card_in_common_window (u R : ℕ) (hR : 0 < R)
    {mesh ε : ℝ} (hMesh : 0 < mesh) (ω : Config) :
    (crossingStarts (boxCut (square 0 (R*2^u)) axialDirection (canonicalRankBox u))
      (LeftGate axialDirection (canonicalRankBox u)) (RightGate axialDirection (canonicalRankBox u)) ω).card =
      (seedCrossings (AxialSeed.rankStripCut u) (0,0) mesh ε (AxialSeed.rankStripTemplate u mesh ε) ω).card := by
  have hW := rank_cut_in_work_window u R hR
  have h := canonicalRankBox_card u ω
  rw [canonicalRankBox_cut_of_subset u _ (fun _ h ↦ h)] at h
  rw [canonicalRankBox_cut_of_subset u _ hW]
  exact h.trans (AxialSeed.rankStripTemplate_card u hMesh ω).symm

/-- Both exact downstream template means, with no initial-seed or
geometric-parameter premise left. The thresholds absorb bounded means. -/
theorem exists_exact_common_axial_template_means (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ out threshold : ℝ, 0 < out ∧ 0 < threshold ∧
      ∀ (u : ℕ) (mesh ε : ℝ), 0 < mesh → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        (out*κ q hq u ≤ ∫ ω, ((seedCrossings (lowerUCenter 0 0 (crossbarMesh u)) (0,0) mesh ε
          (lowerUCenterTemplate 0 0 (crossbarMesh u) mesh ε) ω).card : ℝ) ∂iidLaw q hq) ∧
        (out*κ q hq u ≤ ∫ ω, ((seedCrossings (AxialSeed.rankStripCut u) (0,0) mesh ε
          (AxialSeed.rankStripTemplate u mesh ε) ω).card : ℝ) ∂iidLaw q hq) := by
  obtain ⟨c,d,L,hc,hd,hL,hSeed⟩ := exists_checked_tilted_seed_input q hq
  obtain ⟨out,K,R,ho,hK,hR,hMeans⟩ := exists_common_axial_destination_supply q hq c d hc hd
  let L' := 723*(1+(smallPackingCap : ℝ))*scale 15+1
  let threshold := max L (max K L')
  refine ⟨out,threshold,ho,hL.trans_le (le_max_left _ _),?_⟩
  intro u mesh ε hMesh hReg hLarge
  have hu := fine_index_of_kappa q hq u 15
    ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
  obtain ⟨m,α,hm,hm₁,hα,hα₁,hUnit,⟨S⟩⟩ := hSeed u hReg ((le_max_left _ _).trans hLarge)
  obtain ⟨hC,hRank⟩ := hMeans u m α hm hm₁ hα hα₁ hUnit hReg
    ((le_max_left _ _).trans ((le_max_right _ _).trans hLarge)) S
  exact ⟨hC.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (fun n : ℕ ↦ (n : ℝ)) (crossbar_template_card hu hR hMesh ω))),
    hRank.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (fun n : ℕ ↦ (n : ℝ)) (rank_template_card_in_common_window u R hR hMesh ω)))⟩


/-- The same checked initial supply gives the translated horizontal and
vertical rectangle means, above a uniform packing threshold. -/
theorem exists_translated_axial_box_means (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ (out threshold : ℝ) (R : ℕ), 0 < out ∧ 0 < threshold ∧ 0 < R ∧
      ∀ u : ℕ, RegularOne (κ q hq) u → threshold ≤ κ q hq u →
        ∀ (T : ProjectedBox), BoxBounds T (100*scale u) →
          scale u/100000000 ≤ boxWidth T → boxWidth T ≤ 100*scale u →
          scale u/32768 ≤ boxHeight T →
          ∀ (axis : SeedData), axis = axialDirection ∨ axis = rotateSeed axialDirection →
          ∀ center : Vertex, out*κ q hq u ≤
            boxMean q hq (square center (R*2^u)) axis (shiftedBox axis center T) := by
  obtain ⟨c,d,L,hc,hd,hL,hSeed⟩ := exists_checked_tilted_seed_input q hq
  obtain ⟨out,K,R,ho,hK,hR,hA⟩ := exists_axial_destination_mean q hq c d hc hd
  let fine := 723*(1+(smallPackingCap : ℝ))*scale 27+1
  let threshold := max L (max K fine)
  refine ⟨out,threshold,R,ho,hL.trans_le (le_max_left _ _),hR,?_⟩
  intro u hReg hLarge
  have hu := fine_index_of_kappa q hq u 27
    ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
  obtain ⟨m,α,hm,hm₁,hα,hα₁,hUnit,⟨S⟩⟩ := hSeed u hReg ((le_max_left _ _).trans hLarge)
  exact hA u m α hu hm hm₁ hα hα₁ hUnit hReg
    ((le_max_left _ _).trans ((le_max_right _ _).trans hLarge)) S

end Lorentz.ExactTubeParameters
