module

public import Lorentz.AllScaleAxialSupply.Means
public import Lorentz.NominatedSeedBoxMeans

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry LocalCounts RectangleElongation ExactTubeParameters AllScaleAxialSupply MeasureTheory
open scoped ENNReal

private theorem exists_positive_backwardPackingBound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ B, 0 < B ∧ BackwardPackingBound q hq B := by
  obtain ⟨B,hBack,_⟩ := backwardPackingBound_and_regularAt q hq
  refine ⟨B,?_,hBack⟩
  have h := hBack 0 0 le_rfl
  have hp := zero_lt_one.trans_le (one_le_κ q hq 0)
  norm_num at h
  by_contra! hB
  exact (not_le_of_gt hp) (h.trans (mul_nonpos_of_nonpos_of_nonneg hB hp.le))

/-- One set of axial constants works for the actual crossbar at every
first-loss and collision scale. The finite number of steps from the
source to the target is charged by forward packing. -/
theorem exists_nominated_crossbar_input_all_scales (q : ℝ) (hq : 0 < q ∧ q < 1)
    (gap : ℕ) :
    ∃ η K₀ : ℝ, 0 < η ∧ 0 < K₀ ∧
      ∀ k w, w + 17 ≤ k → k - (w + 17) ≤ gap →
        NominatedCrossbarInput q hq η K₀ k w := by
  obtain ⟨out,K,R,ho,hK,hR,h⟩ := exists_all_index_axial_means q hq
    (1/100000000) 100 (by norm_num) (by norm_num)
  let D : ℝ := 723 * 2 ^ gap
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨out / D,D * K,div_pos ho hD,mul_pos hD hK,?_⟩
  intro k w huk hGap hlarge
  let u := w + 17
  have hu : 15 ≤ u := by dsimp [u]; omega
  have hF : κ q hq k ≤ D * κ q hq u := by
    refine (ForwardPacking.kappa_le_forward q hq huk).trans ?_
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_κ q hq u))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hGap) (by norm_num)
  have hTh : K ≤ κ q hq u := le_of_mul_le_mul_left (hlarge.trans hF) hD
  obtain ⟨hBounds,hWidth,_,hHeight⟩ := crossbar_box_size hu
  have hHeight' : (1/100000000 : ℝ)*ExactTubeParameters.scale u ≤ boxHeight (crossbarBox u) := by
    linarith only [hHeight,scale_pos u]
  have hBox := h u (crossbarBox u) hTh hBounds hWidth hHeight' axialDirection (Or.inl rfl) 0
  rw [shiftedBox_zero] at hBox
  have hMean : out * κ q hq u ≤ ∫ ω,
      (orientedWindowCount (lowerUCenter 0 0 (crossbarMesh u))
        (lowerUCenterTest 0 0 (crossbarMesh u)) ω : ℝ) ∂iidLaw q hq := by
    refine hBox.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    exact congrArg (fun n : ℕ ↦ (n : ℝ))
      ((crossbar_template_card hu hR (mesh := 1) (ε := 0) (by norm_num) ω).trans
        (lowerUCenterTemplate_card 0 0 (crossbarMesh u) (mesh := 1) (ε := 0) (by norm_num) ω))
  have he : crossbarMesh u = ((4 * 2 ^ w : ℕ) : ℤ) := by
    unfold u crossbarMesh
    rw [show w + 17 - 15 = w + 2 by omega, pow_add]
    push_cast
    ring
  rw [he] at hMean
  have hRate : out / D * κ q hq k ≤ out * κ q hq u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    rw [mul_assoc, mul_comm (κ q hq u) D]
    exact mul_le_mul_of_nonneg_left hF ho.le
  exact hRate.trans hMean

/-- The same uniform axial theorem applies to both initial seed strips.
The backward packing comparison pays the fixed shift by seven steps. -/
theorem exists_nominated_seedStrip_means_all_scales (q : ℝ) (hq : 0 < q ∧ q < 1)
    (B : ℝ) (hB : 0 < B) (hBack : BackwardPackingBound q hq B) :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧ ∀ b, 8 ≤ b → K ≤ κ q hq b →
      ∀ (a : Vertex) (axis : Axis),
        γ * κ q hq b ≤ ∫ ω, ((nominatedSeedCrossings axis a b ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨out,L,R,ho,hL,_,hMean⟩ := exists_all_index_axial_means q hq
    (1/100000000) 100 (by norm_num) (by norm_num)
  let D := B * 128
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨out / D,L * D,div_pos ho hD,mul_pos hL hD,?_⟩
  intro b hb hLarge a axis
  obtain ⟨hBounds,hWidth,_,hHeight⟩ := nominatedSeedProjectedBox_dimensions b hb
  have hHeight' : (1/100000000 : ℝ)*ExactTubeParameters.scale (b+7) ≤ boxHeight (nominatedSeedProjectedBox b) := by
    linarith only [hHeight,scale_pos (b+7)]
  have hDir : nominatedSeedAxis axis = axialDirection ∨ nominatedSeedAxis axis = rotateSeed axialDirection := by
    cases axis <;> simp [nominatedSeedAxis]
  have hCompare : κ q hq b ≤ D * κ q hq (b + 7) := by
    simpa [D, show b+7-b = 7 by omega, show (2 : ℝ)^7 = 128 by norm_num] using
      hBack b (b+7) (by omega)
  have hSource : L ≤ κ q hq (b+7) := le_of_mul_le_mul_right
    (hLarge.trans (hCompare.trans_eq (mul_comm _ _))) hD
  have hRate : out / D * κ q hq b ≤ out * κ q hq (b + 7) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    have h := mul_le_mul_of_nonneg_left hCompare ho.le
    linarith only [h]
  exact hRate.trans ((hMean (b+7) _ hSource hBounds (by linarith only [hWidth]) hHeight' _ hDir a).trans
    (nominatedSeedProjectedBox_mean_le_strip axis a b _ q hq))

/-- The exact sources required by the arm telescope and all three
collision meshes have a single coefficient and packing threshold. -/
theorem exists_nominated_arm_and_collision_crossbars (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ η K₀ : ℝ, 0 < η ∧ 0 < K₀ ∧
      (∀ v, 17 ≤ v → NominatedCrossbarInput q hq η K₀ v (v-17)) ∧
      (∀ k, 30 ≤ k → ∀ t : Fin 3,
        NominatedCrossbarInput q hq η K₀ k (nominatedCollisionMeshIndex k t)) := by
  obtain ⟨η,K₀,hη,hK₀,h⟩ := exists_nominated_crossbar_input_all_scales q hq 13
  refine ⟨η,K₀,hη,hK₀,fun v hv ↦ h v (v-17) (by omega) (by omega),?_⟩
  intro k hk t
  unfold nominatedCollisionMeshIndex
  have ht := t.isLt
  exact h _ _ (by omega) (by omega)

/-- The original nomination law has a uniformly positive four-arm mass
at the seed radius, above a fixed packing-mean threshold. Both strip
means and the cap bound are discharged. -/
theorem exists_nominated_initial_arm_probability (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ (cap : ℕ → ℕ) (C η K ρ : ℝ) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 < K ∧ 0 < ρ ∧
      ∀ b, 10 ≤ b → K ≤ κ q hq b →
        ∃ hcap : (cap b : ℝ) ≤ C * κ q hq b,
          ∀ {ι : Type} [Fintype ι] {sites : Finset Vertex} (exterior : Config)
            (centres : ι → Vertex) (i : ι), square (centres i) (2 ^ (b+12)) ⊆ sites →
          let tile (j : ι) := centredNominationSquare (centres j) (2 ^ (b-1)) (by positivity)
          ρ ≤ (Exposure.squareExposureLaw sites exterior tile (fun _ ↦ cap b) q hq b η C hη
            (fun _ ↦ hcap) hsmall).real (armEvent exterior i (b+10)) := by
  obtain ⟨B,hB,hBack⟩ := exists_positive_backwardPackingBound q hq
  obtain ⟨cap,C,η,hC,hη,hsmall,hCap⟩ := exists_centred_nomination_seed_cap q hq B hB
  obtain ⟨γ,L,hγ,hL,hMean⟩ := exists_nominated_seedStrip_means_all_scales q hq B hB hBack
  let K := max L (12288/γ)
  let ρ := γ^2/32*(η*min (1-q) (q/2))
  have hρ : 0 < ρ := by
    have hm : 0 < min (1-q) (q/2) := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    dsimp [ρ]
    positivity
  refine ⟨cap,C,η,K,ρ,hη.le,hsmall,hC,hL.trans_le (le_max_left _ _),hρ,?_⟩
  intro b hb hLarge
  obtain ⟨hCapPos,hCapLe,hCapMean⟩ := hCap b (by omega)
  refine ⟨hCapLe,?_⟩
  intro ι _ sites exterior centres i hSites tile
  have hγLarge : 12288 ≤ γ * κ q hq b := by
    rw [mul_comm]
    exact (div_le_iff₀ hγ).mp ((le_max_right L _).trans hLarge)
  exact squareExposure_initial_arm_probability_of_strip_means exterior tile (fun _ ↦ cap b)
    q hq b hb η C hη.le (fun _ ↦ hCapLe) hsmall i (centres i) rfl hSites B γ hBack hCapPos hγ
    hγLarge (hMean b (by omega) ((le_max_left _ _).trans hLarge) (centres i)) hCapMean

/-- The actual collision bound, summed over scale bins and integrated
against independent thinning. Its coefficient depends only on the iid
parameter. The physical grid and thinning intensity stay explicit. -/
theorem exists_nominated_thinned_terminalMoment_bound (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {tiles sites : Finset Vertex} (exterior : Config) (inside core : Finset Vertex),
        core ⊆ inside →
      ∀ (anchor centre : Vertex) (Q : tiles → Exposure.NominationSquare) (cap : tiles → ℕ)
        (mass : ℝ≥0∞)
        (hcap : ∀ (f : sites → Pairing) i,
          (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
            ((Q i).nominationTile (cap i)).siteMass q mass (Exposure.fill sites exterior f) y) ≤ 1)
        (p : Set.Icc (0 : ℝ) 1) {b a : ℕ}, 1 ≤ b → b ≤ a →
        tiles ⊆ square 0 (2 ^ (a - b)) → inside ⊆ square centre (8 * 2 ^ a) →
        (∀ i, (Q i).rectangle.vertices ⊆ square (tileCenter anchor b i) (2 ^ b)) →
        (∀ i, 4 ≤ (Q i).size) →
        (∀ i : tiles, square (tileCenter anchor b i) (2 ^ (a + 8)) ⊆ sites) →
        ∀ U : ℝ, 0 ≤ U →
        (p : ℝ) * ((2 : ℝ) ^ a / 2 ^ b)^2 ≤ U * κ q hq a →
        let tile (i : tiles) := (Q i).nominationTile (cap i)
        (∫ z, terminalMoment exterior inside core z
          ∂((Exposure.finiteExposureLaw sites exterior tile q hq mass hcap).prod
            (thinningLaw tiles p))) ≤ M * (U+U^2) * κ q hq a := by
  obtain ⟨B,hB,hBack⟩ := exists_positive_backwardPackingBound q hq
  obtain ⟨η,K₀,hη,_,_,hCross⟩ := exists_nominated_arm_and_collision_crossbars q hq
  let ζ := meshReturnFraction q η B 30
  let cap' : ℝ := nominatedCollisionCatalogCap
  let L := max (max K₀ (max 3072 (max (65536 / η) (4 / ζ))))
    (768 * (finiteEnergy q).toReal * (8 * cap') / (ζ / 4) + 4 * cap' / (ζ / 1536))
  let P : ℝ := 25 * (2 : ℝ)^58
  let D : ℝ := 1600 * (L * (2892 + 5120 * B))
  have hP : 0 < P := by dsimp [P]; positivity
  have hL : 0 ≤ L :=
    (by norm_num : (0 : ℝ) ≤ 3072).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨18*(P+D),by positivity,?_⟩
  intro tiles sites exterior inside core hcore anchor centre Q cap mass hcap p b a hb hba hgrid
    hcut hTile hWidth hSites U hU hthin tile
  have h := nominated_terminalMoment_le_of_crossbar_input exterior inside core hcore
    anchor centre Q cap q hq mass hcap p hb hba hgrid hcut hTile hWidth hSites U B η K₀
    hU hB.le hBack hη (fun k hk t ↦ hCross k (by have := (Finset.mem_Icc.mp hk).1; omega) t) hthin
  refine h.trans ?_
  change 18*(P*U+D*U^2)*κ q hq a ≤ _
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_κ q hq a))
  nlinarith only [mul_nonneg hD hU, mul_nonneg hP.le (sq_nonneg U)]

/-- The seed and the exact first-loss telescope give uniform positive
four-arm mass in the original nomination law whenever the reciprocal
packing budget between the seed and observation radii is small. -/
theorem exists_nominated_arm_survival (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ (cap : ℕ → ℕ) (C η K ρ δ : ℝ) (hη : 0 ≤ η) (hsmall : (4*C^2)*η ≤ 1/2),
      0 < C ∧ 0 < K ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ b, 10 ≤ b → K ≤ κ q hq b →
        ∃ hcap : (cap b : ℝ) ≤ C * κ q hq b,
          ∀ {ι : Type} [Fintype ι] {sites : Finset Vertex} (exterior : Config)
            (centres : ι → Vertex) (i : ι) (t : ℕ), b+10 ≤ t →
            square (centres i) (2 ^ (t+3)) ⊆ sites →
            (∑ v ∈ Finset.Ico (b+10) t, (κ q hq v)⁻¹) ≤ δ →
          let tile (j : ι) := centredNominationSquare (centres j) (2 ^ (b-1)) (by positivity)
          ρ ≤ (Exposure.squareExposureLaw sites exterior tile (fun _ ↦ cap b) q hq b η C hη
            (fun _ ↦ hcap) hsmall).real (armEvent exterior i t) := by
  obtain ⟨cap,C,η,K,seed,hη,hsmall,hC,hK,hSeedPos,hSeed⟩ :=
    exists_nominated_initial_arm_probability q hq
  obtain ⟨B,hB,hBack⟩ := exists_positive_backwardPackingBound q hq
  obtain ⟨rate,K₀,hRate,_,hCross,_⟩ := exists_nominated_arm_and_collision_crossbars q hq
  let ζ := meshReturnFraction q rate B 17
  let A : ℝ := 4 * nominatedArmCatalogCap
  let L := max (max K₀ (max 3072 (max (65536 / rate) (4 / ζ))))
    (768 * (finiteEnergy q).toReal * A / (ζ / 4) + A * (1536 / ζ))
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 3072).trans_le
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨cap,C,η,K,seed/2,seed/(2*L),hη,hsmall,hC,hK,by positivity,by positivity,?_⟩
  intro b hb hLarge
  obtain ⟨hcap,hAtSeed⟩ := hSeed b hb hLarge
  refine ⟨hcap,?_⟩
  intro ι _ sites exterior centres i t ht hSites hBudget Q
  let tile (j : ι) := (Q j).nominationTile (cap b)
  have hTiles : (tile i).sites ⊆ square (centres i) (2 ^ b) :=
    (centredNominationSquare_vertices_subset (centres i) _ _).trans
    (square_mono _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hSeedSites : square (centres i) (2^(b+12)) ⊆ sites :=
    (square_mono _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hSites
  have hCap (f : sites → Pairing) (j : ι) :
      (∑ y ∈ (tile j).sites, (tile j).siteMass q (Exposure.nominationConstant q hq b η)
        (Exposure.fill sites exterior f) y) ≤ 1 :=
    ((Q j).nomination_mass_cap (cap b) q hq b η C (Exposure.fill sites exterior f)
      hη hcap hsmall).trans ENNReal.half_le_self
  refine nominated_armEvent_ge_half_of_catalog_and_seed exterior tile q hq _ hCap i
    (centres i) b t (by omega) ht hTiles hSites B rate K₀ seed hB.le hBack hRate
    (fun v hv ↦ hCross v (by have := (Finset.mem_Ico.mp hv).1; omega))
    (hAtSeed exterior centres i hSeedSites) ?_
  change L * _ ≤ seed/2
  have hBudget' := (le_div_iff₀ (by positivity : 0 < 2*L)).mp hBudget
  linarith only [hBudget']

end Lorentz.ArmCollisionSums
