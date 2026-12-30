module

public import Lorentz.NominatedCollisionEstimate
public import Lorentz.NominatedFirstLossEstimate

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure MeasureTheory
open scoped Classical ENNReal

/-- Crossbar input at any nominated mesh. Larger packing means need
the actual lower mean. Smaller values are absorbed into the resulting
probability constant without a geometric estimate. -/
def NominatedCrossbarInput (q : ℝ) (hq : 0 < q ∧ q < 1) (η K₀ : ℝ)
    (k w : ℕ) : Prop :=
  K₀ ≤ κ q hq k →
    let m : ℕ := 4 * 2 ^ w
    η * κ q hq k ≤ ∫ ω, (LocalCounts.orientedWindowCount (lowerUCenter 0 0 m)
      (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq

/-- Feed the exact collision slice bounds into the previously checked
dyadic sum and independent thinning, with one uniform coefficient
depending only on the quantitative crossbar inputs. -/
theorem nominated_terminalMoment_le_of_crossbar_input {tiles sites : Finset Vertex}
    (exterior : Config) (inside core : Finset Vertex) (hcore : core ⊆ inside)
    (anchor centre : Vertex) (Q : tiles → NominationSquare) (cap : tiles → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
        ((Q i).nominationTile (cap i)).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (p : Set.Icc (0 : ℝ) 1) {b a : ℕ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hgrid : tiles ⊆ square 0 (2 ^ (a - b))) (hcut : inside ⊆ square centre (8 * 2 ^ a))
    (hTile : ∀ i, (Q i).rectangle.vertices ⊆ square (tileCenter anchor b i) (2 ^ b))
    (hWidth : ∀ i, 4 ≤ (Q i).size)
    (hSites : ∀ i : tiles, square (tileCenter anchor b i) (2 ^ (a + 8)) ⊆ sites)
    (U B η K₀ : ℝ) (hU : 0 ≤ U) (hB : 0 ≤ B) (hBack : BackwardPackingBound q hq B)
    (hη : 0 < η)
    (hMean : ∀ k ∈ Finset.Icc (b + 29) (a + 5), ∀ t : Fin 3,
      NominatedCrossbarInput q hq η K₀ k (nominatedCollisionMeshIndex k t))
    (hthin : (p : ℝ) * ((2 : ℝ) ^ a / 2 ^ b)^2 ≤ U * κ q hq a) :
    let ζ := meshReturnFraction q η B 30
    let cap' : ℝ := nominatedCollisionCatalogCap
    let L := max (max K₀ (max 3072 (max (65536 / η) (4 / ζ))))
      (768 * (finiteEnergy q).toReal * (8 * cap') / (ζ / 4) + 4 * cap' / (ζ / 1536))
    let tile (i : tiles) := (Q i).nominationTile (cap i)
    (∫ z, terminalMoment exterior inside core z
      ∂((finiteExposureLaw sites exterior tile q hq mass hcap).prod (thinningLaw tiles p))) ≤
      18 * (25 * (2 : ℝ)^58 * U + 1600 * (L * (2892 + 5120 * B)) * U^2) *
        κ q hq a := by
  intro ζ C L tile
  let T := max K₀ (max (3072 : ℝ) (max (65536 / η) (4 / ζ)))
  have hζ : 0 < ζ := meshReturnFraction_pos q η B hq hη hB _
  have hL : 0 ≤ L := by
    have h : (3072 : ℝ) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    exact (by norm_num : (0 : ℝ) ≤ 3072).trans (h.trans (le_max_left _ _))
  refine finiteExposure_terminalMoment_integral_le_of_nominatedSlices exterior inside core hcore
    anchor centre tile q hq mass hcap p hba hgrid hcut hTile hU hB hL hBack hthin ?_
  intro i j ell hEll _ _ _ k hk
  have hk₁ := (Finset.mem_Icc.mp hk).1
  have hk₂ := (Finset.mem_Icc.mp hk).2
  have hpκ : 0 < κ q hq k := zero_lt_one.trans_le (one_le_κ q hq k)
  by_cases hLarge : T ≤ κ q hq k
  · have h₁ : K₀ ≤ κ q hq k := (le_max_left _ _).trans hLarge
    have h₂ : (3072 : ℝ) ≤ κ q hq k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
    have h₃ : 65536 / η ≤ κ q hq k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    have h₄ : 4 / ζ ≤ κ q hq k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    have h := nominated_collision_slice_probability_le_of_crossbars exterior Q cap q hq mass hcap
      i j (tileCenter anchor b i) (tileCenter anchor b j) inside core b k
      (by omega) (by omega) (hWidth i) (hWidth j) (hTile i) (hTile j)
      ((square_mono _ (Nat.pow_le_pow_right (by decide) (by omega))).trans (hSites i))
      B η hB hBack hη h₂ (by rw [mul_comm]; exact (div_le_iff₀ hη).mp h₃)
      (by rw [mul_comm]; exact (div_le_iff₀ hζ).mp h₄)
      (fun t ↦ hMean k (Finset.mem_Icc.mpr ⟨by omega,hk₂⟩) t h₁)
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hpκ.le)
  · have hTriv : 1 ≤ L / κ q hq k := by
      apply (le_div_iff₀ hpκ).mpr
      simpa only [one_mul] using (lt_of_not_ge hLarge).le.trans (le_max_left T _)
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans (by simpa using hTriv)

/-- The four-arm probability survives to the final radius when the
actual initial seed mass pays for the dyadic first-loss budget. The
fixed small-mean threshold is absorbed uniformly at all scales. -/
theorem nominated_armEvent_ge_half_of_catalog_and_seed {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (a : Vertex) (b t : ℕ) (hb : 7 ≤ b) (ht : b + 10 ≤ t)
    (hTile : (tile i).sites ⊆ square a (2 ^ b)) (hSites : square a (2 ^ (t + 3)) ⊆ sites)
    (B η K₀ seedMass : ℝ) (hB : 0 ≤ B) (hBack : BackwardPackingBound q hq B) (hη : 0 < η)
    (hMean : ∀ v ∈ Finset.Ico (b + 10) t, NominatedCrossbarInput q hq η K₀ v (v - 17))
    (hSeed : seedMass ≤ (finiteExposureLaw sites exterior tile q hq mass hcap).real
      (armEvent exterior i (b + 10)))
    (hBudget : let ζ := meshReturnFraction q η B 17
      let C : ℝ := 4 * nominatedArmCatalogCap
      let L := max (max K₀ (max 3072 (max (65536 / η) (4 / ζ))))
        (768 * (finiteEnergy q).toReal * C / (ζ / 4) + C * (1536 / ζ))
      L * (∑ v ∈ Finset.Ico (b + 10) t, (κ q hq v)⁻¹) ≤ seedMass / 2) :
    seedMass / 2 ≤ (finiteExposureLaw sites exterior tile q hq mass hcap).real
      (armEvent exterior i t) := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let ζ := meshReturnFraction q η B 17
  let C : ℝ := 4 * nominatedArmCatalogCap
  let T := max K₀ (max (3072 : ℝ) (max (65536 / η) (4 / ζ)))
  let L := max T (768 * (finiteEnergy q).toReal * C / (ζ / 4) + C * (1536 / ζ))
  have hζ : 0 < ζ := meshReturnFraction_pos q η B hq hη hB _
  refine armEvent_probability_ge_half μ exterior i q hq ht hSeed ?_ hBudget
  intro v hv
  have hv₁ := (Finset.mem_Ico.mp hv).1
  have hv₂ := (Finset.mem_Ico.mp hv).2
  have hpκ : 0 < κ q hq v := zero_lt_one.trans_le (one_le_κ q hq v)
  by_cases hLarge : T ≤ κ q hq v
  · have h₁ : K₀ ≤ κ q hq v := (le_max_left _ _).trans hLarge
    have h₂ : (3072 : ℝ) ≤ κ q hq v :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
    have h₃ : 65536 / η ≤ κ q hq v :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    have h₄ : 4 / ζ ≤ κ q hq v :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
    have h := nominated_firstLoss_probability_le_of_crossbar exterior tile q hq mass hcap
      i a b v (by omega) hv₁ hTile
      ((square_mono _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hSites)
      B η hB hBack hη h₂ (by rw [mul_comm]; exact (div_le_iff₀ hη).mp h₃)
      (by rw [mul_comm]; exact (div_le_iff₀ hζ).mp h₄) (hMean v hv h₁)
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hpκ.le)
  · have hTriv : 1 ≤ L / κ q hq v := by
      apply (le_div_iff₀ hpκ).mpr
      simpa only [one_mul] using (lt_of_not_ge hLarge).le.trans (le_max_left T _)
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans (by simpa using hTriv)

end Lorentz.ArmCollisionSums
