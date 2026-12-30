module

public import Lorentz.NetworkEnergyStart
public import Lorentz.ExposurePotentialCount

@[expose] public section

namespace Lorentz.Network.PhysicalEnergy

open Lorentz.Exposure MeasureTheory
open scoped ENNReal

/-- The part of a physical exposure record read by the energy. The
pairings of the inactive vertices and the active mask suffice to build
all ordinary wires, terminals, and connections. -/
structure SquareSample (inside : Finset Vertex) where
  filling : inside → Pairing
  mask : Finset inside

noncomputable instance (inside : Finset Vertex) : Fintype (SquareSample inside) :=
  Fintype.ofEquiv ((inside → Pairing) × Finset inside)
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.filling, s.mask), fun _ => rfl, fun _ => rfl⟩

instance (inside : Finset Vertex) : MeasurableSpace (SquareSample inside) := ⊤
instance (inside : Finset Vertex) : MeasurableSingletonClass (SquareSample inside) :=
  ⟨fun _ => trivial⟩

namespace SquareSample

variable {inside : Finset Vertex}

noncomputable def field (exterior : Config) (s : SquareSample inside) : Config :=
  Lorentz.Exposure.fill inside exterior s.filling

def active (s : SquareSample inside) : Finset Vertex := s.mask.image Subtype.val

theorem active_subset (s : SquareSample inside) : s.active ⊆ inside := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact y.property

noncomputable def fullEnergy (geo : Geometry) (exterior : Config) (s : SquareSample inside) : ℝ :=
  F (inside := inside) (active := s.active) geo (s.field exterior)

noncomputable def oppositeCount (exterior : Config) (s : SquareSample inside) : ℝ :=
  (oppositeStarts inside (s.field exterior)).card

noncomputable def longCount (exterior : Config) (t : ℝ) (s : SquareSample inside) : ℝ :=
  longWireCount inside s.active (s.field exterior) t

noncomputable def occupancy (s : SquareSample inside) : ℝ := (inside ∩ s.active).card

theorem integrable {μ : Measure (SquareSample inside)} [IsFiniteMeasure μ] (f : SquareSample inside → ℝ) : Integrable f μ := by
  classical
  have hm : Measurable f := measurable_from_top
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ s, ‖f s‖)
  exact ae_of_all μ fun s => Finset.single_le_sum (fun t _ => norm_nonneg _) (Finset.mem_univ s)

end SquareSample

/-- At the final time, the actual energy retains half a unit per
surviving opposite wire. The opposite-start moment is oriented, and
each active center can interrupt at most two unoriented paths. -/
theorem energy_end_mean (c : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (exterior : Config)
    (μ : Measure (SquareSample (square c r))) [IsProbabilityMeasure μ]
    {crossings occupied : ℝ}
    (hcross : crossings ≤ ∫ s, s.oppositeCount exterior ∂μ)
    (hocc : (∫ s, s.occupancy ∂μ) ≤ occupied) :
    1 + crossings / 4 - occupied ≤ ∫ s, s.fullEnergy geo exterior ∂μ := by
  have h := integral_mono (SquareSample.integrable (μ := μ) (fun s =>
      1 + s.oppositeCount exterior / 4 - s.occupancy))
    (SquareSample.integrable (μ := μ) (SquareSample.fullEnergy geo exterior))
    (fun s => by
      have hb := energy_end_pointwise (c := c) s.active (s.field exterior) geo hside
      unfold SquareSample.fullEnergy SquareSample.occupancy SquareSample.oppositeCount F
      linarith only [hb])
  rw [integral_sub (SquareSample.integrable _) (SquareSample.integrable _),
    integral_add (integrable_const _) (SquareSample.integrable _), integral_const,
    integral_div] at h
  simp only [probReal_univ, one_smul] at h
  linarith only [h, hcross, hocc]

/-- The mesh-normalized cost cancels the square-cover multiplicity
in the long-wire count. -/
theorem dyadic_cover_cost_le (geo : Geometry) {short : ℝ} (hs : 0 < short) (j : ℕ) :
    dyadicCost geo short j *
      (1 + geo.side / diameterScale short j) ^ 2 ≤ 36 := by
  let t := diameterScale short j
  have ht : 0 < t := by unfold t diameterScale; positivity
  let x := t / geo.side
  have hx : 0 < x := div_pos ht geo.side_pos
  have hinv : geo.side / t = x⁻¹ := by simp [x, inv_div]
  have hnext : diameterScale short (j + 1) / geo.side = 2 * x := by
    change short * (2 : ℝ)^(j + 1) / geo.side = 2 * (short * (2 : ℝ)^j / geo.side)
    rw [pow_succ]
    ring
  unfold dyadicCost
  change min 9 ((diameterScale short (j + 1) / geo.side) ^ 2) * (1 + geo.side / t) ^ 2 ≤ 36
  rw [hnext, hinv]
  by_cases h : x ≤ 1
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    have he : (2 * x) ^ 2 * (1 + x⁻¹) ^ 2 = 4 * (x + 1) ^ 2 := by
      field_simp [hx.ne']
      ring
    rw [he]
    have hsq := pow_le_pow_left₀ (show 0 ≤ x + 1 by positivity)
      (show x + 1 ≤ 2 by linarith) 2
    linarith only [hsq]
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
    have hi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge h)
    have hsq := pow_le_pow_left₀ (show 0 ≤ 1 + x⁻¹ by positivity)
      (show 1 + x⁻¹ ≤ 2 by linarith) 2
    linarith only [hsq]

/-- The remaining long-wire input is the mean count for actual named
wires in each dyadic tail. The output is the manuscript's summable
bound after charging wire energy and cancelling cover multiplicity. -/
theorem energy_start_mean (c : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (exterior : Config)
    (μ : Measure (SquareSample (square c r))) [IsProbabilityMeasure μ]
    {short occupied multiplier exponent decay : ℝ} (hshort : 0 < short)
    (hsmall : short ≤ geo.side / 2) (hmul : 0 ≤ multiplier) (hdecay : 0 < decay)
    (N : ℕ) (hcap : 3 * geo.side ≤ diameterScale short N)
    (hocc : (∫ s, s.occupancy ∂μ) ≤ occupied)
    (hwire : ∀ j ∈ Finset.range N, (∫ s, s.longCount exterior (diameterScale short j) ∂μ) ≤
      multiplier * (1 + geo.side / diameterScale short j) ^ 2 *
        (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))) :
    (∫ s, s.fullEnergy geo exterior ∂μ) ≤
      1 + 2 * ((keys geo (square c r)).card * spacing geo ^ 2 +
        occupied * (geo.weak * (spacing geo / 2) ^ 2 + 4 * (short / geo.side) ^ 2) +
        36 * multiplier *
          ∑' j : ℕ, (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))) := by
  let G : ℝ := (keys geo (square c r)).card * spacing geo ^ 2
  let A : ℝ := geo.weak * (spacing geo / 2) ^ 2 + 4 * (short / geo.side) ^ 2
  let tail := fun j : ℕ => (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))
  let term (j : ℕ) (s : SquareSample (square c r)) :=
    s.longCount exterior (diameterScale short j) * dyadicCost geo short j
  let B (s : SquareSample (square c r)) := 1 + 2 * (G + s.occupancy * A + ∑ j ∈ Finset.range N, term j s)
  have h := integral_mono (SquareSample.integrable (μ := μ) (SquareSample.fullEnergy geo exterior))
    (SquareSample.integrable B) (fun s => by
      have hb := energy_start_pointwise (c := c) s.active (s.field exterior) geo hside short hshort hsmall N hcap
      unfold SquareSample.fullEnergy F B G A term SquareSample.occupancy SquareSample.longCount
      linarith only [hb])
  have hfold : (∫ s, B s ∂μ) =
      1 + 2 * (G + (∫ s, s.occupancy ∂μ) * A + ∑ j ∈ Finset.range N, ∫ s, term j s ∂μ) := by
    unfold B
    rw [integral_add (integrable_const _) (SquareSample.integrable _), integral_const, integral_const_mul,
      integral_add (SquareSample.integrable _) (SquareSample.integrable _),
      integral_add (integrable_const _) (SquareSample.integrable _), integral_const, integral_mul_const,
      integral_finsetSum _ (fun _ _ => SquareSample.integrable _)]
    simp only [probReal_univ, one_smul]
  rw [hfold] at h
  have hterms (j : ℕ) (hj : j ∈ Finset.range N) : (∫ s, term j s ∂μ) ≤ 36 * multiplier * tail j := by
    unfold term
    rw [integral_mul_const]
    have he := mul_le_mul_of_nonneg_right (hwire j hj) (dyadicCost_nonneg geo short j)
    have ht : 0 ≤ tail j := by unfold tail; positivity
    have hc := mul_le_mul_of_nonneg_left (dyadic_cover_cost_le geo hshort j) (mul_nonneg hmul ht)
    dsimp only [tail] at hc ⊢
    nlinarith only [he, hc]
  have ht0 (j : ℕ) : 0 ≤ tail j := by unfold tail; positivity
  have hts : Summable tail := Lorentz.Transport.summable_dyadicWireCost exponent hdecay
  have hsum : (∑ j ∈ Finset.range N, ∫ s, term j s ∂μ) ≤ 36 * multiplier * ∑' j, tail j := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, 36 * multiplier * tail j := Finset.sum_le_sum fun j hj => hterms j hj
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hts.sum_le_tsum _ (fun j _ => ht0 j)) (by positivity)
  have hA : 0 ≤ A := add_nonneg (mul_nonneg geo.weak_nonneg (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have ha := mul_le_mul_of_nonneg_right hocc hA
  change _ ≤ 1 + 2 * (G + occupied * A + 36 * multiplier * ∑' j, tail j)
  exact h.trans (by linarith only [ha, hsum])

/-- Quantitative form of the moderate-time upper endpoint. The
occupancy moment and the long-wire prefactor are the two probabilistic
inputs. The mesh term is bounded uniformly by the physical square. -/
theorem energy_start_orderM (c : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (exterior : Config)
    (μ : Measure (SquareSample (square c r))) [IsProbabilityMeasure μ]
    {M short occupied multiplier exponent decay shortBound longBound : ℝ}
    (hM : 1 ≤ M) (hshort : 0 < short) (hsmall : short ≤ geo.side / 2)
    (hmesh : (geo.mesh : ℝ) ≤ short) (hweak : geo.weak ≤ 1)
    (hmul : 0 ≤ multiplier) (hdecay : 0 < decay)
    (N : ℕ) (hcap : 3 * geo.side ≤ diameterScale short N)
    (hocc : (∫ s, s.occupancy ∂μ) ≤ occupied)
    (hshortBudget : occupied * (short / geo.side) ^ 2 ≤ shortBound * M)
    (hlongBudget : multiplier ≤ longBound * M)
    (hwire : ∀ j ∈ Finset.range N, (∫ s, s.longCount exterior (diameterScale short j) ∂μ) ≤
      multiplier * (1 + geo.side / diameterScale short j) ^ 2 *
        (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))) :
    (∫ s, s.fullEnergy geo exterior ∂μ) ≤
      (73 + (17 / 2) * shortBound + 72 * longBound *
        ∑' j : ℕ, (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))) * M := by
  have h := energy_start_mean c r geo hside exterior μ hshort hsmall hmul hdecay N hcap hocc hwire
  have hgrid := coarse_square_budget c r geo hside (hmesh.trans (hsmall.trans (by linarith [geo.side_pos])))
  have hocc₀ : 0 ≤ occupied := (integral_nonneg (fun s : SquareSample (square c r) =>
    (Nat.cast_nonneg (α := ℝ) ((square c r ∩ s.active).card)))).trans hocc
  have hspacing : spacing geo / 2 ≤ (short / geo.side) / 2 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hmesh geo.side_pos.le) (by norm_num)
  have hs₀ : 0 ≤ spacing geo / 2 := div_nonneg (spacing_nonneg geo) (by norm_num)
  have hsq := pow_le_pow_left₀ hs₀ hspacing 2
  have hw := mul_le_mul_of_nonneg_right hweak (sq_nonneg (spacing geo / 2))
  have hs : geo.weak * (spacing geo / 2) ^ 2 + 4 * (short / geo.side) ^ 2 ≤
      (17 / 4) * (short / geo.side) ^ 2 := by nlinarith only [hsq, hw]
  have hc := mul_le_mul_of_nonneg_left hs hocc₀
  have htail : 0 ≤ ∑' j : ℕ, (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j))) :=
    tsum_nonneg (fun j => by positivity)
  have hl := mul_le_mul_of_nonneg_right hlongBudget htail
  exact h.trans (by nlinarith only [hgrid, hc, hshortBudget, hl, hM])

/-- Quantitative final-time lower endpoint for an oriented crossing
lower bound and an occupancy upper bound. -/
theorem energy_end_order (c : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (exterior : Config)
    (μ : Measure (SquareSample (square c r))) [IsProbabilityMeasure μ]
    {K M crossingRate occupationRate : ℝ}
    (hcross : crossingRate * K ≤ ∫ s, s.oppositeCount exterior ∂μ)
    (hocc : (∫ s, s.occupancy ∂μ) ≤ occupationRate * M)
    (hsep : occupationRate * M ≤ crossingRate * K / 8) :
    crossingRate * K / 8 ≤ ∫ s, s.fullEnergy geo exterior ∂μ := by
  have h := energy_end_mean c r geo hside exterior μ hcross hocc
  linarith only [h, hsep]

end Lorentz.Network.PhysicalEnergy
