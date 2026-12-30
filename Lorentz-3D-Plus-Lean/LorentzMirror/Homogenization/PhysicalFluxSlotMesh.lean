import LorentzMirror.Homogenization.PhysicalFluxCommonTest
import LorentzMirror.Homogenization.SpatialMeshTest

open MeasureTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Integrate a finitely supported floor-indexed pairing on the actual
Lebesgue cells. The observation may vary arbitrarily between cells. -/
theorem physicalFlux_floor_integral_eq_sum (width : ℝ) (hwidth : 0 < width)
    (Q : Finset (Site d)) (A : Site d → ℂ) (hA : ∀ q ∉ Q, A q = 0) :
    (∫ x : Space d, A (fun i => ⌊x i / width⌋)) = (width^d : ℝ) • ∑ q ∈ Q, A q := by
  let index (x : Space d) : Site d := fun i => ⌊x i / width⌋
  let cell (q : Site d) : Set (Space d) := index ⁻¹' {q}
  have hidx : Measurable index :=
    measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
      (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const width)
  have hc (q : Site d) : MeasurableSet (cell q) := hidx (measurableSet_singleton q)
  have hd : Set.PairwiseDisjoint (↑Q : Set (Site d)) cell := by
    intro q _ r _ hqr
    exact Set.disjoint_left.mpr fun x hx hy =>
      hqr ((show index x = q from hx).symm.trans (show index x = r from hy))
  let S := ⋃ q ∈ Q, cell q
  have hs : MeasurableSet S := Finset.measurableSet_biUnion Q fun q _ => hc q
  have hz (x : Space d) (hx : x ∉ S) : A (index x) = 0 :=
    hA _ fun hq => hx (Set.mem_iUnion₂.mpr ⟨_, hq, rfl⟩)
  have hv (q : Site d) : volume (cell q) = ENNReal.ofReal (width^d) :=
    spatialAnchorCell_volume width hwidth q
  have hconst (q : Site d) :
      (fun x => A (index x)) =ᵐ[(volume : Measure (Space d)).restrict (cell q)] fun _ => A q := by
    filter_upwards [ae_restrict_mem (hc q)] with x hx
    exact congrArg A (show index x = q from hx)
  have hi (q : Site d) : IntegrableOn (fun x => A (index x)) (cell q) volume := by
    haveI : IsFiniteMeasure ((volume : Measure (Space d)).restrict (cell q)) :=
      isFiniteMeasure_restrict.mpr (by rw [hv]; exact ENNReal.ofReal_ne_top)
    exact (integrable_const (A q)).congr (hconst q).symm
  change (∫ x, A (index x)) = _
  calc
    _ = ∫ x in S, A (index x) := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ S <;> simp [Set.indicator_apply, hx, hz]
    _ = ∑ q ∈ Q, ∫ x in cell q, A (index x) :=
      integral_biUnion_finset Q (fun q _ => hc q) hd (fun q _ => hi q)
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [integral_congr_ae (hconst q),setIntegral_const,Measure.real,hv,
        ENNReal.toReal_ofReal (pow_nonneg hwidth.le d)]

/-- The normalization of the physical sum and of the weak mesh
pairing differs by exactly the number of lattice sites per cell.
The weight here is evaluated at the true fixed offset inside the
translated cell, not at its lower corner. -/
theorem physicalFlux_offset_mesh_integral_eq (B : ℕ) [NeZero B] (ε : ℝ) (hε : 0 < ε)
    (Q : Finset (Site d)) (a : Space d) (ψ : Space d → ℂ)
    (A : Site d → ℂ)
    (hs : ∀ q ∉ Q, ψ (WithLp.toLp 2 (fun i => (q i : ℝ) * (ε*B)) + ε • a) = 0) :
    (∫ x : Space d, ψ (spatialMeshCorner (ε*B) x + ε • a) *
      A (fun i => ⌊x i / (ε*B)⌋)) =
      ((B : ℝ)^d : ℝ) • ((ε^d : ℝ) •
        ∑ q ∈ Q, ψ (WithLp.toLp 2 (fun i => (q i : ℝ) * (ε*B)) + ε • a) * A q) := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  let G (q : Site d) := ψ (WithLp.toLp 2 (fun i => (q i : ℝ) * (ε*B)) + ε • a) * A q
  change (∫ x : Space d, G (fun i => ⌊x i / (ε*B)⌋)) = _
  rw [physicalFlux_floor_integral_eq_sum _ (mul_pos hε hB) Q G
      (fun q hq => by simp [G, hs q hq]),smul_smul,mul_pow,mul_comm (ε^d)]

end LorentzMirror.Homogenization
