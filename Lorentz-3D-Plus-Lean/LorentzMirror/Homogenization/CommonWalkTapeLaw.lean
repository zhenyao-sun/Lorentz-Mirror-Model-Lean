import LorentzMirror.Homogenization.PhysicalTapeCutoff
import Mathlib.Probability.UniformOn
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- One independent fair common coin at each walk step. -/
noncomputable def walkCoinLaw (d : ℕ) : Measure (ℕ → PortCoin d) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (PortCoin d)))

instance walkCoinLaw_probability (d : ℕ) : IsProbabilityMeasure (walkCoinLaw d) := by
  letI : NeZero ((2*d).factorial) := ⟨(Nat.factorial_pos _).ne'⟩
  unfold walkCoinLaw
  infer_instance

private def tapeRead {d : ℕ} : {n : ℕ} → ChoiceTape (PortCoin d) n → ℕ → PortCoin d
  | 0, _, _ => ⟨0, Nat.factorial_pos _⟩
  | _+1, z, 0 => z.1
  | _+1, z, k+1 => tapeRead z.2 k

private theorem chronologicalCoinTape_eq_iff {d : ℕ} (coins : ℕ → PortCoin d) (n : ℕ)
    (z : ChoiceTape (PortCoin d) n) :
    chronologicalCoinTape coins n = z ↔ ∀ k < n, coins k = tapeRead z k := by
  induction n generalizing coins with
  | zero =>
    have hz : z = PUnit.unit := by cases z; rfl
    subst z
    exact ⟨fun _ _ hk => by omega, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,z⟩ := z
    change (coins 0,chronologicalCoinTape (fun k => coins (k+1)) n) = (u,z) ↔ _
    rw [Prod.mk.injEq,ih]
    constructor
    · rintro ⟨h₀,hs⟩ (k | k) hk
      · exact h₀
      · exact hs k (by omega)
    · intro h
      exact ⟨h 0 (Nat.succ_pos _),fun k hk => h (k+1) (by omega)⟩

theorem walkCoin_prefix_atom_measurable {d : ℕ} (n : ℕ) (z : ChoiceTape (PortCoin d) n) :
    MeasurableSet {coins : ℕ → PortCoin d | chronologicalCoinTape coins n = z} ∧
    walkCoinLaw d {coins | chronologicalCoinTape coins n = z} =
      (((2*d).factorial : ℝ≥0∞)⁻¹) ^ n := by
  have he : {coins : ℕ → PortCoin d | chronologicalCoinTape coins n = z} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun k => {tapeRead z k}) := by
    ext coins
    exact (chronologicalCoinTape_eq_iff coins n z).trans (by
      simp only [Set.mem_pi,Finset.mem_coe,Finset.mem_range,Set.mem_singleton_iff])
  rw [he]
  refine ⟨MeasurableSet.pi (Finset.range n).finite_toSet.countable
    (fun _ _ => measurableSet_singleton _),?_⟩
  letI : NeZero ((2*d).factorial) := ⟨(Nat.factorial_pos _).ne'⟩
  rw [walkCoinLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have h (u : PortCoin d) : uniformOn (Set.univ : Set (PortCoin d)) {u} =
      (((2*d).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ,Measure.count_singleton,Fintype.card_fin,one_div]
  simp only [h,Finset.prod_const,Finset.card_range]

private theorem cardCoinTape (d n : ℕ) :
    Fintype.card (ChoiceTape (PortCoin d) n) = (2*d).factorial ^ n := by
  induction n with
  | zero => change Fintype.card PUnit = _; simp
  | succ n ih =>
    change Fintype.card (PortCoin d × ChoiceTape (PortCoin d) n) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ']

/-- Integrating a finite tape observable against the actual infinite
common-coin law is exactly its finite uniform tape average. -/
theorem walkCoin_integral_prefix {d : ℕ} (n : ℕ) (f : ChoiceTape (PortCoin d) n → ℝ) :
    (∫ coins, f (chronologicalCoinTape coins n) ∂walkCoinLaw d) =
      (∑ z, f z) / Fintype.card (ChoiceTape (PortCoin d) n) := by
  letI : MeasurableSpace (ChoiceTape (PortCoin d) n) := ⊤
  letI : MeasurableSingletonClass (ChoiceTape (PortCoin d) n) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun coins : ℕ → PortCoin d => chronologicalCoinTape coins n) :=
    measurable_to_countable' fun z => (walkCoin_prefix_atom_measurable n z).1
  let ν := (walkCoinLaw d).map (fun coins => chronologicalCoinTape coins n)
  have hF : Measurable f := measurable_of_countable _
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable]
  change ∫ z, f z ∂ν = _
  rw [integral_fintype (Integrable.of_finite : Integrable f ν)]
  have ha (z : ChoiceTape (PortCoin d) n) : ν.real {z} =
      ((Fintype.card (ChoiceTape (PortCoin d) n) : ℝ))⁻¹ := by
    change ((walkCoinLaw d).map (fun coins => chronologicalCoinTape coins n)).real {z} = _
    rw [Measure.real,Measure.map_apply hm (measurableSet_singleton _)]
    change (walkCoinLaw d {coins | chronologicalCoinTape coins n = z}).toReal = _
    rw [(walkCoin_prefix_atom_measurable n z).2, ← ENNReal.inv_pow,ENNReal.toReal_inv, cardCoinTape]
    simp
  simp only [ha,smul_eq_mul,← Finset.mul_sum,div_eq_mul_inv]
  exact mul_comm _ _

end LorentzMirror.Homogenization
