import LorentzMirror.Escape.RootLate.TrialCylinder
import LorentzMirror.Escape.Retention.ExteriorKernel

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

theorem measurableSet_trialEvent {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (first : Fin d)
    (len : Fin d → ℕ) (h : ∀ j, 0 < len j) :
    MeasurableSet (trialEvent axis x forward incoming first len h) := by
  rw [trialEvent_eq_cylinders]
  exact (MeasurableSet.pi (Finset.finite_toSet _).countable
    (fun _ _ => markedPair_measurable _ _)).inter
      (MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ => blank_measurable _))

theorem seed_event_probability_sum {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (first : Fin d) (p : ℝ)
    (allowed : Fin d → Finset ℕ) (h : ∀ i n, n ∈ allowed i → 0 < n)
    (record : Set (MarkedEnvironment d)) (hr : MeasurableSet record) :
    (markedEnvironmentLaw d p
      (⋃ v : ∀ j, ↥(allowed j), record ∩
        trialEvent axis x forward incoming first (fun j => (v j).val) (fun j => h j _ (v j).property))).toReal =
     ∑ v : ∀ j, ↥(allowed j),
      (markedEnvironmentLaw d p
        (record ∩ trialEvent axis x forward incoming first (fun j => (v j).val) (fun j => h j _ (v j).property))).toReal := by
  rw [measure_iUnion,tsum_fintype,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  · intro v w hne
    have hval : (fun j => (v j).val) ≠ fun j => (w j).val := fun he =>
      hne (funext fun j => Subtype.ext (congrFun he j))
    exact (trialEvent_disjoint axis x forward incoming first _ _ hval).mono
      Set.inter_subset_right Set.inter_subset_right
  · exact fun v => hr.inter (measurableSet_trialEvent axis x forward incoming first _ _)

noncomputable def seedAtomConstant (d : ℕ) : ℝ := Real.exp (8*d) * 3^d

/-- Successful-vector law after conditioning on the record and the flag.
The maximum atom applies after averaging over every admissible length,
including the displacement of the first continuation step. -/
theorem seed_success_bounds {d : ℕ} (axis : Fin d ≃ Fin d) (x shift : Site d)
    (forward : Fin d → Bool) (incoming : Port d) (first : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/2))
    (S : Finset (Site d)) (A : Site d → Set (MarkedSite d))
    (hA : ∀ z, MeasurableSet (A z)) (hpos : 0 < (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A)).toReal)
    (allowed : Fin d → Finset ℕ) (L m : ℕ) (hL : p * L ≤ 2) (hm : 1 / 3 ≤ p * m)
    (hsize : ∀ j, m ≤ (allowed j).card)
    (hlen : ∀ j k, k ∈ allowed j → 0 < k ∧ k ≤ 2*L)
    (hfresh : ∀ v : ∀ j, ↥(allowed j), Disjoint S
      (trialMarkedSites axis x forward (fun j => (v j).val) (fun j => (hlen j _ (v j).property).1)))
    (hknown : ∀ (v : ∀ j, ↥(allowed j)) z, z ∈ S →
      z ∈ flightBlanks axis x forward (fun j => (v j).val) (fun j => (hlen j _ (v j).property).1) →
        A z ⊆ blank d)
    (hfirst : trialPort axis forward first ≠ incoming.opposite)
    (hturn : ∀ j, trialPort axis forward (trialNext j) ≠ (trialPort axis forward j).opposite) :
    let W := fun v : ∀ j, ↥(allowed j) =>
      (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩
          trialEvent axis x forward incoming first (fun j => (v j).val) (fun j => (hlen j _ (v j).property).1))).toReal /
        (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩ {η | (η x).1 = true})).toReal
    ((2*(d:ℝ)-1)⁻¹ ^ (d+1) * (1/3)^d * Real.exp (-(8*d:ℝ)) ≤ ∑ v, W v) ∧
    ∀ y, (∑ v, if seedEndpoint x axis forward (fun j => (v j).val) + shift = y then W v else 0) /
      (∑ v, W v) ≤ seedAtomConstant d * p^d := by
  dsimp only
  let V := ∀ j, ↥(allowed j)
  let W := fun v : V =>
    (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩
        trialEvent axis x forward incoming first (fun j => (v j).val) (fun j => (hlen j _ (v j).property).1))).toReal /
      (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩ {η | (η x).1 = true})).toReal
  let C := (2*(d:ℝ)-1)⁻¹ ^ (d+1)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.zero_lt_of_lt first.isLt
  have hc : 0 < C := by dsimp [C]; exact pow_pos (inv_pos.mpr (by linarith)) _
  have hp₀ : 0 < p := hp.1
  have hCp : 0 ≤ C * p^d := mul_nonneg hc.le (pow_nonneg hp₀.le _)
  have hCpE : 0 ≤ C * p^d * Real.exp (-(8*d:ℝ)) := mul_nonneg hCp (Real.exp_nonneg _)
  have hC : 0 < C * (1/3)^d * Real.exp (-(8*d:ℝ)) := by positivity
  have hw (v : V) : C*p^d*Real.exp (-(8*d:ℝ)) ≤ W v ∧ W v ≤ C*p^d := by
    let ℓ := fun j => (v j).val
    let hℓ := fun j => (hlen j _ (v j).property).1
    let N := ((flightBlanks axis x forward ℓ hℓ) \ S).card
    have he : W v = C*p^d*(1-p)^N :=
      trialEvent_weight_given_seed axis x forward ℓ hℓ incoming first ⟨hp.1,hp.2.trans (by norm_num)⟩ S A hA
        (hfresh v) (hknown v) hfirst hturn hpos
    have hb : N ≤ d*(2*L) := by
      calc
        _ ≤ (flightBlanks axis x forward ℓ hℓ).card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ ∑ j, ℓ j := flightBlanks_card_le axis x forward ℓ hℓ
        _ ≤ ∑ _ : Fin d, 2*L := Finset.sum_le_sum fun j _ => (hlen j _ (v j).property).2
        _ = _ := by simp
    have hn : (N : ℝ)*p ≤ 4*d := by
      have hb' : (N : ℝ) ≤ (d:ℝ)*(2*L) := by exact_mod_cast hb
      calc
        _ ≤ (d:ℝ)*(2*L)*p := mul_le_mul_of_nonneg_right hb' hp.1.le
        _ = (2*d)*(p*L) := by ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*(d:ℝ) by positivity)]
    rw [he]
    refine ⟨mul_le_mul_of_nonneg_left ?_ hCp,?_⟩
    · simpa [show (-(8*d:ℝ)) = -2*(4*d) by ring] using blank_power_lower hp hn
    · exact mul_le_of_le_one_right hCp
        (pow_le_one₀ (by linarith [hp.2] : 0 ≤ 1-p) (by linarith [hp.1]))
  have hs : C*(1/3)^d*Real.exp (-(8*d:ℝ)) ≤ ∑ v, W v := by
    have hV := seedLength_card_ge allowed m hsize
    have hV' : (m:ℝ)^d ≤ Fintype.card V := by exact_mod_cast hV
    have hm' : (1/3:ℝ)^d ≤ (p*m)^d := pow_le_pow_left₀ (by norm_num) hm _
    calc
      _ ≤ C*(p*m)^d*Real.exp (-(8*d:ℝ)) := by gcongr
      _ = (m:ℝ)^d*(C*p^d*Real.exp (-(8*d:ℝ))) := by rw [mul_pow]; ring
      _ ≤ (Fintype.card V : ℝ)*(C*p^d*Real.exp (-(8*d:ℝ))) := mul_le_mul_of_nonneg_right hV' hCpE
      _ = ∑ _ : V, C*p^d*Real.exp (-(8*d:ℝ)) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => (hw v).1
  refine ⟨hs,?_⟩
  intro y
  let E := fun v : V => seedEndpoint x axis forward (fun j => (v j).val) + shift
  have hinj : Function.Injective E := fun a b h => funext fun j =>
    Subtype.ext (congrFun (seedEndpoint_injective x axis forward shift h) j)
  have hh := successful_endpoint_atom_le E hinj W (C*p^d) _ hC hCp
    (fun v => ⟨hCpE.trans (hw v).1,(hw v).2⟩) hs y
  have he : C * p^d / (C*(1/3)^d*Real.exp (-(8*d:ℝ))) = seedAtomConstant d * p^d := by
    unfold seedAtomConstant
    have hpow : (1/3:ℝ)^d = (3^d)⁻¹ := by rw [one_div,inv_pow]
    rw [hpow,Real.exp_neg]
    field_simp [hc.ne']
    <;> ring
  rw [he] at hh
  convert hh using 2
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : E v = y <;> simp [E,W,hv]

end LorentzMirror.Escape.RootLate
