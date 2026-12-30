import LorentzMirror.Escape.RootLate.SeedLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient

theorem markedCylinder_real {d : ℕ} (p : ℝ) (S : Finset (Site d))
    (A : Site d → Set (MarkedSite d)) (hA : ∀ z, MeasurableSet (A z)) :
    (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A)).toReal =
      ∏ z ∈ S, (markedSiteLaw d p (A z)).toReal := by
  rw [markedEnvironmentLaw, Measure.infinitePi_pi _ (fun z _ => hA z), ENNReal.toReal_prod]

/-- A cylinder at fresh trial sites: consecutive pairs at the marked
sites and blank observations elsewhere. The marked set may contain the
seed because the seed flag is divided out separately. -/
theorem trialCylinder_weight {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (F B : Finset (Site d)) (hFB : Disjoint F B) (a b : Site d → Port d)
    (hab : ∀ z ∈ F, b z ≠ a z) :
    (markedEnvironmentLaw d p
      (Set.pi (F : Set (Site d)) (fun z => markedPair (a z) (b z)) ∩ Set.pi (B : Set (Site d)) (fun _ => blank d))).toReal =
      (p / (2 * (d : ℝ) - 1)) ^ F.card * (1-p) ^ B.card := by
  rw [markedCylinder_inter p F B hFB _ _ (fun _ => markedPair_measurable _ _) (fun _ => blank_measurable d),
    ENNReal.toReal_mul, markedCylinder_real _ _ _ (fun _ => markedPair_measurable _ _),
    markedCylinder_real _ _ _ (fun _ => blank_measurable d)]
  have hf : (∏ z ∈ F, (markedSiteLaw d p (markedPair (a z) (b z))).toReal) =
      ∏ _ ∈ F, p / (2 * (d : ℝ) - 1) := Finset.prod_congr rfl fun z hz =>
    markedSiteLaw_real_pair hp (hab z hz)
  rw [hf,Finset.prod_const]
  simp_rw [markedSiteLaw_real_blank hp]
  rw [Finset.prod_const]

/-- The finite-record identity with the mark at the seed already observed.
Every other fresh marked site retains its factor of p. -/
theorem trialCylinder_weight_given_seed {d : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (S F B : Finset (Site d)) (x : Site d) (hx : x ∉ S)
    (hFB : Disjoint F B) (hSF : Disjoint S F) (hSB : Disjoint S B)
    (A : Site d → Set (MarkedSite d)) (hA : ∀ z, MeasurableSet (A z))
    (a b : Site d → Port d) (hab : ∀ z ∈ F, b z ≠ a z)
    (hcard : F.card = d + 1)
    (hpos : 0 < (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A)).toReal)
    (hd : 0 < d) :
    (markedEnvironmentLaw d p
      ((Set.pi (S : Set (Site d)) A) ∩
        (Set.pi (F : Set (Site d)) (fun z => markedPair (a z) (b z)) ∩
          Set.pi (B : Set (Site d)) (fun _ => blank d)))).toReal /
      (markedEnvironmentLaw d p
        ((Set.pi (S : Set (Site d)) A) ∩ {η | (η x).1 = true})).toReal =
      (2 * (d : ℝ) - 1)⁻¹ ^ (d + 1) * p ^ d * (1-p)^B.card := by
  classical
  have hdis : Disjoint S (F ∪ B) := Finset.disjoint_union_right.mpr ⟨hSF,hSB⟩
  let C := fun z => if z ∈ F then markedPair (a z) (b z) else blank d
  have hc (z : Site d) : MeasurableSet (C z) := by
    unfold C
    split
    · exact markedPair_measurable _ _
    · exact blank_measurable _
  have he : Set.pi (F : Set (Site d)) (fun z => markedPair (a z) (b z)) ∩
      Set.pi (B : Set (Site d)) (fun _ => blank d) = Set.pi (↑(F ∪ B) : Set (Site d)) C := by
    ext η
    constructor
    · rintro ⟨hf,hb⟩ z hz
      by_cases hfz : z ∈ F
      · simpa only [C,ite_eq_left hfz] using hf z hfz
      · simpa only [C,ite_eq_right hfz] using hb z ((Finset.mem_union.mp hz).resolve_left hfz)
    · intro h
      constructor
      · intro z hz
        have hfz : z ∈ F := hz
        simpa only [C,ite_eq_left hfz] using h z (Finset.mem_union_left B hfz)
      · intro z hz
        have hbz : z ∈ B := hz
        have hfz : z ∉ F := fun hh => (Finset.disjoint_left.mp hFB) hh hbz
        simpa only [C,ite_eq_right hfz] using h z (Finset.mem_union_right F hbz)
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le,hp.2⟩
  rw [he,markedCylinder_inter p S (F ∪ B) hdis _ _ hA hc,← he,ENNReal.toReal_mul,
    trialCylinder_weight hp' F B hFB a b hab,fresh_mark_for_record d hp' S x hx A hA,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.1.le,hcard]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 2*(d:ℝ)-1 ≠ 0 := by linarith
  have hp₀ : p ≠ 0 := hp.1.ne'
  rw [div_pow, pow_succ p, inv_pow]
  field_simp

/-- A single Bernoulli factor controls the loss from all required fresh
blanks, uniformly when their number is at most a fixed multiple of 1/p. -/
theorem blank_power_lower {p C : ℝ} {n : ℕ} (hp : p ∈ Set.Ioc (0 : ℝ) (1/2))
    (hn : (n : ℝ) * p ≤ C) : Real.exp (-2 * C) ≤ (1-p)^n := by
  have hp₁ : 0 < 1 - p := by linarith [hp.2]
  have hlog := Real.one_sub_inv_le_log_of_pos hp₁
  have hlow : -2*p ≤ 1 - (1-p)⁻¹ := by
    rw [inv_eq_one_div, le_sub_iff_add_le, ← le_sub_iff_add_le']
    apply (div_le_iff₀ hp₁).mpr
    nlinarith [mul_nonneg hp.1.le (show 0 ≤ 1 - 2*p by linarith [hp.2])]
  have hbound : -2 * C ≤ n * Real.log (1-p) := by
    calc
      _ ≤ n * (-2*p) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow.trans hlog) (Nat.cast_nonneg _)
  rw [← Real.exp_log hp₁, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hbound

end LorentzMirror.Escape.RootLate
