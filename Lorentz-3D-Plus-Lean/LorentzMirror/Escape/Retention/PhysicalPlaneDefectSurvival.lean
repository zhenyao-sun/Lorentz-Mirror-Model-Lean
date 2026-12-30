import LorentzMirror.Escape.Retention.PhysicalFrozenProbeWords

namespace LorentzMirror.Retention

open MeasureTheory
open scoped Classical BigOperators ENNReal

variable {d : ℕ} {ι : Type*}

/-- Deterministic transport through the actual matching field and
prescribed exterior. None is the terminal outcome. -/
def frozenProbeStep (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (x : Option (ι × Port d)) : Option (ι × Port d) :=
  x.bind fun a => L.move (a.1,ω (physical a.1) a.2)

def frozenProbeCircuit (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (a : ι × Port d) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (frozenProbeStep L physical ω)^[q] (some a) = some a

def frozenProbeSurvives (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (n : ℕ) (a : ι × Port d) : Prop :=
  (frozenProbeStep L physical ω)^[n] (some a) ≠ none

/-- Circuit arrivals survive every deterministic-time probe, even
if the finite transcript would be stopped at a closing arrival. -/
theorem frozenProbeCircuit_survives (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (n : ℕ) (a : ι × Port d)
    (ha : frozenProbeCircuit L physical ω a) : frozenProbeSurvives L physical ω n a := by
  obtain ⟨q,hq,hr⟩ := ha
  let step := frozenProbeStep L physical ω
  have hnone (k : ℕ) : step^[k] none = none := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  have hblocks (k : ℕ) : step^[q*k] (some a) = some a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,Function.iterate_add_apply,hr,ih]
  intro hn
  have hle : n ≤ q*n := by simpa using Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hq)
  have hsplit : q*n = (q*n-n)+n := by omega
  have h := hblocks n
  rw [hsplit,Function.iterate_add_apply,hn,hnone] at h
  contradiction

noncomputable def planeCircuitSites {B : ℕ} (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (start : Fin B × Fin B → ι × Port d) : Finset (Fin B × Fin B) :=
  Finset.univ.filter (fun x => frozenProbeCircuit L physical ω (start x))

noncomputable def planeProbeDefect {B : ℕ} (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (start : Fin B × Fin B → ι × Port d) (ρ : ℝ) : Prop :=
  ρ*(B : ℝ)^2 ≤ (planeCircuitSites L physical ω start).card

/-- On the simultaneous plane-defect event, every uniform starting
plane has frozen success probability at least the defect threshold. -/
theorem planeProbeDefect_survival_mass_ge {B : ℕ} (hB : 0 < B)
    (L : ExteriorLinks ι d) (physical : ι → Site d) (ω : Environment d)
    (start : Fin B × Fin B → ι × Port d) (n : ℕ) (ρ : ℝ)
    (hdefect : planeProbeDefect L physical ω start ρ) :
    ρ ≤ ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      (if frozenProbeSurvives L physical ω n (start x) then 1 else 0) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hB₂ : (0 : ℝ) < (B : ℝ)^2 := pow_pos hB' _
  have hc : (↑(planeCircuitSites L physical ω start).card : ℝ)/(B : ℝ)^2 ≤
      ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
        (if frozenProbeSurvives L physical ω n (start x) then 1 else 0) := by
    rw [← Finset.mul_sum]
    calc
      _ = (1/(B : ℝ)^2)*∑ x : Fin B × Fin B,
          (if frozenProbeCircuit L physical ω (start x) then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        unfold planeCircuitSites
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        by_cases h : frozenProbeCircuit L physical ω (start x)
        · simp [h,frozenProbeCircuit_survives L physical ω n (start x) h]
        · simp only [ite_eq_right h]
          split <;> norm_num
  exact ((le_div_iff₀ hB₂).mpr hdefect).trans hc

/-- The same defect lower bound holds when the next probe first
chooses uniformly from any nonempty available family of the
specified planes, then chooses one of its incoming states. -/
theorem uniformAvailablePlaneDefect_survival_mass_ge {B : ℕ} (hB : 0 < B)
    (J : Type*) [Fintype J] [Nonempty J]
    (L : ExteriorLinks ι d) (physical : ι → Site d) (ω : Environment d)
    (start : J → Fin B × Fin B → ι × Port d) (n : ℕ) (ρ : ℝ)
    (hdefect : ∀ j, planeProbeDefect L physical ω (start j) ρ) :
    ρ ≤ ∑ j, (1/(Fintype.card J : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
      (if frozenProbeSurvives L physical ω n (start j x) then 1 else 0) := by
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  calc
    _ = ∑ _ : J, (1/(Fintype.card J : ℝ))*ρ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (planeProbeDefect_survival_mass_ge hB L physical ω (start j) n ρ (hdefect j))
        (by positivity)

/-- A normalized repeated probe experiment in a fixed environment.
The available family can vary with the full preceding record.
An abort is counted as success through all remaining trials. -/
noncomputable def repeatedSurvivalProbe
    {B : ℕ} {J H : Type*} (L : ExteriorLinks ι d) (physical : ι → Site d)
    (ω : Environment d) (n : ℕ) (available : H → Finset J) (abort : H → Prop)
    (start : J → Fin B × Fin B → ι × Port d)
    (advance : H → J → Fin B × Fin B → H) :
    ℕ → H → ℝ
  | 0, _ => 1
  | s+1, h => if abort h then 1 else
      ∑ j ∈ available h, (1/((available h).card : ℝ)) * ∑ x : Fin B × Fin B,
        (1/(B : ℝ)^2) * (if frozenProbeSurvives L physical ω n (start j x) then
          repeatedSurvivalProbe L physical ω n available abort start advance s (advance h j x) else 0)

/-- For the actual frozen field on the simultaneous defect event,
the probability of all repeated probe successes is at least the
specified defective fraction to the number of probes. -/
theorem repeatedSurvivalProbe_ge_of_defects
    {B : ℕ} {J H : Type*} (hB : 0 < B)
    (L : ExteriorLinks ι d) (physical : ι → Site d) (ω : Environment d) (n : ℕ)
    (available : H → Finset J) (abort : H → Prop)
    (start : J → Fin B × Fin B → ι × Port d) (advance : H → J → Fin B × Fin B → H)
    (hna : ∀ h, ¬abort h → (available h).Nonempty)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hdefect : ∀ h j, j ∈ available h → planeProbeDefect L physical ω (start j) ρ)
    (s : ℕ) (h : H) :
    ρ^s ≤ repeatedSurvivalProbe L physical ω n available abort start advance s h := by
  induction s generalizing h with
  | zero => simp [repeatedSurvivalProbe]
  | succ s ih =>
      unfold repeatedSurvivalProbe
      by_cases hab : abort h
      · rw [ite_eq_left hab]
        exact pow_le_one₀ hρ.1 hρ.2
      · rw [ite_eq_right hab]
        have hN : 0 < ((available h).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (hna h hab)
        have hlocal (j : J) (hj : j ∈ available h) :
            ρ^(s+1) ≤ ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
              (if frozenProbeSurvives L physical ω n (start j x) then
                repeatedSurvivalProbe L physical ω n available abort start advance s (advance h j x) else 0) := by
          rw [pow_succ, mul_comm]
          refine (mul_le_mul_of_nonneg_right
            (planeProbeDefect_survival_mass_ge hB L physical ω (start j) n ρ (hdefect h j hj))
              (pow_nonneg hρ.1 _)).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases he : frozenProbeSurvives L physical ω n (start j x)
          · simpa only [he,ite_true,mul_one] using
              mul_le_mul_of_nonneg_left (ih (advance h j x)) (show 0 ≤ (1/(B : ℝ)^2) by positivity)
          · simp [he]
        calc
          _ = ∑ _ ∈ available h, (1/((available h).card : ℝ))*ρ^(s+1) := by
            rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
            field_simp
          _ ≤ _ := Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hlocal j hj) (by positivity)

/-- Integrating the actual repeated-probe lower bound over the
simultaneous defect event yields its original probability times
the product of the individual defective fractions. -/
theorem simultaneousDefects_mul_le_repeatedProbe_mass
    {B : ℕ} {J H : Type*} (hB : 0 < B)
    (L : ExteriorLinks ι d) (physical : ι → Site d) (n : ℕ)
    (available : Environment d → H → Finset J) (abort : Environment d → H → Prop)
    (start : J → Fin B × Fin B → ι × Port d)
    (advance : Environment d → H → J → Fin B × Fin B → H)
    {D : Set (Environment d)} (hD : MeasurableSet D)
    (hna : ∀ ω ∈ D, ∀ h, ¬abort ω h → (available ω h).Nonempty)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hdefect : ∀ ω ∈ D, ∀ h j, j ∈ available ω h → planeProbeDefect L physical ω (start j) ρ)
    (p : ℝ) (s : ℕ) (h : H) :
    environmentLaw d p D * ENNReal.ofReal (ρ^s) ≤
      ∫⁻ ω, ENNReal.ofReal (repeatedSurvivalProbe L physical ω n (available ω) (abort ω)
        start (advance ω) s h) ∂(environmentLaw d p) := by
  let c := ENNReal.ofReal (ρ^s)
  let f := fun ω : Environment d => ENNReal.ofReal
    (repeatedSurvivalProbe L physical ω n (available ω) (abort ω) start (advance ω) s h)
  have hpoint (ω : Environment d) : D.indicator (fun _ => c) ω ≤ f ω := by
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]
      exact ENNReal.ofReal_le_ofReal (repeatedSurvivalProbe_ge_of_defects hB L physical ω n
        (available ω) (abort ω) start (advance ω) (hna ω hω) hρ (hdefect ω hω) s h)
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  calc
    _ = ∫⁻ ω, D.indicator (fun _ => c) ω ∂(environmentLaw d p) := by
      rw [lintegral_indicator hD,lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      exact mul_comm _ _
    _ ≤ _ := lintegral_mono hpoint

end LorentzMirror.Retention
