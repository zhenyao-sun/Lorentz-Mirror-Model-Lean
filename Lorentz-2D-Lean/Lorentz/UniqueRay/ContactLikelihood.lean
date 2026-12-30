module

public import Lorentz.UniqueRay.FlagDisintegration
public import Lorentz.UniqueRay.ReleaseCount

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

/-- Turning on one selected flag and changing pairings only at flagged
coordinates costs at most `3 / rate` in the ratio of the original
weight to the new weight. Other already-on flags carry pairing-independent
mass, including a former earliest contact. -/
theorem insideFlagWeight_one_contact_le (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 < rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (p p' : InsideFlags sites) (x : ↥sites)
    (hon : (p' x).2 = true)
    (hrest : ∀ y : ↥sites, y ≠ x → p y = p' y ∨ ((p y).2 = true ∧ (p' y).2 = true)) :
    insideFlagWeight q rate sites p ≤ ENNReal.ofReal (3 / rate) * insideFlagWeight q rate sites p' := by
  let w (a : InsideFlags sites) (y : ↥sites) := ENNReal.ofReal (flagMass q rate (a y).1 (a y).2)
  have hrest' : ∏ y ∈ Finset.univ.erase x, w p y = ∏ y ∈ Finset.univ.erase x, w p' y := by
    apply Finset.prod_congr rfl
    intro y hy
    rcases hrest y (Finset.mem_erase.mp hy).1 with h | ⟨h₁, h₂⟩
    · simp [w, h]
    · simp [w, flagMass, h₁, h₂]
  have h₀ : flagMass q rate (p x).1 (p x).2 ≤ 1 := by
    have hw : (pairingWeight q (p x).1).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pairingWeight_le_one q hq (p x).1)
    have hs := hsmall (p x).1
    cases (p x).2 <;> simp [flagMass] <;> linarith
  have hx : w p x ≤ ENNReal.ofReal (3 / rate) * w p' x := by
    have hn : 0 ≤ 3 / rate := by positivity
    rw [show w p' x = ENNReal.ofReal (rate / 3) by simp [w, flagMass, hon],
      ← ENNReal.ofReal_mul hn]
    apply ENNReal.ofReal_le_ofReal
    have heq : (3 / rate) * (rate / 3) = 1 := by field_simp
    rwa [heq]
  change (∏ y, w p y) ≤ ENNReal.ofReal (3 / rate) * (∏ y, w p' y)
  rw [← Finset.prod_erase_mul _ (w p) (Finset.mem_univ x),
    ← Finset.prod_erase_mul _ (w p') (Finset.mem_univ x), hrest']
  calc
    _ ≤ (∏ y ∈ Finset.univ.erase x, w p' y) * (ENNReal.ofReal (3 / rate) * w p' x) := by
      gcongr
    _ = _ := by ac_rfl

/-- Transfer a one-contact insertion comparison from finite exterior
sections to the actual iid flag law. The supplied decoder cap counts
source configurations per completed output. -/
theorem flaggedLaw_one_contact_insert_le (q rate : ℝ) (sites : Finset Vertex)
    (hq : 0 < q ∧ q < 1) (hrate : 0 < rate)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    {A B : Set FlaggedConfig} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (cap : ℕ)
    (hmap : ∀ᵐ outside ∂(flaggedLaw q rate sites hq hrate.le hsmall).map (outsideFlags sites),
      ∃ output : InsideFlags sites → InsideFlags sites,
        (∀ p, joinFlags sites (outside, p) ∈ A →
          joinFlags sites (outside, output p) ∈ B ∧
          ∃ x : ↥sites, (output p x).2 = true ∧
            ∀ y : ↥sites, y ≠ x → p y = output p y ∨ ((p y).2 = true ∧ (output p y).2 = true)) ∧
        ∀ p', joinFlags sites (outside, p') ∈ B →
          (Finset.univ.filter fun p : InsideFlags sites ↦
            joinFlags sites (outside, p) ∈ A ∧ output p = p').card ≤ cap) :
    flaggedLaw q rate sites hq hrate.le hsmall A ≤
      (cap : ℝ≥0∞) * ENNReal.ofReal (3 / rate) * flaggedLaw q rate sites hq hrate.le hsmall B := by
  rw [flaggedLaw_integrate_finite_fills q rate sites hq hrate.le hsmall hA,
    flaggedLaw_integrate_finite_fills q rate sites hq hrate.le hsmall hB,
    ← lintegral_const_mul' _ _ (by finiteness : (cap : ℝ≥0∞) * ENNReal.ofReal (3 / rate) ≠ ∞)]
  apply lintegral_mono_ae
  filter_upwards [hmap] with outside hout
  obtain ⟨output, hOut, hcap⟩ := hout
  refine Surgery.sum_le_of_bounded_preimages _ _ output (insideFlagWeight q rate sites)
    (insideFlagWeight q rate sites) _ cap ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hOut p (Finset.mem_filter.mp hp).2).1⟩
  · intro p hp
    obtain ⟨x, hx, hrest⟩ := (hOut p (Finset.mem_filter.mp hp).2).2
    exact insideFlagWeight_one_contact_le q rate sites hq hrate hsmall p (output p) x hx hrest
  · intro p' hp'
    simpa [Finset.filter_filter] using hcap p' (Finset.mem_filter.mp hp').2

end Lorentz.UniqueRay
