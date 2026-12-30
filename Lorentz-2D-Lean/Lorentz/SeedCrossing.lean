module

public import Lorentz.SeedTemplates

@[expose] public section

namespace Lorentz.Geometry

open Set

/-- The last left-gate hit before the first right-gate hit gives a crossing
whose interior avoids both gates. -/
theorem continuous_gate_interval (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hleft : f 0 < a) (hright : b < f 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      s < t ∧ f s = a ∧ f t = b ∧ ∀ u ∈ Ioo s t, f u ∈ Ioo a b := by
  let R := Icc (0 : ℝ) 1 ∩ f ⁻¹' {b}
  have hR : IsCompact R := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hRne : R.Nonempty := by
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      (show b ∈ Icc (f 0) (f 1) from ⟨(hleft.trans hab).le, hright.le⟩)
    exact ⟨v, hv, hv'⟩
  obtain ⟨t, ht, hmin⟩ := hR.exists_isMinOn hRne continuous_id.continuousOn
  have ht' : f t = b := ht.2
  let L := Icc (0 : ℝ) t ∩ f ⁻¹' {a}
  have hL : IsCompact L := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hLne : L.Nonempty := by
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc ht.1.1 hf.continuousOn
      (show a ∈ Icc (f 0) (f t) from ⟨hleft.le, by rw [ht']; exact hab.le⟩)
    exact ⟨v, hv, hv'⟩
  obtain ⟨s, hs, hmax⟩ := hL.exists_isMaxOn hLne continuous_id.continuousOn
  have hs' : f s = a := hs.2
  have hst : s < t := lt_of_le_of_ne hs.1.2 (fun he ↦ hab.ne (hs'.symm.trans (he ▸ ht')))
  refine ⟨s, ⟨hs.1.1, hs.1.2.trans ht.1.2⟩, t, ht.1, hst, hs', ht', ?_⟩
  intro u hu
  constructor
  · by_contra! hn
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hu.2.le hf.continuousOn
      (show a ∈ Icc (f u) (f t) from ⟨hn, by rw [ht']; exact hab.le⟩)
    exact (not_lt_of_ge (hmax ⟨⟨hs.1.1.trans (hu.1.le.trans hv.1), hv.2⟩, hv'⟩))
      (hu.1.trans_le hv.1)
  · by_contra! hn
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc (hs.1.1.trans hu.1.le) hf.continuousOn
      (show b ∈ Icc (f 0) (f u) from ⟨(hleft.trans hab).le, hn⟩)
    exact (not_lt_of_ge (hmin ⟨⟨hv.1, hv.2.trans (hu.2.le.trans ht.1.2)⟩, hv'⟩))
      (hv.2.trans_lt hu.2)

/-- A normalized continuous witness admits an actual gate-to-gate crossing
of one of the finitely many rectangles, with clearance from the transverse sides. -/
theorem finite_seed_captures_path (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ templates : Finset (seedDomain δ),
      ∀ (b : seedDomain δ) (γ : ℝ → Point), Continuous γ →
      (∀ t ∈ Icc (0 : ℝ) 1, |(γ t).1| ≤ 8 ∧ |(γ t).2| ≤ 8 ∧
        b.val.2.2.1 ≤ seedShort b.val (γ t) ∧ seedShort b.val (γ t) ≤ b.val.2.2.2) →
      seedLong b.val (γ 0) = b.val.2.1.1 →
      seedLong b.val (γ 1) = b.val.2.1.2 →
      ∃ A ∈ templates, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        s < t ∧ seedLong A.val (γ s) = A.val.2.1.1 + 2 * (δ / 128) ∧
        seedLong A.val (γ t) = A.val.2.1.2 - 2 * (δ / 128) ∧
        (∀ u ∈ Ioo s t, seedLong A.val (γ u) ∈
          Ioo (A.val.2.1.1 + 2 * (δ / 128)) (A.val.2.1.2 - 2 * (δ / 128))) ∧
        ∀ u ∈ Icc s t, seedShort A.val (γ u) ∈
          Icc (A.val.2.2.1 - δ / 128) (A.val.2.2.2 + δ / 128) := by
  obtain ⟨T, _, hT⟩ := exists_finite_seed_templates δ hδ hδ'
  refine ⟨T, fun b γ hγ hwindow hstart hfinish ↦ ?_⟩
  obtain ⟨A, hAT, hlo, hhi, htrans⟩ := hT b.val b.property
  have hbox₀ := hwindow 0 (left_mem_Icc.mpr zero_le_one)
  have hbox₁ := hwindow 1 (right_mem_Icc.mpr zero_le_one)
  have h₀ := hlo (γ 0) hbox₀.1 hbox₀.2.1 hstart
  have h₁ := hhi (γ 1) hbox₁.1 hbox₁.2.1 hfinish
  have hwidth : (1/2 : ℝ) ≤ seedWidth A.val := A.property.2.2.1
  have hcont : Continuous (fun t ↦ seedLong A.val (γ t)) := by unfold seedLong; fun_prop
  obtain ⟨s, hs, t, ht, hst, hls, hrt, hinner⟩ := continuous_gate_interval _ hcont
    (show A.val.2.1.1 + 2 * (δ / 128) < A.val.2.1.2 - 2 * (δ / 128) by
      unfold seedWidth at hwidth
      linarith)
    (by linarith) (by linarith)
  refine ⟨A, hAT, s, hs, t, ht, hst, hls, hrt, hinner, fun u hu ↦ ?_⟩
  have ⟨hx, hy, hbot, htop⟩ := hwindow u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  exact htrans (γ u) hx hy hbot htop

end Lorentz.Geometry
