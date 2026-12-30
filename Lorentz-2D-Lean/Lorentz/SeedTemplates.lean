module

public import Lorentz.Elongation

@[expose] public section

namespace Lorentz.Geometry

/-- A unit direction and the two projected intervals of a normalized witness. -/
abbrev SeedData := Point × Point × Point

def seedLong (d : SeedData) (x : Point) : ℝ := d.1.1 * x.1 + d.1.2 * x.2

def seedShort (d : SeedData) (x : Point) : ℝ := -d.1.2 * x.1 + d.1.1 * x.2

def seedWidth (d : SeedData) : ℝ := d.2.1.2 - d.2.1.1

def seedHeight (d : SeedData) : ℝ := d.2.2.2 - d.2.2.1

def seedDomain (δ : ℝ) : Set SeedData :=
  {d | d ∈ Set.Icc
      ((-1, -1), (-16, -16), (-16, -16)) ((1, 1), (16, 16), (16, 16)) ∧
    d.1.1 ^ 2 + d.1.2 ^ 2 = 1 ∧ 1/2 ≤ seedWidth d ∧
    0 ≤ seedHeight d ∧ (1 + δ) * seedHeight d ≤ seedWidth d}

theorem isCompact_seedDomain (δ : ℝ) : IsCompact (seedDomain δ) := by
  let bounds : Set SeedData := Set.Icc
    ((-1, -1), (-16, -16), (-16, -16)) ((1, 1), (16, 16), (16, 16))
  have hclosed : IsClosed {d : SeedData | d.1.1 ^ 2 + d.1.2 ^ 2 = 1 ∧
      1/2 ≤ seedWidth d ∧ 0 ≤ seedHeight d ∧ (1 + δ) * seedHeight d ≤ seedWidth d} := by
    have hw : Continuous seedWidth := by unfold seedWidth; fun_prop
    have hh : Continuous seedHeight := by unfold seedHeight; fun_prop
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const hw).inter
        ((isClosed_le continuous_const hh).inter (isClosed_le (by fun_prop) hw)))
  exact (isCompact_Icc : IsCompact bounds).inter_right hclosed

/-- Fixed rectangle from the center of a template neighborhood. Long sides
are moved inwards and short sides outwards to leave uniform capture margins. -/
def CapturesSeed (ε : ℝ) (template witness : SeedData) : Prop :=
  (∀ x : Point, |x.1| ≤ 8 → |x.2| ≤ 8 →
    seedLong witness x = witness.2.1.1 →
      seedLong template x ≤ template.2.1.1 + ε) ∧
  (∀ x : Point, |x.1| ≤ 8 → |x.2| ≤ 8 →
    seedLong witness x = witness.2.1.2 →
      template.2.1.2 - ε ≤ seedLong template x) ∧
  (∀ x : Point, |x.1| ≤ 8 → |x.2| ≤ 8 →
    witness.2.2.1 ≤ seedShort witness x → seedShort witness x ≤ witness.2.2.2 →
      template.2.2.1 - ε ≤ seedShort template x ∧
      seedShort template x ≤ template.2.2.2 + ε)

theorem capturesSeed_of_dist (ε : ℝ) (a b : SeedData)
    (h : dist a b < ε / 32) : CapturesSeed ε a b := by
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at h
  rcases h with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩
  have hlong (x : Point) (hx : |x.1| ≤ 8) (hy : |x.2| ≤ 8) :
      |seedLong a x - seedLong b x| ≤ ε / 2 := by
    have he : seedLong a x - seedLong b x =
        (a.1.1 - b.1.1) * x.1 + (a.1.2 - b.1.2) * x.2 := by unfold seedLong; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith only [mul_le_mul h₁.le hx (abs_nonneg _) (by linarith [abs_nonneg (a.1.1-b.1.1)]),
      mul_le_mul h₂.le hy (abs_nonneg _) (by linarith [abs_nonneg (a.1.2-b.1.2)])]
  have hshort (x : Point) (hx : |x.1| ≤ 8) (hy : |x.2| ≤ 8) :
      |seedShort a x - seedShort b x| ≤ ε / 2 := by
    have he : seedShort a x - seedShort b x =
        -((a.1.2 - b.1.2) * x.1) + (a.1.1 - b.1.1) * x.2 := by unfold seedShort; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    nlinarith only [mul_le_mul h₂.le hx (abs_nonneg _) (by linarith [abs_nonneg (a.1.2-b.1.2)]),
      mul_le_mul h₁.le hy (abs_nonneg _) (by linarith [abs_nonneg (a.1.1-b.1.1)])]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hy he
    have hp := (abs_le.mp (hlong x hx hy)).2
    have hd := (abs_lt.mp h₃).1
    have hε := abs_nonneg (a.1.1-b.1.1)
    linarith
  · intro x hx hy he
    have hp := (abs_le.mp (hlong x hx hy)).1
    have hd := (abs_lt.mp h₄).2
    have hε := abs_nonneg (a.1.1-b.1.1)
    linarith
  · intro x hx hy hlo hhi
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hshort x hx hy)
    have hd₁ := (abs_lt.mp h₅).2
    have hd₂ := (abs_lt.mp h₆).1
    have hε := abs_nonneg (a.1.1-b.1.1)
    exact ⟨by linarith, by linarith⟩

/-- The actual finite family of normalized rectangle data. The resulting
gate interval is shortened by 2ε on each end and the transverse interval is widened by
2ε at each end. The separation from the witness is at least ε. -/
theorem exists_finite_seed_templates (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ templates : Finset (seedDomain δ),
      (∀ a ∈ templates,
        (1 + δ / 2) * (seedHeight a.val + 4 * (δ / 128)) ≤
          seedWidth a.val - 4 * (δ / 128)) ∧
      ∀ b ∈ seedDomain δ, ∃ a ∈ templates, CapturesSeed (δ / 128) a.val b := by
  classical
  let ε := δ / 128
  let U (a : seedDomain δ) : Set SeedData := Metric.ball a.val (ε / 32)
  have hs : seedDomain δ ⊆ ⋃ a, U a := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (by dsimp [ε]; positivity)⟩
  obtain ⟨T, hT⟩ := (isCompact_seedDomain δ).elim_finite_subcover U
    (fun _ ↦ Metric.isOpen_ball) hs
  refine ⟨T, ?_, ?_⟩
  · intro a _
    have ⟨_, _, hw, hh, hratio⟩ := a.property
    have hgap : δ / 8 ≤ seedWidth a.val - (1 + δ / 2) * seedHeight a.val := by
      by_cases H : (1/4 : ℝ) ≤ seedHeight a.val
      · nlinarith only [hratio, mul_le_mul_of_nonneg_left H hδ.le]
      · have hh' : seedHeight a.val ≤ 1/4 := le_of_not_ge H
        have hm := mul_le_mul hδ' hh' hh (by norm_num : 0 ≤ (1 : ℝ))
        nlinarith only [hw, hh', hm, hδ']
    have hmul := mul_le_mul_of_nonneg_left hδ' (show 0 ≤ δ by positivity)
    nlinarith only [hgap, hmul, hδ]
  · intro b hb
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hT hb)
    obtain ⟨ham, hdist⟩ := Set.mem_iUnion.mp ha
    exact ⟨a, ham, capturesSeed_of_dist _ _ _ (Metric.mem_ball'.mp hdist)⟩

end Lorentz.Geometry
