import LorentzMirror.Affine.TruncatedJumpTail

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.CutVolume

open Moments

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core)

/-- Charge the actual long arrows to their own distinct first darts.
The cutoff stays in the observable through the bulk sum. -/
theorem sum_long_jump_increment_pow_le (axis : Fin d) (p : ℝ) (hp : 0 ≤ p) (L r : ℕ) :
    (∑ e : V.Arrow ω core O,
      if L ≤ V.jumpSiteDiameter ω core e.val then |p * V.displacement ω core O axis e|^r else 0) ≤
    (2*p)^r * ∑ a : V.PortAt × Bool,
      let D := V.dartJumpDiameter ω core (V.sampleDartLabel a)
      if L ≤ D then ((D+1 : ℕ) : ℝ)^r else 0 := by
  let start (e : V.Arrow ω core O) :=
    (⟨0,(V.alternating ω core).length_pos e.val⟩ : Fin ((V.alternating ω core).length e.val))
  let tag (e : V.Arrow ω core O) := V.dartLabel (V.route ω core e.val (start e))
  have hinj : Function.Injective tag := by
    intro e f h
    have h' := congrArg V.sampleDartLabel h
    simp only [tag,Moments.CutVolume.sampleDartLabel_dartLabel] at h'
    exact Subtype.ext (congrArg Sigma.fst (V.route_all_injective ω core
      (a₁ := ⟨e.val,start e⟩) (a₂ := ⟨f.val,start f⟩) h'))
  let emb : V.Arrow ω core O ↪ V.PortAt × Bool := ⟨tag,hinj⟩
  let f (a₀ : V.PortAt × Bool) :=
    let D := V.dartJumpDiameter ω core (V.sampleDartLabel a₀)
    if L ≤ D then ((D+1 : ℕ) : ℝ)^r else 0
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e : V.Arrow ω core O, (2*p)^r * f (emb e) := by
      apply Finset.sum_le_sum
      intro e _
      have hd := V.jumpSiteDiameter_le_dart ω core e.val (start e)
      by_cases he : L ≤ V.jumpSiteDiameter ω core e.val
      · rw [if_pos he]
        simp only [f,emb,Function.Embedding.coeFn_mk,tag,Moments.CutVolume.sampleDartLabel_dartLabel,
          if_pos (he.trans hd), ← mul_pow,abs_mul,abs_of_nonneg hp]
        apply pow_le_pow_left₀ (by positivity)
        have hdisp := V.abs_displacement_le_jumpSiteDiameter ω core O axis e
        have hcast : (V.jumpSiteDiameter ω core e.val : ℝ) ≤ V.dartJumpDiameter ω core (V.route ω core e.val (start e)) :=
          Nat.cast_le.mpr hd
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hdisp hp,mul_le_mul_of_nonneg_left hcast hp,
          mul_nonneg hp (show (0 : ℝ) ≤ V.dartJumpDiameter ω core (V.route ω core e.val (start e)) by positivity)]
      · rw [if_neg he]
        apply mul_nonneg (by positivity)
        dsimp [f]
        split <;> positivity
    _ = ∑ a ∈ Finset.univ.map emb, (2*p)^r*f a := by rw [Finset.sum_map]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a _ _
      apply mul_nonneg (by positivity)
      dsimp only [f]
      split <;> positivity

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Affine

open Moments

/-- The bulk long-increment part on the original product measure.
The probability input concerns each fixed physical dart and the
actual long-jump event, including bad top samples. -/
theorem markedFiniteLaw_long_jump_increment_moment {d b C : ℕ}
    (sites : Finset (Site d)) (p : ℝ) (hp : 0 ≤ p) (rate : I) (axis : Fin d)
    (r : ℕ) (hb : 1 < b) (hC : 0 < C) {q A : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A) (hsmall : (b : ℝ)^r*q ≤ 1/2)
    (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (O : ∀ z, (sampleVolume sites z.2).Orientation (extendSample sites (fun x => (z.1 x).2)) (core z)) :
    let μ := markedFiniteLaw sites p rate
    let V := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let ω := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun x => (z.1 x).2)
    (∀ (a : (sites × Port d) × Bool) j, 0 < j →
      μ.real {z | (V z).LongJumpThrough (ω z) (core z) ((V z).sampleDartLabel a) ((C*b^j : ℕ) : ℝ)}
        ≤ A*q^(2^j)) →
    (∫ z, ∑ e : (V z).Arrow (ω z) (core z) (O z),
      if C*b ≤ (V z).jumpSiteDiameter (ω z) (core z) e.val then
        |p * (V z).displacement (ω z) (core z) (O z) axis e|^r else 0 ∂μ) ≤
      (2*p)^r * (4*(d : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^r * (2*A*(b : ℝ)^r*q^2))) := by
  intro μ V ω htail
  let : IsProbabilityMeasure μ := by dsimp [μ,markedFiniteLaw]; infer_instance
  let Label := (sites × Port d) × Bool
  let D (a : Label) z := (V z).dartJumpDiameter (ω z) (core z) ((V z).sampleDartLabel a)
  let F (a : Label) z := if C*b ≤ D a z then ((D a z+1 : ℕ) : ℝ)^r else 0
  let M := ((C*b : ℕ) : ℝ)^r * (2*A*(b : ℝ)^r*q^2)
  have ha (a : Label) : (∫ z, F a z ∂μ) ≤ M := by
    apply truncated_branching_moment μ (D a) hb hC r hq hq1 hA hsmall
    intro j hj
    have he : {z | C*b^j ≤ D a z} = {z | (V z).LongJumpThrough (ω z) (core z)
        ((V z).sampleDartLabel a) ((C*b^j : ℕ) : ℝ)} := by
      ext z
      exact (V z).dartJumpDiameter_tail (ω z) (core z) ((V z).sampleDartLabel a)
        (show 0 < C*b^j by positivity)
    rw [he]
    exact htail a j hj
  calc
    _ ≤ ∫ z, (2*p)^r * ∑ a : Label, F a z ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro z
      exact CutVolume.sum_long_jump_increment_pow_le (V z) (ω z) (core z) (O z) axis p hp (C*b) r
    _ = (2*p)^r * ∑ a : Label, ∫ z, F a z ∂μ := by
      rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    _ ≤ (2*p)^r * ∑ _a : Label, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Label,Port,Fintype.card_prod,
        Fintype.card_coe,Fintype.card_fin,Fintype.card_bool,M]
      push_cast
      ring

/-- Full original-law bulk increment moment, with the short part
charged to actual marks and cuts and the long part integrated from
the fixed physical dart tail. -/
theorem markedFiniteLaw_bulk_increment_moment {d B b C : ℕ}
    (sites : Finset (Site d)) (p : ℝ) (hp : 0 ≤ p) (rate : I) (axis : Fin d)
    (r : ℕ) (hb : 1 < b) (hC : 0 < C) {q A : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hA : 0 ≤ A) (hsmall : (b : ℝ)^r*q ≤ 1/2)
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (hcell : ∀ z x, x ∈ corners z → Moments.CutVolume.cellSites x B ⊆ sites) :
    let μ := markedFiniteLaw sites p rate
    let V := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let ω := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun x => (z.1 x).2)
    let core := fun z => (V z).retainedCore (ω z) (sampleMark z.1) (corners z) (hcell z)
    (∀ (a : (sites × Port d) × Bool) j, 0 < j →
      μ.real {z | (V z).LongJumpThrough (ω z) (core z) ((V z).sampleDartLabel a) ((C*b^j : ℕ) : ℝ)}
        ≤ A*q^(2^j)) →
    ∀ O : ∀ z, (V z).Orientation (ω z) (core z),
    (∫ z, ∑ e : (V z).Arrow (ω z) (core z) (O z),
       |p * (V z).displacement (ω z) (core z) (O z) axis e|^r ∂μ) ≤
      (p*(((C*b : ℕ) : ℝ)+2))^r *
        (2*(d : ℝ)*(density p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
      (2*p)^r * (4*(d : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^r * (2*A*(b : ℝ)^r*q^2))) := by
  intro μ V ω core htail O
  let : IsProbabilityMeasure μ := by dsimp [μ,markedFiniteLaw]; infer_instance
  have hmark (z : MarkedSample sites × CutSample sites) (x : sites) (hx : x.val ∈ core z) :
      (z.1 x).1 = true := by
    have h := (Finset.mem_filter.mp hx).2.1
    simpa [sampleMark,x.property] using h
  let small z := ∑ e : (V z).Arrow (ω z) (core z) (O z),
    if (V z).jumpSiteDiameter (ω z) (core z) e.val ≤ C*b then
      |p * (V z).displacement (ω z) (core z) (O z) axis e|^r else 0
  let large z := ∑ e : (V z).Arrow (ω z) (core z) (O z),
    if C*b ≤ (V z).jumpSiteDiameter (ω z) (core z) e.val then
      |p * (V z).displacement (ω z) (core z) (O z) axis e|^r else 0
  calc
    _ ≤ ∫ z, small z + large z ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro z
      dsimp only [small,large]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro e _
      split <;> rename_i h
      · exact le_add_of_nonneg_right (by split <;> positivity)
      · rw [if_pos (le_of_not_ge h),zero_add]
    _ = (∫ z, small z ∂μ) + ∫ z, large z ∂μ := integral_add Integrable.of_finite Integrable.of_finite
    _ ≤ _ := add_le_add (markedFiniteLaw_short_jump_increment_moment sites p rate axis hp (C*b) r core hmark O)
      (markedFiniteLaw_long_jump_increment_moment sites p hp rate axis r hb hC hq hq1 hA hsmall core O htail)

end LorentzMirror.Affine
