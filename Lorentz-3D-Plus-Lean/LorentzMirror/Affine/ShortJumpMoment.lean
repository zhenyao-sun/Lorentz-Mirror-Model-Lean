import LorentzMirror.Affine.TerminalDensity
import LorentzMirror.Escape.Retention.ClippedProbeLogScales
import LorentzMirror.Moments.PhysicalJumpDisplacement
import LorentzMirror.Moments.CoreMarkSelection

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.CutVolume

open Moments

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core)

private theorem arrow_count_le_marked_ports (mark : V.sites → Bool)
    (hmark : ∀ x : V.sites, x.val ∈ core → mark x = true) :
    Fintype.card (V.Arrow ω core O) ≤
      (2*d) * (Finset.univ.filter (fun x : V.sites => mark x = true)).card + Fintype.card V.Terminal := by
  let E := V.Arrow ω core O
  let S := {x : V.sites // mark x = true}
  let g : (S × Port d) ⊕ V.Terminal → V.Dart :=
    Sum.elim (fun x => .inl (x.1.val,x.2)) Sum.inr
  have hf (e : E) : ∃ x, g x = e.val.val.val := by
    cases h : e.val.val.val with
    | inl x =>
      have ht : V.tail ω core e.val = .inl x.1 := by simp [Moments.CutVolume.tail, h, Moments.CutVolume.endpoint]
      let v : V.Interior ω core := ⟨x.1,⟨e.val,ht⟩⟩
      exact ⟨.inl (⟨x.1,hmark _ (Moments.CutVolume.interior_site_mem_core v)⟩,x.2),rfl⟩
    | inr t => exact ⟨.inr t,rfl⟩
  let f (e : E) := (hf e).choose
  have he (e : E) : g (f e) = e.val.val.val := (hf e).choose_spec
  have hi : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa only [he] using congrArg g h
  have h := Fintype.card_le_of_injective f hi
  simpa [E,S,Fintype.card_sum,Fintype.card_prod,Fintype.card_subtype,Port,Nat.mul_comm] using h

/-- The whole small-diameter part is charged to actual marked ports
and terminal darts. This gives a density factor instead of counting
all physical bonds even when hardly any of them start a jump. -/
theorem sum_short_jump_increment_pow_le (mark : V.sites → Bool)
    (hmark : ∀ x : V.sites, x.val ∈ core → mark x = true)
    (axis : Fin d) (p : ℝ) (hp : 0 ≤ p) (L r : ℕ) :
    (∑ e : V.Arrow ω core O,
      if V.jumpSiteDiameter ω core e.val ≤ L then |p * V.displacement ω core O axis e|^r else 0) ≤
    (p*((L : ℝ)+2))^r *
      (((2*d : ℕ) : ℝ) * (Finset.univ.filter (fun x : V.sites => mark x = true)).card +
        Fintype.card V.Terminal) := by
  calc
    _ ≤ ∑ _e : V.Arrow ω core O, (p*((L : ℝ)+2))^r := by
      apply Finset.sum_le_sum
      intro e _
      split
      · rename_i he
        rw [abs_mul,abs_of_nonneg hp]
        apply pow_le_pow_left₀ (mul_nonneg hp (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left ((V.abs_displacement_le_jumpSiteDiameter ω core O axis e).trans
          (show (V.jumpSiteDiameter ω core e.val : ℝ) + 2 ≤ (L : ℝ) + 2 from add_le_add (Nat.cast_le.mpr he) le_rfl)) hp
      · positivity
    _ = (p*((L : ℝ)+2))^r * (Fintype.card (V.Arrow ω core O) : ℝ) := by
      simp [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast arrow_count_le_marked_ports V ω core O mark hmark

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Affine

open Moments Retention

variable {d : ℕ}

theorem mean_mark_one (sites : Finset (Site d)) (p : ℝ) (x : sites) :
    (∫ z, if (z x).1 then (1 : ℝ) else 0 ∂markedBoxLaw sites p) = density p := by
  let f (z : MarkedSample sites) := z x
  let g (u : Bool × Matching d) := if u.1 then (1 : ℝ) else 0
  have hf : Measurable f := measurable_pi_apply _
  have hmap : (markedBoxLaw sites p).map f = markedSiteLaw d p := by
    simpa [f,markedBoxLaw,Function.eval] using (Measure.pi_map_eval (fun _ : sites => markedSiteLaw d p) x)
  change (∫ z, g (f z) ∂markedBoxLaw sites p) = _
  rw [← integral_map hf.aemeasurable (measurable_of_countable g).aestronglyMeasurable, hmap]
  have hm : Measurable (fun m : Matching d => (true,m)) := measurable_const.prodMk measurable_id
  have hG : Integrable g (markedSiteLaw d p) := Integrable.of_finite
  have h₁ : Integrable g (ENNReal.ofReal (1-density p) • Measure.dirac (false,Matching.straight d)) :=
    hG.mono_measure (Measure.le_add_right le_rfl)
  have h₂ : Integrable g (ENNReal.ofReal (density p) • (uniformMatching d).map (fun m => (true,m))) :=
    hG.mono_measure (Measure.le_add_left le_rfl)
  rw [markedSiteLaw, integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable]
  simp [g, ENNReal.toReal_ofReal (show 0 ≤ density p by unfold density; positivity)]

theorem mean_marked_sites (sites : Finset (Site d)) (p : ℝ) :
    (∫ z : MarkedSample sites, ((Finset.univ.filter (fun x : sites => (z x).1 = true)).card : ℝ)
      ∂markedBoxLaw sites p) = density p * sites.card := by
  have he (z : MarkedSample sites) :
      ((Finset.univ.filter (fun x : sites => (z x).1 = true)).card : ℝ) =
        ∑ x : sites, if (z x).1 then 1 else 0 := by
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases (z x).1 <;> simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp [mean_mark_one,mul_comm]

/-- Actual original-law short-jump contribution for every integer
moment, including the fourth and eighth moments used in the affine
comparison. The bound holds for any marked core and orientation
chosen from the entire realized finite-box sample. -/
theorem markedFiniteLaw_short_jump_increment_moment (sites : Finset (Site d)) (p : ℝ)
    (rate : I) (axis : Fin d) (hp : 0 ≤ p) (L r : ℕ)
    (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (hcore : ∀ z (x : sites), x.val ∈ core z → (z.1 x).1 = true)
    (O : ∀ z, (sampleVolume sites z.2).Orientation (extendSample sites (fun x => (z.1 x).2)) (core z)) :
    let μ := markedFiniteLaw sites p rate
    let V := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let ω := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun x => (z.1 x).2)
    (∫ z, ∑ e : (V z).Arrow (ω z) (core z) (O z),
      if (V z).jumpSiteDiameter (ω z) (core z) e.val ≤ L then
        |p * (V z).displacement (ω z) (core z) (O z) axis e|^r else 0 ∂μ) ≤
      (p*((L : ℝ)+2))^r *
        (2*(d : ℝ)*(density p + (rate : ℝ))*sites.card + exteriorPortCount sites) := by
  intro μ V ω
  let : IsProbabilityMeasure μ := by dsimp [μ,markedFiniteLaw]; infer_instance
  let n (z : MarkedSample sites) := ((Finset.univ.filter (fun x : sites => (z x).1 = true)).card : ℝ)
  let t (z : CutSample sites) := (Fintype.card (sampleVolume sites z).Terminal : ℝ)
  have hn : (∫ z : MarkedSample sites × CutSample sites, n z.1 ∂μ) = density p * sites.card := by
    have hm : μ.map Prod.fst = markedBoxLaw sites p := by simp [μ,markedFiniteLaw]
    rw [← integral_map measurable_fst.aemeasurable (measurable_of_countable n).aestronglyMeasurable,hm]
    exact mean_marked_sites sites p
  have ht : (∫ z : MarkedSample sites × CutSample sites, t z.2 ∂μ) = exteriorPortCount sites +
      (rate : ℝ) * ((sites.card * (2*d) - exteriorPortCount sites : ℕ) : ℝ) := by
    have hm : μ.map Prod.snd = cutLaw sites rate := by simp [μ,markedFiniteLaw]
    rw [← integral_map measurable_snd.aemeasurable (measurable_of_countable t).aestronglyMeasurable,hm]
    exact expected_terminal_count sites rate
  calc
    _ ≤ ∫ z, (p*((L : ℝ)+2))^r * (((2*d : ℕ) : ℝ)*n z.1 + t z.2) ∂μ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro z
      exact CutVolume.sum_short_jump_increment_pow_le (V z) (ω z) (core z) (O z)
        (fun x => (z.1 x).1) (hcore z) axis p hp L r
    _ = (p*((L : ℝ)+2))^r * (((2*d : ℕ) : ℝ)*(density p*sites.card) +
          (exteriorPortCount sites + (rate : ℝ) *
            ((sites.card * (2*d) - exteriorPortCount sites : ℕ) : ℝ))) := by
      rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul,hn,ht]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : (((sites.card*(2*d) - exteriorPortCount sites : ℕ) : ℝ)) ≤
          ((sites.card*(2*d) : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le ..)
      have hh := mul_le_mul_of_nonneg_left h rate.property.1
      push_cast at hh ⊢
      linarith only [hh]

open Retention.ClippedProbeScale in
/-- On the exact kinetic box the short contribution has the desired
dilute normalization, plus the actual exterior port term. -/
theorem kinetic_short_jump_increment_moment (sites : Finset (Site d)) (p : ℝ)
    (rate : I) (axis : Fin d) (hp : 0 < p) (hp1 : p ≤ 1) (hrate : (rate : ℝ) ≤ p)
    (hH : 1 ≤ logDensity p) (t r : ℕ)
    (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (hcore : ∀ z (x : sites), x.val ∈ core z → (z.1 x).1 = true)
    (O : ∀ z, (sampleVolume sites z.2).Orientation (extendSample sites (fun x => (z.1 x).2)) (core z)) :
    let μ := markedFiniteLaw sites p rate
    let V := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let ω := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun x => (z.1 x).2)
    (∫ z, ∑ e : (V z).Arrow (ω z) (core z) (O z),
      if (V z).jumpSiteDiameter (ω z) (core z) e.val ≤ t*box p then
        |p * (V z).displacement (ω z) (core z) (O z) axis e|^r else 0 ∂μ) ≤
      ((3*(t : ℝ)+2)*(logDensity p)^4)^r *
        (4*(d : ℝ)*p*sites.card + exteriorPortCount sites) := by
  intro μ V ω
  have h := markedFiniteLaw_short_jump_increment_moment sites p rate axis hp.le (t*box p) r core hcore O
  have hd := density_of_mem ⟨hp.le,hp1⟩
  rw [hd] at h
  have hr0 := rate.property.1
  have hH0 : 0 ≤ logDensity p := by linarith
  refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · apply pow_le_pow_left₀ (by positivity)
    have hbox := (box_mul_bounds hp).2
    have hH4 : 1 ≤ (logDensity p)^4 := one_le_pow₀ hH
    push_cast
    calc
      _ = (t : ℝ)*(p*(box p : ℝ))+2*p := by ring
      _ ≤ (t : ℝ)*(3*(logDensity p)^4)+2*(logDensity p)^4 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hbox.trans (by linarith)) (by positivity)
        · linarith
      _ = _ := by ring
  · have he : 2*(d : ℝ)*(p+(rate : ℝ))*sites.card ≤ 4*(d : ℝ)*p*sites.card := by
      have hh := mul_le_mul_of_nonneg_right (show p+(rate : ℝ) ≤ 2*p by linarith)
        (show 0 ≤ 2*(d : ℝ)*sites.card by positivity)
      linarith only [hh]
    exact add_le_add he le_rfl

end LorentzMirror.Affine
