import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Set MeasureTheory

namespace LorentzMirror.Moments

variable {I E : Type*} [Fintype I] [Fintype E]

/-- Count labels crossing a vertex set once per label. Parallel contacts
keep their labels, and loops contribute zero. -/
noncomputable def contactBoundary (tail head : E → I) (S : Finset I) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ¬ (tail e ∈ S ↔ head e ∈ S)

private noncomputable def layer (a : ℝ) : ℝ → ℝ := (Ioc 0 a).indicator (fun _ => 1)

private theorem layer_integrable (a : ℝ) : Integrable (layer a) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (by simp)

private theorem integral_layer {a : ℝ} (ha : 0 ≤ a) : ∫ t, layer a t = a := by
  rw [layer, integral_indicator_const 1 measurableSet_Ioc]
  simp [measureReal_def, Real.volume_Ioc, ha]

private theorem layer_sub_max_min {a b t : ℝ} (ht : 0 < t) :
    layer (max a b) t - layer (min a b) t =
      if ¬ (t ≤ a ↔ t ≤ b) then 1 else 0 := by
  by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;>
    simp [layer, ht, ha, hb]

/-- Integrating the expansion of all superlevel sets gives the cut
bound on nonnegative values supported on at most half the vertices. -/
theorem contact_coarea_le (tail head : E → I) {h : ℝ} (f : I → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupp : 2 * (Finset.univ.filter (fun x => 0 < f x)).card ≤ Fintype.card I)
    (expand : ∀ S : Finset I, 2 * S.card ≤ Fintype.card I →
      h * (S.card : ℝ) ≤ (contactBoundary tail head S).card) :
    h * (∑ x, f x) ≤ ∑ e, |f (head e) - f (tail e)| := by
  classical
  let A (t : ℝ) := h * ∑ x, layer (f x) t
  let B (t : ℝ) := ∑ e, (layer (max (f (head e)) (f (tail e))) t -
    layer (min (f (head e)) (f (tail e))) t)
  have hA : Integrable A := (integrable_finsetSum _ (fun i _ => layer_integrable (f i))).const_mul h
  have hB : Integrable B :=
    integrable_finsetSum _ fun e _ => (layer_integrable _).sub (layer_integrable _)
  have hAB : ∀ t, A t ≤ B t := by
    intro t
    by_cases ht : 0 < t
    · let S := Finset.univ.filter (fun x => t ≤ f x)
      have hcard : 2 * S.card ≤ Fintype.card I := by
        apply le_trans _ hsupp
        exact Nat.mul_le_mul_left _ (Finset.card_le_card fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans_le (Finset.mem_filter.mp hx).2⟩)
      have ha : A t = h * S.card := by
        dsimp [A, S]
        simp [layer, Set.indicator_apply, ht, ← Finset.sum_filter]
      have hb : B t = (contactBoundary tail head S).card := by
        dsimp [B]
        simp only [layer_sub_max_min ht, contactBoundary, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rw [← Finset.sum_filter]
        simp [iff_comm]
      rw [ha, hb]
      exact expand S hcard
    · simp [A, B, layer, ht]
  have hmono := integral_mono hA hB hAB
  have ha : (∫ t, A t) = h * ∑ x, f x := by
    dsimp [A]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => layer_integrable (f i))]
    simp [integral_layer, hf]
  have hb : (∫ t, B t) = ∑ e, |f (head e) - f (tail e)| := by
    dsimp [B]
    rw [integral_finsetSum _ (f := fun e t =>
      layer (max (f (head e)) (f (tail e))) t - layer (min (f (head e)) (f (tail e))) t)
      (fun e _ => (layer_integrable _).sub (layer_integrable _))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_sub (layer_integrable _) (layer_integrable _),
      integral_layer (le_trans (hf _) (le_max_left _ _)),
      integral_layer (le_min (hf _) (hf _))]
    rcases le_total (f (head e)) (f (tail e)) with he | he
    · rw [max_eq_right he, min_eq_left he, abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
    · rw [max_eq_left he, min_eq_right he, abs_of_nonneg (sub_nonneg.mpr he)]
  simpa only [ha, hb] using hmono

open Classical in
/-- The nonnegative half of the contact-graph variance inequality.
The incident-label degree counts each endpoint of each edge, so the
bound also applies to the actual marked site contacts. -/
theorem contact_halfSupport_variance (tail head : E → I) {h D : ℝ}
    (hh : 0 ≤ h) (hD : 0 ≤ D) (u : I → ℝ)
    (hu : ∀ x, 0 ≤ u x)
    (hsupp : 2 * (Finset.univ.filter (fun x => 0 < u x)).card ≤ Fintype.card I)
    (expand : ∀ S : Finset I, 2 * S.card ≤ Fintype.card I →
      h * (S.card : ℝ) ≤ (contactBoundary tail head S).card)
    (degree : ∀ x : I, (∑ e, ((if tail e = x then (1 : ℝ) else 0) +
      (if head e = x then (1 : ℝ) else 0))) ≤ D) :
    h ^ 2 * (∑ x, (u x) ^ 2) ≤ 2 * D * ∑ e, (u (head e) - u (tail e)) ^ 2 := by
  classical
  let mass := ∑ x, (u x) ^ 2
  let energy := ∑ e, (u (head e) - u (tail e)) ^ 2
  have hmass : 0 ≤ mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have henergy : 0 ≤ energy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hmass.eq_or_lt with hm | hm
  · change _ * mass ≤ _ * energy
    rw [← hm, mul_zero]
    positivity
  have hc := contact_coarea_le tail head (fun x => (u x) ^ 2) (fun _ => sq_nonneg _)
    (by
      have he (x : I) : 0 < (u x) ^ 2 ↔ 0 < u x :=
        sq_pos_iff.trans ⟨lt_of_le_of_ne (hu x) ∘ Ne.symm, ne_of_gt⟩
      simpa only [he] using hsupp) expand
  let dif (e : E) := |u (head e) - u (tail e)|
  let addEnds (e : E) := u (head e) + u (tail e)
  have hp (e : E) : |u (head e) ^ 2 - u (tail e) ^ 2| = dif e * addEnds e := by
    rw [show u (head e) ^ 2 - u (tail e) ^ 2 =
      (u (head e) - u (tail e)) * (u (head e) + u (tail e)) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (hu _) (hu _))]
  simp only [hp] at hc
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ dif addEnds
  simp only [dif, sq_abs] at hcs
  have hb : (∑ e, addEnds e ^ 2) ≤ 2 * D * mass := by
    calc
      _ ≤ 2 * ∑ e, ((u (tail e)) ^ 2 + (u (head e)) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun e _ => by dsimp [addEnds]; nlinarith [sq_nonneg (u (tail e) - u (head e))]
      _ = 2 * ∑ x, (u x) ^ 2 * ∑ e, ((if tail e = x then (1 : ℝ) else 0) +
          (if head e = x then (1 : ℝ) else 0)) := by
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq']
      _ ≤ _ := by
        change _ ≤ 2 * D * ∑ x, (u x) ^ 2
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
          mul_le_mul_of_nonneg_left (degree x) (sq_nonneg (u x))
        simp_rw [mul_comm ((u _) ^ 2) D, ← Finset.mul_sum] at hsum
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hs : (h * mass) ^ 2 ≤ (∑ e, dif e * addEnds e) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hh (le_of_lt hm)) hc _
  have hcs' : (∑ e, dif e * addEnds e) ^ 2 ≤ energy * (2 * D * mass) :=
    hcs.trans (mul_le_mul_of_nonneg_left hb henergy)
  have ha : (h ^ 2 * mass) * mass ≤ (2 * D * energy) * mass := by
    calc
      _ = (h * mass) ^ 2 := by ring
      _ ≤ _ := hs
      _ ≤ energy * (2 * D * mass) := hcs'
      _ = _ := by ring
  exact le_of_mul_le_mul_right ha hm

private theorem exists_contact_median (u : I → ℝ) :
    ∃ c : ℝ,
      2 * (Finset.univ.filter (fun x => u x < c)).card ≤ Fintype.card I ∧
      2 * (Finset.univ.filter (fun x => c < u x)).card ≤ Fintype.card I := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · let _ := hI
    exact ⟨0, by simp, by simp⟩
  let values := Finset.univ.image u
  let hi (c : ℝ) := Finset.univ.filter (fun x => c < u x)
  let lo (c : ℝ) := Finset.univ.filter (fun x => u x < c)
  let centers := values.filter (fun c => 2 * (hi c).card ≤ Fintype.card I)
  have hval : values.Nonempty := ⟨u hI.some, Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
  have hmax : hi (values.max' hval) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_ge (Finset.le_max' values _ (Finset.mem_image_of_mem u (Finset.mem_univ x))))
      (Finset.mem_filter.mp hx).2
  have hc : centers.Nonempty := by
    refine ⟨values.max' hval, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    simp [hmax]
  let c := centers.min' hc
  have hcm : c ∈ centers := Finset.min'_mem _ _
  refine ⟨c, ?_, (Finset.mem_filter.mp hcm).2⟩
  by_contra! hlarge
  change Fintype.card I < 2 * (lo c).card at hlarge
  have hlo : (lo c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image (lo c) u hlo
  have hxc : u x < c := (Finset.mem_filter.mp hx).2
  have heq : hi (u x) = Finset.univ.filter (fun y => ¬ u y < c) := by
    ext y
    simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h hy => (not_lt_of_ge (hxmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))) h,
      fun h => hxc.trans_le (le_of_not_gt h)⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset I)) (fun y => u y < c)
  change (lo c).card + _ = Fintype.card I at hpart
  rw [← heq] at hpart
  have hmem : u x ∈ centers := Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem u (Finset.mem_univ _), by omega⟩
  exact (not_lt_of_ge (Finset.min'_le _ _ hmem)) hxc

private theorem max_parts_drop (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 + (max (-a) 0 - max (-b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · simp only [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.mpr ha),
      max_eq_left (neg_nonneg.mpr hb)]
    ring_nf
    rfl
  · simp only [max_eq_right ha, max_eq_left hb.le, max_eq_left (neg_nonneg.mpr ha),
      max_eq_right (neg_nonpos.mpr hb.le)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb.le]
  · simp only [max_eq_left ha.le, max_eq_right hb, max_eq_right (neg_nonpos.mpr ha.le),
      max_eq_left (neg_nonneg.mpr hb)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hb]
  · simp [max_eq_left ha.le, max_eq_left hb.le, max_eq_right (neg_nonpos.mpr ha.le),
      max_eq_right (neg_nonpos.mpr hb.le)]

private theorem sum_sq_around_mean_le (u : I → ℝ) (c : ℝ) :
    ∑ x, (u x - (∑ y, u y) / Fintype.card I) ^ 2 ≤ ∑ x, (u x - c) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty I with hi | hi
  · let _ := hi
    simp
  let m := (∑ y, u y) / (Fintype.card I : ℝ)
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : ∑ x, (u x - m) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
    field_simp
    ring
  have hsq : (∑ x, (u x - c) ^ 2) =
      (∑ x, (u x - m) ^ 2) + (Fintype.card I : ℝ) * (m - c) ^ 2 := by
    calc
      _ = ∑ x, ((u x - m) ^ 2 + 2 * (m - c) * (u x - m) + (m - c) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hz]
  rw [hsq]
  exact le_add_of_nonneg_right (by positivity)

open Classical in
/-- The finite labelled contact expansion test controls variance around
the counting mean with constant (2D/h^2). This applies with the
incidence bound and marked contacts of a retained cell. -/
theorem contact_mean_variance (tail head : E → I) {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D)
    (u : I → ℝ)
    (expand : ∀ S : Finset I, 2 * S.card ≤ Fintype.card I →
      h * (S.card : ℝ) ≤ (contactBoundary tail head S).card)
    (degree : ∀ x : I, (∑ e, ((if tail e = x then (1 : ℝ) else 0) +
      (if head e = x then (1 : ℝ) else 0))) ≤ D) :
    h ^ 2 * (∑ x, (u x - (∑ y, u y) / Fintype.card I) ^ 2) ≤
      2 * D * ∑ e, (u (head e) - u (tail e)) ^ 2 := by
  classical
  obtain ⟨c, hc₁, hc₂⟩ := exists_contact_median u
  let up (x : I) := max (u x - c) 0
  let down (x : I) := max (c - u x) 0
  have hup (x : I) : 0 < up x ↔ c < u x := by simp [up, sub_pos]
  have hdown (x : I) : 0 < down x ↔ u x < c := by simp [down, sub_pos]
  have h1 := contact_halfSupport_variance tail head hh hD up
    (fun _ => le_max_right ..) (by simpa only [hup] using hc₂) expand degree
  have h2 := contact_halfSupport_variance tail head hh hD down
    (fun _ => le_max_right ..) (by simpa only [hdown] using hc₁) expand degree
  have he (x : I) : (u x - c) ^ 2 = up x ^ 2 + down x ^ 2 := by
    rcases le_total (u x) c with hx | hx
    · simp only [up, down, max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
      ring
    · simp [up, down, max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
  have hsum : (∑ e, ((up (head e) - up (tail e)) ^ 2 + (down (head e) - down (tail e)) ^ 2)) ≤
      ∑ e, (u (head e) - u (tail e)) ^ 2 := by
    apply Finset.sum_le_sum
    intro e _
    simpa only [up, down, neg_sub, sub_sub_sub_cancel_right] using
      max_parts_drop (u (head e) - c) (u (tail e) - c)
  calc
    _ ≤ h ^ 2 * ∑ x, (u x - c) ^ 2 := mul_le_mul_of_nonneg_left (sum_sq_around_mean_le u c) (sq_nonneg _)
    _ ≤ 2 * D * ∑ e, ((up (head e) - up (tail e)) ^ 2 + (down (head e) - down (tail e)) ^ 2) := by
      simp only [he, Finset.sum_add_distrib, mul_add]
      exact add_le_add h1 h2
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end LorentzMirror.Moments
