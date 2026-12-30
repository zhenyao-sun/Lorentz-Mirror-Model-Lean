module

public import Lorentz.NetworkExterior
public import Lorentz.NetworkStopped

@[expose] public section

namespace Lorentz.Network.Exterior

variable {V E : Type*}

def ordinary (G : Exterior V E) : Graph V E := fun e => Wire.unit (G.tail e) (G.head e)

noncomputable def divergence [Fintype E] [DecidableEq V] (G : Exterior V E) (f : V → ℝ) (v : V) : ℝ :=
  (∑ e, if G.tail e = v then (G.ordinary e).drop f else 0) -
    ∑ e, if G.head e = v then (G.ordinary e).drop f else 0

theorem form_eq_divergence [Fintype V] [Fintype E] [DecidableEq V]
    (G : Exterior V E) (f g : V → ℝ) :
    form G.ordinary f g = ∑ v, G.divergence f v * g v := by
  unfold divergence
  simp_rw [sub_mul, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset E)),
      Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset E))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold form
  change (∑ e, 1 * ((G.ordinary e).drop f) * (g (G.tail e) - g (G.head e))) = _
  simp only [one_mul, mul_sub, Finset.sum_sub_distrib]

theorem sum_divergence_eq_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : Exterior V E) (f : V → ℝ) : ∑ v, G.divergence f v = 0 := by
  have h := G.form_eq_divergence f (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  simp [form, ordinary, Wire.unit, Wire.drop, Endpoint.variation]

abbrev Interior (pins : V → Option Bool) := {v : V // pins v = none}

def pinnedEndpoint (pins : V → Option Bool) (v : V) : Endpoint (Interior pins) :=
  if h : pins v = none then .free ⟨v, h⟩ else .fixed (if pins v = some true then 1 else 0)

def pinGraph (G : Exterior V E) (pins : V → Option Bool) : Graph (Interior pins) E :=
  fun e => ⟨pinnedEndpoint pins (G.tail e), pinnedEndpoint pins (G.head e), 1, zero_le_one⟩

def extendPins (pins : V → Option Bool) (u : Interior pins → ℝ) (v : V) : ℝ :=
  (pinnedEndpoint pins v).label u

theorem extendPins_value (pins : V → Option Bool) (u : Interior pins → ℝ) {v : V} {b : Bool}
    (hv : pins v = some b) : extendPins pins u v = if b then 1 else 0 := by
  cases b <;> simp [extendPins, pinnedEndpoint, hv, Endpoint.label]

theorem pinGraph_energy [Fintype E] (G : Exterior V E) (pins : V → Option Bool)
    (u : Interior pins → ℝ) : energy (G.pinGraph pins) u = variationEnergy G.ordinary (extendPins pins u) := by
  rfl

theorem extendPins_clamp (pins : V → Option Bool) (u : Interior pins → ℝ) (v : V) :
    extendPins pins (fun w => clamp 0 1 (u w)) v = clamp 0 1 (extendPins pins u v) := by
  cases h : pins v with
  | none => simp [extendPins, pinnedEndpoint, Endpoint.label, h]
  | some b => cases b <;> simp [extendPins, pinnedEndpoint, Endpoint.label, h, clamp]

private theorem variation_lift [DecidableEq V] (pins : V → Option Bool) (w : Interior pins)
    (v : V) :
    (pinnedEndpoint pins v).variation (Pi.single w 1) = if v = w.val then 1 else 0 := by
  by_cases h : pins v = none
  · simp only [pinnedEndpoint, dite_eq_left h, Endpoint.variation, Pi.single_apply]
    have he : (⟨v, h⟩ : Interior pins) = w ↔ v = w.val :=
      ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    by_cases hv : v = w.val
    · rw [ite_eq_left hv, ite_eq_left (he.mpr hv)]
    · rw [ite_eq_right hv, ite_eq_right (fun hw => hv (he.mp hw))]
  · have hne : v ≠ w.val := fun he => h (he.symm ▸ w.property)
    simp [pinnedEndpoint, h, Endpoint.variation, hne]

theorem harmonic_divergence_zero [Fintype E] [DecidableEq V] (G : Exterior V E)
    (pins : V → Option Bool) {u : Interior pins → ℝ} (hu : IsHarmonic (G.pinGraph pins) u)
    (v : V) (hv : pins v = none) :
    G.divergence (extendPins pins u) v = 0 := by
  have h := hu (Pi.single (⟨v, hv⟩ : Interior pins) 1)
  unfold firstVariation at h
  have he (e : E) :
      (G.pinGraph pins e).drop (Pi.single (⟨v, hv⟩ : Interior pins) 1) =
      (if G.tail e = v then 1 else 0) - (if G.head e = v then 1 else 0) := by
    simp only [pinGraph, Wire.drop, variation_lift]
  simp only [pinGraph, one_mul] at h
  change (∑ e, ((G.ordinary e).drop (extendPins pins u)) *
    (G.pinGraph pins e).drop (Pi.single (⟨v, hv⟩ : Interior pins) 1)) = 0 at h
  simp_rw [he, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h
  exact h

/-- The unit Dirichlet problem with zero and one boundary values admits
a minimizing equilibrium in the unit interval, including isolated free
components. -/
theorem exists_pinned_equilibrium [Fintype E] [DecidableEq V] (G : Exterior V E)
    (pins : V → Option Bool) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
      (∀ v b, pins v = some b → f v = if b then 1 else 0) ∧
      (∀ v, pins v = none → G.divergence f v = 0) ∧
      ∀ u, (∀ v b, pins v = some b → u v = if b then 1 else 0) →
        variationEnergy G.ordinary f ≤ variationEnergy G.ordinary u := by
  obtain ⟨u, hu⟩ := exists_harmonic (G.pinGraph pins)
  let v : Interior pins → ℝ := fun i => clamp 0 1 (u i)
  have hClamped : energy (G.pinGraph pins) v ≤ energy (G.pinGraph pins) u := by
    rw [G.pinGraph_energy, G.pinGraph_energy]
    apply Finset.sum_le_sum
    intro e _
    change 1 * (extendPins pins v (G.tail e) - extendPins pins v (G.head e)) ^ 2 ≤
      1 * (extendPins pins u (G.tail e) - extendPins pins u (G.head e)) ^ 2
    simp only [one_mul, v, extendPins_clamp]
    exact clamp_sq_drop_le _ _ _ _
  have hv : IsHarmonic (G.pinGraph pins) v :=
    (harmonic_iff_minimizes _ _).2 (fun w => hClamped.trans ((harmonic_iff_minimizes _ _).1 hu w))
  refine ⟨extendPins pins v, ?_, fun v b h => extendPins_value pins _ h,
    fun v h => G.harmonic_divergence_zero pins hv v h, ?_⟩
  · intro w
    rw [show extendPins pins v w = clamp 0 1 (extendPins pins u w) from extendPins_clamp _ _ _]
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · intro u' h
    let w : Interior pins → ℝ := fun x => u' x.val
    have he : extendPins pins w = u' := by
      funext x
      cases hx : pins x with
      | none => simp [extendPins, pinnedEndpoint, hx, Endpoint.label, w]
      | some b => rw [extendPins_value pins w hx, h x b hx]
    rw [← he, ← G.pinGraph_energy, ← G.pinGraph_energy]
    exact (harmonic_iff_minimizes _ _).1 hv w


/-- Equilibrium for the ordinary conductance from one source to a
set of targets. Insulated leaves are among the remaining free vertices. -/
structure Equilibrium [Fintype E] [DecidableEq V]
    (G : Exterior V E) (source : V) (target : Finset V) where
  potential : V → ℝ
  bounded : ∀ v, 0 ≤ potential v ∧ potential v ≤ 1
  source_zero : potential source = 0
  target_one : ∀ v ∈ target, potential v = 1
  free_harmonic : ∀ v, v ≠ source → v ∉ target → G.divergence potential v = 0
  minimizes : ∀ u : V → ℝ, u source = 0 → (∀ v ∈ target, u v = 1) →
    variationEnergy G.ordinary potential ≤ variationEnergy G.ordinary u

theorem exists_equilibrium [Fintype E] [DecidableEq V] (G : Exterior V E) (source : V)
    (target : Finset V) (hdisj : source ∉ target) : Nonempty (Equilibrium G source target) := by
  let pins (v : V) := if v = source then some false else if v ∈ target then some true else none
  obtain ⟨f, hf, hpins, hfree, hmin⟩ := G.exists_pinned_equilibrium pins
  have hp₀ : pins source = some false := by simp [pins]
  have hp₁ (v : V) (hv : v ∈ target) : pins v = some true := by
    have hne : v ≠ source := fun h => hdisj (h ▸ hv)
    simp [pins, hne, hv]
  refine ⟨⟨f, hf, hpins _ _ hp₀, fun v hv => hpins v true (hp₁ v hv), ?_, ?_⟩⟩
  · intro v hne hn
    exact hfree v (by simp [pins, hne, hn])
  · intro u h0 h1
    apply hmin u
    intro v b hb
    by_cases hv : v = source
    · subst v
      have hb' : b = false := Option.some.inj (hb.symm.trans hp₀)
      simpa [hb'] using h0
    · by_cases ht : v ∈ target
      · have hb' : b = true := Option.some.inj (hb.symm.trans (hp₁ v ht))
        simpa [hb'] using h1 v ht
      · simp [pins, hv, ht] at hb

namespace Equilibrium

variable [Fintype E] [DecidableEq V] {G : Exterior V E} {source : V} {target : Finset V}

noncomputable def conductance (p : Equilibrium G source target) : ℝ :=
  variationEnergy G.ordinary p.potential

theorem conductance_nonneg (p : Equilibrium G source target) : 0 ≤ p.conductance :=
  variationEnergy_nonneg _ _

private theorem target_divergence_nonneg (p : Equilibrium G source target) (v : V) (hv : v ∈ target) :
    0 ≤ G.divergence p.potential v := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro e _
  have h (w : V) : p.potential w ≤ 1 := (p.bounded w).2
  change 0 ≤
    (if G.tail e = v then p.potential (G.tail e) - p.potential (G.head e) else 0) -
    (if G.head e = v then p.potential (G.tail e) - p.potential (G.head e) else 0)
  split_ifs with ht hh hh
  · simp
  · rw [ht, p.target_one v hv]
    linarith only [h (G.head e)]
  · rw [hh, p.target_one v hv]
    linarith only [h (G.tail e)]
  · simp

theorem conductance_eq_source [Fintype V] (p : Equilibrium G source target) :
    p.conductance = -G.divergence p.potential source := by
  unfold conductance
  rw [← form_self, G.form_eq_divergence]
  have he (v : V) : G.divergence p.potential v * p.potential v =
      G.divergence p.potential v - (if v = source then G.divergence p.potential v else 0) := by
    by_cases hv : v = source
    · simp [hv, p.source_zero]
    · by_cases ht : v ∈ target
      · simp [hv, p.target_one v ht]
      · simp [hv, p.free_harmonic v hv ht]
  simp only [he, Finset.sum_sub_distrib, G.sum_divergence_eq_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zero_sub]

/-- Every ordinary edge of the equilibrium has a voltage step at most
the conductance. The proof tests superlevel cuts with the Euler identity. -/
theorem wire_step_le_conductance [Fintype V] (p : Equilibrium G source target) (e : E) :
    |(G.ordinary e).drop p.potential| ≤ p.conductance := by
  have h := wire_current_le_of_cut (G := G.ordinary) (f := p.potential) p.conductance_nonneg
    (fun t => ?_) e
  · simpa only [ordinary, Wire.unit, one_mul] using h
  · rw [G.form_eq_divergence, p.conductance_eq_source]
    have hpt (v : V) : G.divergence p.potential v * voltageTest (cutIndicator t) p.potential v ≤
        G.divergence p.potential v - (if v = source then G.divergence p.potential v else 0) := by
      by_cases hv : v = source
      · simp [hv, voltageTest, p.source_zero]
      · by_cases ht : v ∈ target
        · simp only [ite_eq_right hv, sub_zero]
          have hb : voltageTest (cutIndicator t) p.potential v ≤ 1 := by
            simp only [voltageTest, cutIndicator]
            split_ifs <;> norm_num
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (p.target_divergence_nonneg v ht)
        · simp [hv, p.free_harmonic v hv ht]
    apply (Finset.sum_le_sum (fun v _ => hpt v)).trans_eq
    simp only [Finset.sum_sub_distrib, G.sum_divergence_eq_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, zero_sub]

/-- An ordinary subgraph inherits the one-third conductance bound from
a three-unit voltage loss in the full weighted network. The embedding
uses the actual ordinary wires and the grounded endpoint values. -/
theorem conductance_le_voltage_loss [Fintype F] (p : Equilibrium G source target)
    (full : Graph W F) {f : W → ℝ} (hf : UnitVoltageBounds full f)
    (patch : E ↪ F) (loc : V → Endpoint W)
    (htail : ∀ e, (full (patch e)).tail = loc (G.tail e))
    (hhead : ∀ e, (full (patch e)).head = loc (G.head e))
    (hweight : ∀ e, (full (patch e)).weight = 1)
    (hloss : ∀ v ∈ target, (loc v).variation f ≤ (loc source).variation f - 3) :
    p.conductance ≤ 1 / 3 := by
  let hi := (loc source).variation f
  let lo := hi - 3
  let u : V → ℝ := fun v => (hi - clamp lo hi ((loc v).variation f)) / 3
  have hlo : lo ≤ hi := by dsimp [lo]; linarith
  have h₀ : u source = 0 := by
    unfold u clamp
    change (hi - min (max hi lo) hi) / 3 = 0
    simp [max_eq_left hlo]
  have h₁ (v : V) (hv : v ∈ target) : u v = 1 := by
    unfold u clamp
    rw [max_eq_right (hloss v hv), min_eq_left hlo]
    unfold lo
    ring
  have h := p.minimizes u h₀ h₁
  change p.conductance ≤ _ at h
  apply h.trans
  calc
    variationEnergy G.ordinary u = (1 / 9) * (∑ e ∈ Finset.univ.map patch,
        (full e).weight * (full e).drop (voltageTest (clamp lo hi) f) ^ 2) := by
      unfold variationEnergy
      rw [Finset.sum_map, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [hweight, Wire.drop_voltageTest, htail, hhead]
      change (1 : ℝ) * (u (G.tail e) - u (G.head e)) ^ 2 = _
      unfold u
      ring
    _ ≤ (1 / 9) * variationEnergy full (voltageTest (clamp lo hi) f) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun e _ _ => mul_nonneg (full e).weight_nonneg (sq_nonneg _))) (by norm_num)
    _ ≤ _ := by
      have h := hf.clamp_energy_le hlo
      unfold lo at h
      linarith only [h]

end Equilibrium
end Lorentz.Network.Exterior
