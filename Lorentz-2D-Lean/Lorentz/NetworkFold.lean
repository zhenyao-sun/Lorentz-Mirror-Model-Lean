module

public import Lorentz.NetworkFourPort
public import Lorentz.NetworkVoltage

@[expose] public section

namespace Lorentz.Network.FourPorts

variable {V E : Type*} [Fintype E]

/-- The centered two-source response has cut current at most two. -/
theorem centered_wire_current_le (p : FourPorts V) (C : Graph V E) {v : V → ℝ}
    (hv : IsResponse (p.graph C 0) p.centeredLoad v) (e : E ⊕ Fin 2) :
    (p.graph C 0 e).weight * |(p.graph C 0 e).drop v| ≤ 2 := by
  refine wire_current_le_of_cut (by norm_num) (fun t => ?_) e
  rw [hv]
  simp only [centeredLoad, voltageTest, cutIndicator]
  split_ifs <;> norm_num

theorem centered_clamp_energy_le (p : FourPorts V) (C : Graph V E) {v : V → ℝ}
    (hv : IsResponse (p.graph C 0) p.centeredLoad v) {lo hi : ℝ} (hlo : lo ≤ hi) :
    variationEnergy (p.graph C 0) (voltageTest (clamp lo hi) v) ≤ 2 * (hi - lo) := by
  apply (clamp_energy_le_form (p.graph C 0) v lo hi).trans
  rw [hv]
  simp only [centeredLoad, voltageTest]
  have hupper (x : ℝ) : clamp lo hi x ≤ hi := min_le_right _ _
  have hlower (x : ℝ) : lo ≤ clamp lo hi x := le_min (le_max_right _ _) hlo
  linarith only [hupper (v p.a), hupper (v p.b), hlower (v p.c), hlower (v p.d)]

/-- Difference of the clipped voltages across the two strips. The
absolute offset does not matter after using `voltageTest`. -/
noncomputable def foldedVoltage (lo hi H x : ℝ) : ℝ :=
  clamp (lo + 2) (lo + H) x - clamp (hi - H) (hi - 2) x

private theorem foldedVoltage_outer {lo hi H x : ℝ} (hH : 2 ≤ H) (hspan : lo + H ≤ hi - H)
    (hx : x ≤ lo + 2 ∨ hi - 2 ≤ x) :
    foldedVoltage lo hi H x = lo - hi + H + 2 := by
  unfold foldedVoltage clamp
  rcases hx with h | h
  · rw [max_eq_right h, max_eq_right (show x ≤ hi - H by linarith),
      min_eq_left (show lo + 2 ≤ lo + H by linarith),
      min_eq_left (show hi - H ≤ hi - 2 by linarith)]
    ring
  · rw [max_eq_left (show lo + 2 ≤ x by linarith), max_eq_left (show hi - H ≤ x by linarith),
      min_eq_right (show lo + H ≤ x by linarith), min_eq_right h]
    ring

private theorem foldedVoltage_inner {lo hi H x : ℝ} (hH : 2 ≤ H)
    (hl : lo + H ≤ x) (hh : x ≤ hi - H) :
    foldedVoltage lo hi H x = lo - hi + 2 * H := by
  unfold foldedVoltage clamp
  rw [max_eq_left (show lo + 2 ≤ x by linarith), max_eq_right hh, min_eq_right hl,
    min_eq_left (show hi - H ≤ hi - 2 by linarith)]
  ring

private theorem folded_energy_le (G : Graph V E) (v : V → ℝ) (lo hi H : ℝ) :
    variationEnergy G (voltageTest (foldedVoltage lo hi H) v) ≤
      variationEnergy G (voltageTest (clamp (lo + 2) (lo + H)) v) +
        variationEnergy G (voltageTest (clamp (hi - H) (hi - 2)) v) := by
  unfold variationEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simp only [Wire.drop_voltageTest]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (G e).weight_nonneg
  let x := (G e).tail.variation v
  let y := (G e).head.variation v
  let L := clamp (lo + 2) (lo + H) x - clamp (lo + 2) (lo + H) y
  let U := clamp (hi - H) (hi - 2) x - clamp (hi - H) (hi - 2) y
  have h : 0 ≤ L * U := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (clamp_mono _ _ h)) (sub_nonpos.mpr (clamp_mono _ _ h))
    · exact mul_nonneg (sub_nonneg.mpr (clamp_mono _ _ h)) (sub_nonneg.mpr (clamp_mono _ _ h))
  change (foldedVoltage lo hi H x - foldedVoltage lo hi H y) ^ 2 ≤ L ^ 2 + U ^ 2
  rw [show foldedVoltage lo hi H x - foldedVoltage lo hi H y = L - U by
    unfold foldedVoltage L U; ring]
  nlinarith only [h]

private theorem folded_wires_vanish (p : FourPorts V) (q : Fin 3) (v : V → ℝ)
    {lo hi H : ℝ} (hH : 2 ≤ H) (hspan : lo + H ≤ hi - H)
    (hports : ∀ x ∈ ({p.a, p.b, p.c, p.d} : Set V), v x ≤ lo + 2 ∨ hi - 2 ≤ v x) :
    variationEnergy (p.wires q) (voltageTest (foldedVoltage lo hi H) v) = 0 := by
  have ha := foldedVoltage_outer hH hspan (hports p.a (by simp))
  have hb := foldedVoltage_outer hH hspan (hports p.b (by simp))
  have hc := foldedVoltage_outer hH hspan (hports p.c (by simp))
  have hd := foldedVoltage_outer hH hspan (hports p.d (by simp))
  fin_cases q <;> simp [variationEnergy, Fin.sum_univ_two, wires, Wire.unit,
    Wire.drop, Endpoint.variation, voltageTest, ha, hb, hc, hd]

/-- A point of height `H` requires resistance at least `(H - 2) / 4`
from either arc endpoint. All four port values lie in the folded outer
region, so the inserted wires contribute zero to this test. -/
theorem folded_height_le (p : FourPorts V) (C : Graph V E) {v f : V → ℝ} {q : Fin 3}
    {lo hi H : ℝ} {start y : V}
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (hf : IsUnitCurrent (p.graph C q) start y f)
    (hH : 2 < H) (hspan : lo + H ≤ hi - H)
    (hports : ∀ x ∈ ({p.a, p.b, p.c, p.d} : Set V), v x ≤ lo + 2 ∨ hi - 2 ≤ v x)
    (hstart : v start ≤ lo + 2 ∨ hi - 2 ≤ v start)
    (hyl : lo + H ≤ v y) (hyh : v y ≤ hi - H) :
    H - 2 ≤ 4 * variationEnergy (p.graph C q) f := by
  let g := voltageTest (foldedVoltage lo hi H) v
  have henergy : variationEnergy (p.graph C q) g = variationEnergy (p.graph C 0) g := by
    simp only [graph, variationEnergy_join, g, p.folded_wires_vanish _ v hH.le hspan hports,
      add_zero]
  have hfold := folded_energy_le (p.graph C 0) v lo hi H
  have hl := p.centered_clamp_energy_le C hv (lo := lo + 2) (hi := lo + H) (by linarith)
  have hh := p.centered_clamp_energy_le C hv (lo := hi - H) (hi := hi - 2) (by linarith)
  have hg : variationEnergy (p.graph C q) g ≤ 4 * (H - 2) := by
    rw [henergy]
    change variationEnergy (p.graph C 0) (voltageTest (foldedVoltage lo hi H) v) ≤ _
    linarith only [hfold, hl, hh]
  have hd := hf.drop_sq_le g
  have hdrop : g start - g y = -(H - 2) := by
    unfold g voltageTest
    rw [foldedVoltage_outer hH.le hspan hstart, foldedVoltage_inner hH.le hyl hyh]
    ring
  rw [hdrop] at hd
  have hmul := mul_le_mul_of_nonneg_left hg (variationEnergy_nonneg (p.graph C q) f)
  apply le_of_mul_le_mul_right _ (show 0 < H - 2 by linarith)
  nlinarith only [hd, hmul]

omit [Fintype E] in
private theorem incidenceVariation_eq_sum (G : Graph V E) (S : Finset (Incidence E))
    (f : V → ℝ) : incidenceVariation G S f = ∑ i ∈ S, (G i.1).drop f ^ 2 := by
  unfold incidenceVariation incidenceEnergy
  apply Finset.sum_congr rfl
  intro i _
  cases h : i.2 <;> simp [directedStep, homogeneous, h]

private theorem clamp_eq_of_bounds {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clamp lo hi x = x := by
  rw [clamp, max_eq_left hlo, min_eq_left hhi]

private theorem star_le_extreme_strips (G : Graph V E) (S : Finset (Incidence E))
    (v : V → ℝ) {lo hi H : ℝ}
    (hS : ∀ i ∈ S, (G i.1).weight = 1)
    (hband : ∀ i ∈ S, let a := (G i.1).tail.variation v; let b := (G i.1).head.variation v
      (lo ≤ a ∧ a ≤ lo + H + 2 ∧ lo ≤ b ∧ b ≤ lo + H + 2) ∨
      (hi - H - 2 ≤ a ∧ a ≤ hi ∧ hi - H - 2 ≤ b ∧ b ≤ hi)) :
    incidenceVariation G S v ≤
      2 * (variationEnergy G (voltageTest (clamp lo (lo + H + 2)) v) +
        variationEnergy G (voltageTest (clamp (hi - H - 2) hi) v)) := by
  let l := voltageTest (clamp lo (lo + H + 2)) v
  let h := voltageTest (clamp (hi - H - 2) hi) v
  have ht : incidenceVariation G S v ≤ incidenceVariation G S l + incidenceVariation G S h := by
    simp only [incidenceVariation_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rcases hband i hi with ⟨hal, hau, hbl, hbu⟩ | ⟨hal, hau, hbl, hbu⟩
    · have hEq : (G i.1).drop l = (G i.1).drop v := by
        unfold l
        rw [Wire.drop_voltageTest, clamp_eq_of_bounds hal hau, clamp_eq_of_bounds hbl hbu]
        rfl
      rw [hEq]
      linarith [sq_nonneg ((G i.1).drop h)]
    · have hEq : (G i.1).drop h = (G i.1).drop v := by
        unfold h
        rw [Wire.drop_voltageTest, clamp_eq_of_bounds hal hau, clamp_eq_of_bounds hbl hbu]
        rfl
      rw [hEq]
      linarith [sq_nonneg ((G i.1).drop l)]
  linarith only [ht, incidenceVariation_le G S hS l, incidenceVariation_le G S hS h]

private theorem centered_star_le_height (p : FourPorts V) (C : Graph V E) {v : V → ℝ}
    (hv : IsResponse (p.graph C 0) p.centeredLoad v) (S : Finset (Incidence (E ⊕ Fin 2)))
    (hS : ∀ i ∈ S, (p.graph C 0 i.1).weight = 1) {lo hi H : ℝ} (hH : 0 ≤ H)
    (hground : lo ≤ 0 ∧ 0 ≤ hi) (hlabels : ∀ x, lo ≤ v x ∧ v x ≤ hi)
    (hheight : ∀ i ∈ S, (endpoint (p.graph C 0) i).variation v ≤ lo + H ∨
      hi - H ≤ (endpoint (p.graph C 0) i).variation v) :
    incidenceVariation (p.graph C 0) S v ≤ 8 * (H + 2) := by
  have hb (e : Endpoint V) : lo ≤ e.variation v ∧ e.variation v ≤ hi := by
    cases e with
    | free x => exact hlabels x
    | fixed _ => exact hground
  have hband := star_le_extreme_strips (p.graph C 0) S v hS (lo := lo) (hi := hi) (H := H)
  have hs := hband (by
    intro i hiS
    let a := (p.graph C 0 i.1).tail.variation v
    let b := (p.graph C 0 i.1).head.variation v
    have ha : lo ≤ a ∧ a ≤ hi := hb _
    have hb' : lo ≤ b ∧ b ≤ hi := hb _
    have hstep := p.centered_wire_current_le C hv i.1
    rw [hS i hiS, one_mul] at hstep
    change |a - b| ≤ 2 at hstep
    obtain ⟨hab, hba⟩ := abs_le.mp hstep
    have h := hheight i hiS
    cases hd : i.2
    · simp only [endpoint, hd, Bool.false_eq_true, ↓reduceIte] at h
      change a ≤ lo + H ∨ hi - H ≤ a at h
      exact h.elim (fun h => Or.inl ⟨ha.1, by linarith, hb'.1, by linarith⟩)
        (fun h => Or.inr ⟨by linarith, ha.2, by linarith, hb'.2⟩)
    · simp only [endpoint, hd, ↓reduceIte] at h
      change b ≤ lo + H ∨ hi - H ≤ b at h
      exact h.elim (fun h => Or.inl ⟨ha.1, by linarith, hb'.1, by linarith⟩)
        (fun h => Or.inr ⟨by linarith, ha.2, by linarith, hb'.2⟩))
  have hl := p.centered_clamp_energy_le C hv (lo := lo) (hi := lo + H + 2) (by linarith)
  have hh := p.centered_clamp_energy_le C hv (lo := hi - H - 2) (hi := hi) (by linarith)
  linarith only [hs, hl, hh]

/-- The fold bound on the old incidence star with an arc witness attaining
height `H`. The geometry adapter chooses the extrema and the maximizing
vertex and supplies the unit current to that vertex in the output graph. -/
theorem fold_star_le (p : FourPorts V) (C : Graph V E) {v f : V → ℝ} {q : Fin 3}
    {lo hi H : ℝ} {start y : V}
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (hf : IsUnitCurrent (p.graph C q) start y f)
    (S : Finset (Incidence (E ⊕ Fin 2))) (hS : ∀ i ∈ S, (p.graph C 0 i.1).weight = 1)
    (hH : 0 ≤ H) (hground : lo ≤ 0 ∧ 0 ≤ hi) (hlabels : ∀ x, lo ≤ v x ∧ v x ≤ hi)
    (hheight : ∀ i ∈ S, (endpoint (p.graph C 0) i).variation v ≤ lo + H ∨
      hi - H ≤ (endpoint (p.graph C 0) i).variation v)
    (hports : ∀ x ∈ ({p.a, p.b, p.c, p.d} : Set V), v x ≤ lo + 2 ∨ hi - 2 ≤ v x)
    (hstart : v start ≤ lo + 2 ∨ hi - 2 ≤ v start)
    (hyl : lo + H ≤ v y) (hyh : v y ≤ hi - H) :
    incidenceVariation (p.graph C 0) S v ≤ 32 * (1 + variationEnergy (p.graph C q) f) := by
  have hY := p.centered_star_le_height C hv S hS hH hground hlabels hheight
  by_cases hbig : 2 < H
  · have h := p.folded_height_le C hv hf hbig (hyl.trans hyh) hports hstart hyl hyh
    linarith only [hY, h]
  · linarith only [hY, le_of_not_gt hbig, variationEnergy_nonneg (p.graph C q) f]

/-- Grounded voltage extrema occur at the corresponding port pairs.
The displayed old wires put each port within two units of an extremum. -/
theorem centered_extrema (p : FourPorts V) (C : Graph V E) {v : V → ℝ}
    (hG : IsGrounded (p.graph C 0)) (hv : IsResponse (p.graph C 0) p.centeredLoad v) :
    let lo := min (v p.c) (v p.d)
    let hi := max (v p.a) (v p.b)
    (lo ≤ 0 ∧ 0 ≤ hi) ∧ (∀ x, lo ≤ v x ∧ v x ≤ hi) ∧
      ∀ x ∈ ({p.a, p.b, p.c, p.d} : Set V), v x ≤ lo + 2 ∨ hi - 2 ≤ v x := by
  let lo := min (v p.c) (v p.d)
  let hi := max (v p.a) (v p.b)
  have hhi := two_source_maximum (p.graph C 0) hG hv
  change 0 ≤ hi ∧ ∀ x, v x ≤ hi at hhi
  have hn : IsResponse (p.graph C 0) (fun g => g p.c + g p.d - g p.a - g p.b) (-v) := by
    intro g
    rw [form_neg_left, hv g, centeredLoad]
    ring
  have hlo := two_source_maximum (p.graph C 0) hG hn
  change 0 ≤ max (-v p.c) (-v p.d) ∧ ∀ x, -v x ≤ max (-v p.c) (-v p.d) at hlo
  rw [max_neg_neg] at hlo
  change 0 ≤ -lo ∧ ∀ x, -v x ≤ -lo at hlo
  have hab := p.centered_wire_current_le C hv (.inr 0)
  have hcd := p.centered_wire_current_le C hv (.inr 1)
  change 1 * |v p.a - v p.b| ≤ 2 at hab
  change 1 * |v p.c - v p.d| ≤ 2 at hcd
  rw [one_mul] at hab hcd
  obtain ⟨hab₁, hab₂⟩ := abs_le.mp hab
  obtain ⟨hcd₁, hcd₂⟩ := abs_le.mp hcd
  change (lo ≤ 0 ∧ 0 ≤ hi) ∧ (∀ x, lo ≤ v x ∧ v x ≤ hi) ∧ _
  refine ⟨⟨by linarith only [hlo.1], hhi.1⟩, fun x => ⟨by linarith only [hlo.2 x], hhi.2 x⟩, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · right
    have : hi ≤ v p.a + 2 := max_le (by linarith) (by linarith only [hab₁])
    linarith
  · right
    have : hi ≤ v p.b + 2 := max_le (by linarith only [hab₂]) (by linarith)
    linarith
  · left
    rcases le_total (v p.c) (v p.d) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith only [hcd₂]
  · left
    rcases le_total (v p.c) (v p.d) with h | h
    · rw [min_eq_left h]
      linarith only [hcd₁]
    · rw [min_eq_right h]
      linarith

/-- The four-port fold bound on a finite arc. The bound is witnessed
by a vertex of that arc, from either entering or departing endpoint. -/
theorem fold_arc_le [Fintype V] (p : FourPorts V) (C : Graph V E) {v : V → ℝ}
    {q : Fin 3} (hG : IsGrounded (p.graph C 0)) (hQ : IsGrounded (p.graph C q))
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (S : Finset (Incidence (E ⊕ Fin 2))) (hS : ∀ i ∈ S, (p.graph C 0 i.1).weight = 1)
    (P : Finset V) {start : V} (hstartP : start ∈ P) (hstart : start = p.a ∨ start = p.b)
    (hheads : ∀ i ∈ S, ∃ x ∈ P, endpoint (p.graph C 0) i = .free x) :
    ∃ y ∈ P, incidenceVariation (p.graph C 0) S v ≤
      32 * (1 + effectiveResistance (p.graph C q) hQ start y) := by
  let lo := min (v p.c) (v p.d)
  let hi := max (v p.a) (v p.b)
  obtain ⟨hground, hlabels, hports⟩ := p.centered_extrema C hG hv
  let height (x : V) := min (v x - lo) (hi - v x)
  obtain ⟨y, hy, hmax⟩ := P.exists_max_image height ⟨start, hstartP⟩
  let H := height y
  have hH : 0 ≤ H := le_min (sub_nonneg.mpr (hlabels y).1) (sub_nonneg.mpr (hlabels y).2)
  have hyl : lo + H ≤ v y := by
    have : H ≤ v y - lo := min_le_left _ _
    linarith
  have hyh : v y ≤ hi - H := by
    have : H ≤ hi - v y := min_le_right _ _
    linarith
  have hheight (i : Incidence (E ⊕ Fin 2)) (hiS : i ∈ S) :
      (endpoint (p.graph C 0) i).variation v ≤ lo + H ∨
        hi - H ≤ (endpoint (p.graph C 0) i).variation v := by
    obtain ⟨x, hx, he⟩ := hheads i hiS
    rw [he]
    change v x ≤ lo + H ∨ hi - H ≤ v x
    have h := hmax x hx
    change min (v x - lo) (hi - v x) ≤ H at h
    rcases min_le_iff.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have houter : v start ≤ lo + 2 ∨ hi - 2 ≤ v start :=
    hports start (hstart.elim (fun h => by simp [h]) (fun h => by simp [h]))
  exact ⟨y, hy, p.fold_star_le C hv (unitVoltage_isUnitCurrent _ hQ start y)
    S hS hH hground hlabels hheight hports houter hyl hyh⟩

end Lorentz.Network.FourPorts
