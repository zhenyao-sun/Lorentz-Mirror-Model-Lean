module

public import Lorentz.Transport.ContactPorts
public import Lorentz.Transport.OutputInverse

@[expose] public section

namespace Lorentz.Transport

open Exposure

/-- A small insertion changes the mark at its single active circuit
nominee. The peer separation is tested using each peer's own unchanged
mark. The complete activity mask agrees in either genuine output. -/
theorem smallInsertion_activeMask_iff_of_local_peers {ι : Type*} [DecidableEq ι]
    (D : ClockTest ι) (lifetime mark : ι → ℝ) (center : ι → Point)
    (hdist : D.distance = fun a b ↦ dist (center a) (center b))
    (i : ι) (x w : Vertex) (p : Pairing) {radius diam floor : ℝ}
    (hs : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hα₁ : D.alpha ≤ 1/4) (hdiam : 0 < diam)
    (hnom : D.nomination i = some x) (hactive : D.active lifetime mark i)
    (hreturn : ReturnWithin D.field x D.inside (diameterAtMost (2*diam)))
    (hnear : ∀ j y, D.nomination j = some y → dist (center j) y.toPoint ≤ radius)
    (hfar : diam / 4 ≤ dist x.toPoint w.toPoint) (hw : dist x.toPoint w.toPoint ≤ 2 * diam)
    (hbudget : 2 * radius + 2 * diam ≤ floor / 2)
    (hpeer : ∀ j, j ≠ i → Eligible lifetime D.distance D.threshold mark D.start D.time j →
      ∀ y, D.nomination j = some y →
        dist y.toPoint w.toPoint ≤ D.alpha * (D.threshold D.time * Real.exp (-mark j)) →
        floor ≤ D.threshold D.time * Real.exp (-mark j))
    (j : ι) :
    ({D with field := Surgery.switch D.field w p} : ClockTest ι).active lifetime
      (Function.update mark i (mark i + Real.log 32)) j ↔ D.active lifetime mark j := by
  let raised := Function.update mark i (mark i + Real.log 32)
  let out : ClockTest ι := {D with field := Surgery.switch D.field w p}
  have hg₀ := hg D.time ⟨hs, le_rfl⟩
  by_cases hji : j = i
  · subst j
    have hthr : D.alpha * (D.threshold D.time * Real.exp (-mark i)) < 2 * diam := by
      by_contra! hge
      obtain ⟨_, y, _, hy, htest⟩ := hactive
      cases Option.some.inj (hy.symm.trans hnom)
      apply htest
      exact hreturn.mono Set.Subset.rfl (fun _ h e he f hf u hu v hv ↦
        (h e he f hf u hu v hv).trans hge)
    exact iff_of_true (smallInsertion_active_after_shift D lifetime mark i x w p diam hnom hg hg₀ hα
      hactive hthr hdiam hfar) hactive
  · have hsame : out.active lifetime raised j ↔ out.active lifetime mark j :=
      out.active_congr_history (fun _ _ _ ↦ Iff.rfl) (Function.update_of_ne hji _ _)
    rw [hsame]
    by_cases hE : Eligible lifetime D.distance D.threshold mark D.start D.time j
    · cases hY : D.nomination j with
      | none =>
        change (_ ∧ ∃ y ∈ D.inside, D.nomination j = some y ∧ _) ↔
          (_ ∧ ∃ y ∈ D.inside, D.nomination j = some y ∧ _)
        simp [hY]
      | some y =>
        refine active_switch_iff_outside_return_ball D lifetime mark j y w p hY ?_
        let t := D.threshold D.time * Real.exp (-mark j)
        have ht : 0 ≤ t := mul_nonneg hg₀ (Real.exp_pos _).le
        obtain ⟨hi, _, _, _, _⟩ := hactive
        have hsep := hE.2 D.time ⟨hs,le_rfl⟩ i (fun h ↦ hji h.symm) hi.1
        rw [hdist] at hsep
        change t < dist (center j) (center i) at hsep
        have ha := dist_triangle (center j) y.toPoint (center i)
        have hb := dist_triangle y.toPoint w.toPoint (center i)
        have hc := dist_triangle w.toPoint x.toPoint (center i)
        have hxy := hnear j y hY
        have hxi := hnear i x hnom
        rw [dist_comm w.toPoint x.toPoint, dist_comm x.toPoint (center i)] at hc
        have hr : t < dist y.toPoint w.toPoint + 2 * radius + 2 * diam := by
          linarith only [hsep,ha,hb,hc,hxy,hxi,hw]
        have hquot := mul_le_mul_of_nonneg_right hα₁ ht
        by_contra! hread
        have hbound := hpeer j hji hE y hY hread
        change floor ≤ t at hbound
        change dist y.toPoint w.toPoint ≤ D.alpha * t at hread
        linarith only [hbudget, hquot, hbound, ht, hr,hread]
    · exact iff_of_false (fun h ↦ hE h.1) (fun h ↦ hE h.1)

/-- A small insertion changes the mark at its single active circuit
nominee. The peer separation is tested using each peer's own unchanged
mark. The complete activity mask agrees in either genuine output. -/
theorem smallInsertion_activeMask_iff {ι : Type*} [DecidableEq ι]
    (D : ClockTest ι) (lifetime mark : ι → ℝ) (center : ι → Point)
    (hdist : D.distance = fun a b ↦ dist (center a) (center b))
    (i : ι) (x w : Vertex) (p : Pairing) {radius diam floor : ℝ}
    (hs : D.start ≤ D.time)
    (hg : ∀ t ∈ Set.Icc D.start D.time, 0 ≤ D.threshold t) (hα : 0 ≤ D.alpha)
    (hα₁ : D.alpha ≤ 1/4) (hdiam : 0 < diam)
    (hnom : D.nomination i = some x) (hactive : D.active lifetime mark i)
    (hreturn : ReturnWithin D.field x D.inside (diameterAtMost (2*diam)))
    (hnear : ∀ j y, D.nomination j = some y → dist (center j) y.toPoint ≤ radius)
    (hfar : diam / 4 ≤ dist x.toPoint w.toPoint) (hw : dist x.toPoint w.toPoint ≤ 2 * diam)
    (hbudget : 2 * radius + 2 * diam ≤ floor / 2)
    (hpeer : ∀ j, j ≠ i → Eligible lifetime D.distance D.threshold mark D.start D.time j →
      floor ≤ D.threshold D.time * Real.exp (-mark j))
    (j : ι) :
    ({D with field := Surgery.switch D.field w p} : ClockTest ι).active lifetime
      (Function.update mark i (mark i + Real.log 32)) j ↔ D.active lifetime mark j := by
  exact smallInsertion_activeMask_iff_of_local_peers D lifetime mark center hdist i x w p hs hg hα hα₁
    hdiam hnom hactive hreturn hnear hfar hw hbudget (fun k hk hE _ _ _ ↦ hpeer k hk hE) j

end Lorentz.Transport
