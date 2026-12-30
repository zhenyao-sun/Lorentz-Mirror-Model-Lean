import LorentzMirror.Homogenization.WithinCellAnchorExpense
import LorentzMirror.Homogenization.ZeroWalkEndpointPalm

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- The actual walk Palm oscillation charge of the home cell is finite.
The normalization here is precisely the physical outgoing degree. -/
theorem zeroWalkPalm_withinAnchor_expense_lt_top (hb : 3 ≤ b)
    (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hMass : 0 < zeroWalkRootMass (B := B) (b := b) L M K h p rank)
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (hF : ∀ x, Measurable (fun z => F z x))
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℝ)
    (hw₂ : ∀ s, MemLp (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank))
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t : State (n+3),
      s.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K h z.1) s.1 →
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1) :
    (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F
      (fun z => F z (zeroObservedAnchorSite (B := B) L M K h 0 z)) 0 v)
      ∂zeroWalkPalmLaw (B := B) (b := b) L M K h p rank) < ⊤ := by
  let μ := zeroObservedLaw b (n+3) p rank
  let c (z : RootedZeroSignedSample b (n+3)) := F z (zeroObservedAnchorSite (B := B) L M K h 0 z)
  let g (z : RootedZeroSignedSample b (n+3)) (t : AmbientCell (n+3) B) :=
    ENNReal.ofReal |F z (walkCellSite B 0 t)-c z|
  have hc : Measurable c := (measurable_from_prod_countable_left (f := Function.uncurry F) hF).comp
    (measurable_id.prodMk (measurable_zeroObservedAnchorSite (B := B) L M K h 0))
  have hg (t : AmbientCell (n+3) B) : Measurable (fun z => g z t) := by
    simpa only [g,Real.norm_eq_abs,Pi.sub_apply] using
      ((hF (walkCellSite B 0 t)).sub hc).norm.ennreal_ofReal
  rw [show (fun v : ZeroWalkView b (n+3) B =>
      ENNReal.ofReal (zeroWalkAbsoluteOscillation F c 0 v)) =
      (fun v => g (shiftZeroObserved (B := B) (-0) v.1) v.2) from rfl,
    zeroWalkPalm_absoluteCellTest L M K h p rank hr 0 g hg]
  let D := zeroWalkRootMass (B := B) (b := b) L M K h p rank
  let v (t : AmbientCell (n+3) B) (z : RootedZeroSignedSample b (n+3)) :=
    (zeroWalkDegree (B := B) L M K h t z : ℝ≥0∞)*g z t
  have hshift : ∀ z : RootedZeroSignedSample b (n+3), shiftZeroObserved (B := B) 0 z = z :=
    shiftZeroObserved_zero
  simp only [hshift]
  change D⁻¹ * (∫⁻ z, ∑ t, v t z ∂μ) < ⊤
  have hmeas (t : AmbientCell (n+3) B) : Measurable (v t) := by
    have hd : Measurable (fun z : RootedZeroSignedSample b (n+3) =>
        (zeroWalkPorts (B := B) L M K h true (z,t)).card) :=
      (measurable_zeroWalkPorts_card (B := B) (b := b) (d := n+3) L M K h true).comp
        (measurable_id.prodMk measurable_const)
    exact (measurable_from_nat.comp hd).mul (hg t)
  rw [lintegral_finsetSum' _ (fun t _ => (hmeas t).aemeasurable)]
  apply ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hMass)
  exact ENNReal.sum_lt_top.mpr (fun t _ =>
    zeroObserved_withinCellAnchor_expense_lt_top hb L M K h p hcap hsize hpos rank hr F w hw₂ hw t)

end LorentzMirror.Homogenization
