module

public import Lorentz.Transport.DepthOutputLaw

@[expose] public section

namespace Lorentz.Transport

open Adaptive Exposure Geometry MeasureTheory Network Network.ExposedWire Network.PhysicalEnergy ProbabilityTheory
open scoped Classical ENNReal

variable {inside active : Finset Vertex}

private theorem responsePortTrace_run_congr (ω : Config)
    (start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (a b : ExposedVertex inside active → Fin 3)
    (hab : ∀ x : ↥(inside ∩ active), a (.inl x) = b (.inl x)) (n : ℕ) :
    (portTrace ω).trace.run start a n = (portTrace ω).trace.run start b n := by
  let T := (portTrace (inside := inside) (active := active) ω).trace
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := T.run start a n
    change T.step s a = T.step (T.run start b n) b
    rw [← ih]
    change T.step s a = T.step s b
    cases h : T.freshHead s with
    | none => simp [TraceNetwork.step,TraceNetwork.advance,h]
    | some y =>
      have hh : activeHead ω s.dart = some y := (portTrace ω).fresh_head_is_head h
      obtain ⟨z,_,rfl⟩ := activeHead_eq_some ω s.dart y hh
      simp [TraceNetwork.step,chosenColor,h,hab]

private theorem physicalResponseEvent_congr_active (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (hweak : 0 < geo.weak) (d : Incidence (Wires inside active ω)) (n : ℕ) (z : ℝ)
    (a b : ExposedVertex inside active → Fin 3) (hab : ∀ x : ↥(inside ∩ active), a (.inl x) = b (.inl x)) :
    physicalResponseEvent geo axis ω hweak d n z a ↔ physicalResponseEvent geo axis ω hweak d n z b := by
  unfold physicalResponseEvent Exterior.PortTrace.largeIncidenceEvent
  simp only [responsePortTrace_run_congr ω ⟨d,∅⟩ a b hab]

private theorem responseEnvelope_congr_active (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (hweak : 0 < geo.weak) (n B : ℕ) (d : Incidence (Wires inside active ω))
    (a b : ExposedVertex inside active → Fin 3) (hab : ∀ x : ↥(inside ∩ active), a (.inl x) = b (.inl x)) :
    responseEnvelope geo axis ω hweak n B d a = responseEnvelope geo axis ω hweak n B d b := by
  unfold responseEnvelope
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  unfold responseEnvelopeCharge
  rw [propext (physicalResponseEvent_congr_active geo axis ω hweak d n _ a b hab)]

/-- The fixed-incidence response score evaluated on a full physical
filling of the exposed activity mask. -/
noncomputable def responseFillingScore (inside active : Finset Vertex) (geo : PhysicalEnergy.Geometry)
    (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ) (base : Config)
    (p : ↥(inside ∩ active) → Pairing) : ℝ :=
  ∑ d : Incidence (Wires inside active base), responseEnvelope geo axis base hweak n B d
    (completionColors (fill (inside ∩ active) base p))

theorem responseFillingScore_nonneg (inside active : Finset Vertex) (geo : PhysicalEnergy.Geometry)
    (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ) (base : Config)
    (p : ↥(inside ∩ active) → Pairing) :
    0 ≤ responseFillingScore inside active geo axis hweak n B base p :=
  Finset.sum_nonneg fun d _ ↦ responseEnvelope_nonneg geo axis base hweak n B d
    (completionColors (fill (inside ∩ active) base p))

theorem responseFillingScore_uniform_le (inside active : Finset Vertex)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ) (base : Config) :
    (∫ p, responseFillingScore inside active geo axis hweak n B base p
      ∂(uniformOn Set.univ : Measure (↥(inside ∩ active) → Pairing))) ≤
      73728 * D (inside := inside) (active := active) geo base := by
  let f := responseFillingScore inside active geo axis hweak n B base
  let g (color : ExposedVertex inside active → Fin 3) := ∑ d : Incidence (Wires inside active base),
    responseEnvelope geo axis base hweak n B d color
  let : Nonempty (↥(inside ∩ active) → Pairing) := ⟨fun _ ↦ .straight⟩
  change (∫ p, f p ∂uniformOn Set.univ) ≤ _
  rw [integral_uniformFinite_eq_average f,← color_average_eq_active_average f]
  have hf (color : ExposedVertex inside active → Fin 3) : f (pairingFillingOfColors color) = g color := by
    unfold f g responseFillingScore
    apply Finset.sum_congr rfl
    intro d _
    apply responseEnvelope_congr_active
    intro x
    change pairingColorEquiv.symm (fill (inside ∩ active) base (pairingFillingOfColors color) x.val) = color (.inl x)
    rw [show fill (inside ∩ active) base (pairingFillingOfColors color) x.val = pairingColor (color (.inl x)) by
      simp [fill,x.property,pairingFillingOfColors]]
    exact pairingColorEquiv.symm_apply_apply _
  simp_rw [hf]
  have hmean := responseEnvelope_sum_mean_le (inside := inside) (active := active) geo axis base hweak B n
  change weightedMean (fun _ : ExposedVertex inside active → Fin 3 ↦
    (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)⁻¹) g ≤ _ at hmean
  have hd : subtracted (inside := inside) (active := active) geo axis base (minimizer geo axis base) ≤ D geo base :=
    Finset.single_le_sum (fun a _ ↦ subtracted_nonneg geo a base (minimizer geo a base)) (Finset.mem_univ axis)
  have he := hmean.trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 73728))
  simpa only [weightedMean,div_eq_inv_mul,Finset.mul_sum] using he

/-- The potential response budget is bounded under the actual completed
exposure law, without choosing an insertion or conditioning on its code. -/
theorem finiteExposure_completedResponseEnvelope_le {ι : Type*} [Fintype ι]
    (layout : NominationRecord ι) (sites : Finset Vertex) (hsites : layout.sites = sites)
    (exterior : Config) (inside : Finset Vertex)
    (T : ClockTest ι) (center : ι → Point) (d : ℝ)
    (hinside : T.inside = (inside : Set Vertex))
    (hdist : T.distance = fun i k ↦ dist (center i) (center k))
    (hd : 1 ≤ d) (hspacing : ∀ i k, i ≠ k → 20*d ≤ dist (center i) (center k))
    (hnear : ∀ i x, x ∈ (layout.tile i).sites → dist (center i) x.toPoint ≤ d)
    (hS : T.start ≤ T.time) (hmono : Monotone T.threshold) (hg : 0 ≤ T.threshold T.time)
    (hα : 0 ≤ T.alpha) (hαsmall : T.alpha ≤ 1/4)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) (n B : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (p : sites → Pairing) i, (∑ y ∈ (layout.tile i).sites,
      (layout.tile i).siteMass q mass (fill sites exterior p) y) ≤ 1) :
    let μ := finiteExposureLaw sites exterior layout.tile q hq mass hcap
    let sample (o : ExposureOutcome ι sites) := SquareSample.fromExposure sites
      inside exterior Finset.univ T.distance T.threshold T.start T.time T.alpha o
    let ω (o : ExposureOutcome ι sites) := fill sites exterior o.1
    (∫ o, responseFillingScore inside (sample o).active geo axis hweak n B
      (depthReference (inside ∩ (sample o).active) (ω o)) (fun x ↦ ω o x.val) ∂μ) ≤
      73728 * ∫ o, D (inside := inside) (active := (sample o).active) geo (ω o) ∂μ :=
  finiteExposure_completedScore_le layout sites hsites exterior inside T center d hinside hdist hd hspacing
    hnear hS hmono hg hα hαsmall geo 73728 (fun active ↦ responseFillingScore inside active geo axis hweak n B)
    (fun active ↦ responseFillingScore_uniform_le inside active geo axis hweak n B) q hq mass hcap

end Lorentz.Transport
