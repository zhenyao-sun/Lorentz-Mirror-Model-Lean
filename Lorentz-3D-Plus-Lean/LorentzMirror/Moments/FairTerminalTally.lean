import LorentzMirror.Moments.ActualAssignment
import LorentzMirror.Affine.FairPhysicalRealization
import LorentzMirror.Moments.RetainedFibrePayoff

namespace LorentzMirror.Moments

open scoped BigOperators

theorem euclidean_norm_rpow_le_same_coordinate_powers {d : ℕ} (x : Space d) {r : ℝ}
    (hr : 2 ≤ r) :
    ‖x‖^r ≤ (d : ℝ)^(r/2-1) * ∑ j : Fin d, |x j|^r := by
  have hsum : 0 ≤ ∑ j : Fin d, ‖x j‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow, ← Real.rpow_mul hsum]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin d))) (f := fun j => ‖x j‖^2)
    (show 1 ≤ r/2 by linarith) (fun j _ => sq_nonneg ‖x j‖)
  have hp (j : Fin d) : (‖x j‖^2)^(r/2) = |x j|^r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Real.norm_eq_abs]
    congr 1
    ring
  rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
  simpa only [Finset.card_univ, Fintype.card_fin, hp]
    using h


end LorentzMirror.Moments

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror Retention MeasureTheory
open scoped Classical BigOperators

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)

noncomputable section

/-- At a cut half-incidence the physical arrow starts at the terminal
exactly when the site's half-dart points in. -/
theorem isSource_iff_inward_cut (core : Finset (Site d)) (t : V.Terminal) :
    V.IsSource ω core (V.orientationFromSigns ω core s) t ↔
      ¬ (V.exposureBoxOrientation ω s).outward t.val.state := by
  let a := (V.terminalJump ω core t).val
  let b : ActiveHalf ω V.sites V.cuts :=
    ⟨t.val.state, (V.exposureBoxOrientation ω s).terminal _ t.val.1.property
      ((V.terminated_iff_not_kept _).1 t.property)⟩
  have he : (V.alternating ω ∅).cross a = V.activeHalfDart ω b := Subtype.ext rfl
  have hsign : (V.physicalHalfSigns ω s).sign b = !(s.forward (V.pathEntry ω a)) := by
    change s.forward (V.pathEntry ω (V.activeHalfDart ω b)) = _
    rw [← he,V.pathEntry_cross,s.opposite_forward]
  have ho : (V.exposureBoxOrientation ω s).outward t.val.state ↔
      (V.physicalHalfSigns ω s).sign b = true :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨b.property,h⟩⟩
  change s.forward (V.pathEntry ω a) = true ↔ _
  rw [ho,hsign]
  cases s.forward (V.pathEntry ω a) <;> decide

/-- Enumerate the once-counted physical terminals by the incoming
incidences of the actual oriented exposure. -/
def fairEntryTerminalEquiv (core : Finset (Site d)) :
    (V.exposureBoxOrientation ω s).Entry ≃
      {t : V.Terminal // V.IsSource ω core (V.orientationFromSigns ω core s) t} := by
  let B := V.exposureBoxOrientation ω s
  let f (a : B.Entry) : V.Terminal :=
    ⟨(⟨a.val.val.1,a.val.property.1⟩,a.val.val.2),
      (V.terminated_iff_not_kept _).2 a.property⟩
  refine ⟨fun a => ⟨f a,(V.isSource_iff_inward_cut ω s core (f a)).2 a.val.property.2.2⟩,
    fun t => ⟨⟨t.val.val.state,t.val.val.1.property,
      B.terminal _ t.val.val.1.property ((V.terminated_iff_not_kept _).1 t.val.property),
      (V.isSource_iff_inward_cut ω s core t.val).1 t.property⟩,
      (V.terminated_iff_not_kept _).1 t.val.property⟩,?_,?_⟩
  · intro a
    exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  · intro t
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext rfl) rfl))

theorem fairEntryTerminalEquiv_apply (core : Finset (Site d))
    (a : (V.exposureBoxOrientation ω s).Entry) :
    V.retentionTerminalEquiv (V.fairEntryTerminalEquiv ω s core a).val =
      (V.exposureBoxOrientation ω s).entryTerminal a := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Terminal powers computed with the original frozen partners can be
summed once per incoming terminal in the retained report. -/
theorem terminalMoment_eq_fairSourcePayoff (core : Finset (Site d)) (r : ℝ)
    (u : FairProfile V.sites V.cuts)
    (flags : V.sites → Bool) (known : V.sites → Port d → Option (Port d))
    (ho : (V.exposureBoxOrientation ω s).ObservedProfile flags known u.1)
    (hs : (V.exposureBoxOrientation ω s).SignsAgree u) :
    let B := V.exposureBoxOrientation ω s
    let cost (a : BoxTerminal V.sites V.cuts) (b : BoxTerminal V.sites V.cuts) :=
      ‖V.terminalPosition (V.retentionTerminalEquiv.symm b) -
        V.terminalPosition (V.retentionTerminalEquiv.symm a)‖^r
    V.terminalMoment (profileEnvironment V.sites u.1) r =
      ∑ a : B.Entry, B.sourceTerminalPayoff (cost (B.entryTerminal a)) a u := by
  intro B cost
  let η := profileEnvironment V.sites u.1
  let z := V.pathSignsOfHalfSigns η u.2
  have hB : V.exposureBoxOrientation η z = B :=
    V.exposureBoxOrientation_of_fairProfile ω s flags known u ho hs
  let g (D : BoxOrientation V.sites V.cuts) :=
    ∑ a : D.Entry, D.sourceTerminalPayoff (cost (D.entryTerminal a)) a u
  change V.terminalMoment η r = g B
  rw [← hB,V.terminalMoment_eq_sum_sources η core z]
  let e := V.fairEntryTerminalEquiv η z core
  let f (t : V.Terminal) := ‖V.terminalDisplacement η t‖^r
  let P := V.IsSource η core (V.orientationFromSigns η core z)
  letI : Fintype (Subtype P) := Fintype.ofFinite _
  change (∑ t : V.Terminal, if P t then f t else 0) = _
  rw [← Finset.sum_filter]
  have hsub := Finset.sum_subtype (p := P) (F := inferInstance) (Finset.univ.filter P)
    (fun t => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f
  rw [hsub]
  calc
    _ = ∑ a : (V.exposureBoxOrientation η z).Entry, f (e a).val :=
      (e.sum_comp (fun t => f t.val)).symm
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro a _
  let t := (e a).val
  have ht : V.retentionTerminalEquiv t = (V.exposureBoxOrientation η z).entryTerminal a :=
    V.fairEntryTerminalEquiv_apply η z core a
  change ‖V.terminalPosition (V.terminalExit η t) - V.terminalPosition t‖^r =
    ‖V.terminalPosition (V.retentionTerminalEquiv.symm
        (boxPartner η ((V.exposureBoxOrientation η z).entryTerminal a))) -
      V.terminalPosition (V.retentionTerminalEquiv.symm ((V.exposureBoxOrientation η z).entryTerminal a))‖^r
  rw [← ht, ← V.terminalExit_eq_boxPartner, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The conditional Euclidean endpoint moment is the exact sum of the
physical Green coefficients times the terminal displacement powers. -/
theorem fairFibre_terminalMoment_eq_labelled (core : Finset (Site d)) (p r : ℝ)
    (flags : V.sites → Bool) (known : V.sites → Port d → Option (Port d))
    (hW : Nonempty ((V.exposureBoxOrientation ω s).ActiveCompletions flags known))
    (hpos : fairProfileLaw V.sites V.cuts p
      ((V.exposureBoxOrientation ω s).endpointFibre flags known hW) ≠ 0) :
    let B := V.exposureBoxOrientation ω s
    let F := B.endpointFibre flags known hW
    let μ := ProbabilityTheory.cond (fairProfileLaw V.sites V.cuts p) F
    let G := (B.physicalCompression flags known hW).graph.supportGraph
    let position (a : BoxTerminal V.sites V.cuts) := V.terminalPosition (V.retentionTerminalEquiv.symm a)
    (∫ u : FairProfile V.sites V.cuts, V.terminalMoment (profileEnvironment V.sites u.1) r ∂μ) =
      ∑ a : B.Entry, ∑ b : B.OutTerminal,
        G.connectionValue (B.compressedSource flags known hW a).val
          (B.compressedSink flags known hW b.val b.property).val *
        ‖position (B.exitTerminal b.val b.property) - position (B.entryTerminal a)‖^r := by
  intro B F μ G position
  let cost (a : B.Entry) (b : BoxTerminal V.sites V.cuts) :=
    ‖position b - position (B.entryTerminal a)‖^r
  have hf : ∀ᵐ u ∂ μ, u ∈ F := ProbabilityTheory.ae_cond_mem F.toFinite.measurableSet
  have hpoint : (fun u : FairProfile V.sites V.cuts =>
      V.terminalMoment (profileEnvironment V.sites u.1) r) =ᵐ[μ]
      fun u => ∑ a : B.Entry, B.sourceTerminalPayoff (cost a) a u := hf.mono fun u hu => by
    obtain ⟨ho,hs⟩ := (B.mem_compressedFairProfile_iff flags known hW u).mp hu
    exact V.terminalMoment_eq_fairSourcePayoff ω s core r u flags known ho hs
  rw [integral_congr_ae hpoint]
  have hi (a : B.Entry) : Integrable (B.sourceTerminalPayoff (cost a) a) μ :=
    (SimpleFunc.ofFinite (B.sourceTerminalPayoff (cost a) a)).integrable_of_isFiniteMeasure
  rw [integral_finsetSum Finset.univ (fun a _ => hi a)]
  apply Finset.sum_congr rfl
  intro a _
  exact B.fairFibre_sourceTerminalPayoff flags known hW p (cost a) a hpos

/-- The conditional Euclidean moment is bounded by the sum of scalar
endpoint payoffs in the same physical fair fibre. -/
theorem fairFibre_terminalMoment_le_coordinatePayoffs (core : Finset (Site d)) (p r : ℝ)
    (hr : 2 ≤ r)
    (flags : V.sites → Bool) (known : V.sites → Port d → Option (Port d))
    (hW : Nonempty ((V.exposureBoxOrientation ω s).ActiveCompletions flags known))
    (hpos : fairProfileLaw V.sites V.cuts p
      ((V.exposureBoxOrientation ω s).endpointFibre flags known hW) ≠ 0) :
    let B := V.exposureBoxOrientation ω s
    let μ := ProbabilityTheory.cond (fairProfileLaw V.sites V.cuts p) (B.endpointFibre flags known hW)
    let position (a : BoxTerminal V.sites V.cuts) := V.terminalPosition (V.retentionTerminalEquiv.symm a)
    (∫ u : FairProfile V.sites V.cuts, V.terminalMoment (profileEnvironment V.sites u.1) r ∂μ) ≤
      (d : ℝ)^(r/2-1) * ∑ j : Fin d, ∫ u, ∑ a : B.Entry,
        B.sourceTerminalPayoff
          (fun b => |position b j - position (B.entryTerminal a) j|^r) a u ∂μ := by
  intro B μ position
  let F := B.endpointFibre flags known hW
  let cost (j : Fin d) (u : FairProfile V.sites V.cuts) :=
    ∑ a : B.Entry, B.sourceTerminalPayoff
      (fun b => |position b j - position (B.entryTerminal a) j|^r) a u
  change (∫ u : FairProfile V.sites V.cuts,
    V.terminalMoment (profileEnvironment V.sites u.1) r ∂μ) ≤
      (d : ℝ)^(r/2-1) * ∑ j : Fin d, ∫ u, cost j u ∂μ
  have hi (j : Fin d) : Integrable (cost j) μ :=
    (SimpleFunc.ofFinite (cost j)).integrable_of_isFiniteMeasure
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j), ← integral_const_mul]
  apply integral_mono_ae
  · exact (SimpleFunc.ofFinite (fun u : FairProfile V.sites V.cuts =>
      V.terminalMoment (profileEnvironment V.sites u.1) r)).integrable_of_isFiniteMeasure
  · exact (SimpleFunc.ofFinite (fun u : FairProfile V.sites V.cuts =>
      (d : ℝ)^(r/2-1) * ∑ j : Fin d, cost j u)).integrable_of_isFiniteMeasure
  · have hf : ∀ᵐ u ∂ μ, u ∈ F := ProbabilityTheory.ae_cond_mem F.toFinite.measurableSet
    filter_upwards [hf] with u hu
    obtain ⟨ho,hs⟩ := (B.mem_compressedFairProfile_iff flags known hW u).mp hu
    rw [V.terminalMoment_eq_fairSourcePayoff ω s core r u flags known ho hs]
    dsimp only [cost]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    exact euclidean_norm_rpow_le_same_coordinate_powers
      (position (boxPartner (profileEnvironment V.sites u.1) (B.entryTerminal a)) -
        position (B.entryTerminal a)) hr

end
end LorentzMirror.Moments.CutVolume
