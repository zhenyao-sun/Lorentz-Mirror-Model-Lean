import LorentzMirror.Affine.TerminalNormalization
import LorentzMirror.Affine.NormalizedTrial
import LorentzMirror.Moments.PhysicalRetainedExit
import LorentzMirror.Moments.FairTerminalTally

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine

open Moments DirectedNetwork Retention

variable {I T E : Type*} [Fintype I] [Fintype E]

/-- Read the affine endpoint ratio using a physical sink arrow. The
two cardinalities count literally the same acyclic completions. -/
theorem endpointRatio_eq_connectionValue (G : DirectedNetwork I T E)
    (hg : G.ReachesGround) (hb : G.Balanced) (hP : Nonempty (Completions G))
    (s e : E) (a b : T) (hs : G.tail s = .inr a) (he : G.head e = .inr b)
    (hunique : ∀ t, G.head t = .inr b → t = e) :
    endpointRatio G s b = G.arrowGraph.connectionValue s e := by
  let H := G.arrowGraph
  let Y := {P : H.DirectedAssignment // P.Acyclic H ∧ EndsAt (P.next H) s e}
  let X := {P : Completions G // ∃ t, EndsAt (P.val.next H) s t ∧ G.head t = .inr b}
  let f : X ≃ Y :=
    ⟨fun P => ⟨P.val.val,P.val.property,by
        obtain ⟨t,hreach,ht⟩ := P.property
        exact hunique t ht ▸ hreach⟩,
      fun P => ⟨⟨P.val,P.property.1⟩,e,P.property.2,he⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hs' : H.tail s = none := by simp [H,arrowGraph,hs,interiorOption]
  have he' : H.head e = none := by simp [H,arrowGraph,he,interiorOption]
  have h := H.terminal_connection_ratio_all hs' he'
    (G.arrowGraph_exit_nonempty (G.reachesSink_of_balanced hb hg))
    (fun x => by
      have h := G.arrowGraph_balanced hb x
      convert h using 1) hP
  unfold endpointRatio
  rw [Nat.card_congr f]
  exact h

private theorem connectionValue_classical [dI : DecidableEq I] [dE : DecidableEq E]
    (H : ArrowGraph I E) (a b : E) :
    @ArrowGraph.connectionValue I E _ _ dI dE H a b =
      @ArrowGraph.connectionValue I E _ _ (Classical.decEq I) (Classical.decEq E) H a b := by
  rw [Subsingleton.elim dI (Classical.decEq I), Subsingleton.elim dE (Classical.decEq E)]

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (s : V.PathSigns ω) (axis : Fin d) (p : ℝ)
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "O" => V.exposureBoxOrientation ω s
local notation "G" => V.directed ω core (V.orientationFromSigns ω core s)
local notation "known₀" => V.exposureKnown ω core
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore

set_option maxHeartbeats 1500000 in
include hcore in
/-- The exact corrected affine energy equals the conditional
coordinate energy in the actual marked fair exposure. The factor
one half counts the two labelled ends of each original path. -/
theorem affineEnergy_eq_fairFibre_terminal
    (hpos : fairProfileLaw V.sites V.cuts p ((O).endpointFibre flags known₀ (W)) ≠ 0) :
    let a := increment V ω core s axis p
    ∃ chi : V.Interior ω core → ℝ, (G).dirichlet chi = (G).outFlux a ∧
      affineEnergy (G) a chi =
        ∫ u, (∑ t : V.Terminal, (p * V.terminalDisplacement (profileEnvironment V.sites u.1) t axis)^2) / 2
          ∂cond (fairProfileLaw V.sites V.cuts p) ((O).endpointFibre flags known₀ (W)) := by
  intro a
  let μ := cond (fairProfileLaw V.sites V.cuts p) ((O).endpointFibre flags known₀ (W))
  let cost (i : (O).Entry) (b : BoxTerminal V.sites V.cuts) :=
    (physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm b)) -
      physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm ((O).entryTerminal i))))^2
  let ueq := V.retainedSourceEquiv ω s core flags hblank hcore
  let veq := V.retainedSinkEquiv ω s core flags hblank hcore
  obtain ⟨chi,hchi,hE⟩ := affineEnergy_eq_uniform_completion V ω core s axis p
  refine ⟨chi,hchi,?_⟩
  have hb := V.orientationFromSigns_balanced ω core s
  have hg := V.reachesGround ω core (V.orientationFromSigns ω core s)
  have hP := V.physicalAssignment_nonempty ω core s
  let tf (e : V.Arrow ω core (V.orientationFromSigns ω core s)) :=
    match (G).tail e with
    | .inl _ => 0
    | .inr a => ∑ b, (physicalPotential V ω core axis p (.inr b) -
        physicalPotential V ω core axis p (.inr a))^2 * endpointRatio (G) e b
  have h_src : (∑ e, tf e) = ∑ i : (O).Entry, tf (ueq i).val := by
    rw [ueq.sum_comp (fun e => tf e.val)]
    rw [show (∑ e : (G).sourceArrows, tf e.val) = ∑ e ∈ (G).sourceArrows, tf e from
      Finset.sum_attach _ tf]
    symm
    apply Finset.sum_subset (Finset.subset_univ ((G).sourceArrows))
    intro e _ h
    have hn : ¬∃ a, (G).tail e = .inr a := by
      intro hs
      apply h
      unfold DirectedNetwork.sourceArrows
      exact (@Finset.mem_filter _ (fun e => ∃ t, (G).tail e = .inr t)
        (fun _ => Classical.propDecidable _) Finset.univ e).mpr ⟨Finset.mem_univ _,hs⟩
    cases he : (G).tail e with
    | inl x => simp [tf,he]
    | inr a => exact (hn ⟨a,he⟩).elim
  let sinkTerminal (e : (G).SinkArrow) : V.Terminal := e.property.choose
  have h_sink (e : (G).SinkArrow) : (G).head e.val = .inr (sinkTerminal e) := e.property.choose_spec
  have h_sinj : Function.Injective sinkTerminal := by
    intro e f h
    apply Subtype.ext
    apply Subtype.ext
    exact ((V.head_terminal_iff ω core _ (sinkTerminal e) e.val).mp (h_sink e)).trans
      (h.symm ▸ ((V.head_terminal_iff ω core _ (sinkTerminal f) f.val).mp (h_sink f))).symm
  have hphy (i : (O).Entry) : tf (ueq i).val = ∑ b : (O).OutTerminal,
      ((C).graph.supportGraph.connectionValue ((O).compressedSource flags known₀ (W) i).val
        ((O).compressedSink flags known₀ (W) b.val b.property).val) *
        cost i ((O).exitTerminal b.val b.property) := by
    have ht : (G).tail (ueq i).val = .inr (V.retentionTerminalEquiv.symm ((O).entryTerminal i)) :=
      V.labelledPhysicalSource_tail ω s core flags hblank hcore i
    simp only [tf,ht]
    let f b := (physicalPotential V ω core axis p (.inr b) -
      physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm ((O).entryTerminal i))))^2 *
        endpointRatio (G) (ueq i).val b
    change (∑ b, f b) = _
    have hsum : (∑ b, f b) = ∑ e : (G).SinkArrow, f (sinkTerminal e) := by
      let e : (G).SinkArrow ↪ V.Terminal := ⟨sinkTerminal,h_sinj⟩
      rw [show (∑ a : (G).SinkArrow, f (sinkTerminal a)) = ∑ b ∈ Finset.univ.map e, f b from
        (Finset.sum_map Finset.univ e f).symm]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb'
      have hn : endpointRatio (G) (ueq i).val b = 0 := by
        have hz : IsEmpty {P : Completions (G) // ∃ t,
            EndsAt (P.val.next (G).arrowGraph) (ueq i).val t ∧ (G).head t = .inr b} := ⟨fun P => by
          obtain ⟨t,_,ht'⟩ := P.property
          apply hb'
          let q : (G).SinkArrow := ⟨t,b,ht'⟩
          refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _,?_⟩
          exact Sum.inr.inj ((h_sink q).symm.trans ht')⟩
        unfold endpointRatio
        rw [Nat.card_eq_zero.mpr (Or.inl hz), Nat.cast_zero, zero_div]
      simp [f,hn]
    rw [hsum, ← Equiv.sum_comp veq (fun e => f (sinkTerminal e))]
    apply Finset.sum_congr rfl
    intro b _
    have hh : (G).head (veq b).val =
        .inr (V.retentionTerminalEquiv.symm ((O).exitTerminal b.val b.property)) :=
      V.labelledPhysicalSink_head ω s core flags hblank hcore b
    have hterminal := Sum.inr.inj ((h_sink (veq b)).symm.trans hh)
    have hu (e) (he : (G).head e = .inr (V.retentionTerminalEquiv.symm ((O).exitTerminal b.val b.property))) :
        e = (veq b).val := by
      apply Subtype.ext
      exact ((V.head_terminal_iff ω core _ _ e).mp he).trans
        (((V.head_terminal_iff ω core _ _ (veq b).val).mp hh).symm)
    have hr := endpointRatio_eq_connectionValue (G) hg hb hP (ueq i).val (veq b).val
      _ _ ht hh hu
    have hp' : (C).graph.supportGraph.connectionValue
        ((O).compressedSource flags known₀ (W) i).val ((O).compressedSink flags known₀ (W) b.val b.property).val =
        (G).arrowGraph.connectionValue (ueq i).val (veq b).val := V.retainedConnectionValue_is_physical ω s core flags hblank hcore
      ((O).compressedSource flags known₀ (W) i) ((O).compressedSink flags known₀ (W) b.val b.property)
      _ _ ht hh
    unfold f cost
    rw [hterminal,hr]
    rw [connectionValue_classical (G).arrowGraph] at hp'
    exact (mul_comm _ _).trans (congrArg (fun x => x * _) hp'.symm)
  rw [hE]
  change (∑ e, tf e) = _
  rw [h_src]
  have hi (i : (O).Entry) : Integrable ((O).sourceTerminalPayoff (cost i) i) μ := Integrable.of_finite
  have hsum : (∑ i : (O).Entry, tf (ueq i).val) =
      ∫ u, ∑ i : (O).Entry, (O).sourceTerminalPayoff (cost i) i u ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hphy]
    exact ((O).fairFibre_sourceTerminalPayoff flags known₀ (W) p (cost i) i hpos).symm
  rw [hsum]
  apply integral_congr_ae
  have hmem : ∀ᵐ u ∂μ, u ∈ (O).endpointFibre flags known₀ (W) :=
    ae_cond_mem (Set.toFinite _).measurableSet
  filter_upwards [hmem] with u hu
  obtain ⟨obs,sgn⟩ := ((O).mem_compressedFairProfile_iff flags known₀ (W) u).mp hu
  let η := profileEnvironment V.sites u.1
  let su := V.pathSignsOfHalfSigns η u.2
  have hB : V.exposureBoxOrientation η su = (O) :=
    V.exposureBoxOrientation_of_fairProfile ω s flags known₀ u obs sgn
  let g (D : BoxOrientation V.sites V.cuts) :=
    ∑ i : D.Entry, D.sourceTerminalPayoff (fun b =>
      (physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm b)) -
        physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm (D.entryTerminal i))))^2) i u
  change g (O) = _
  rw [← hB, ← oriented_source_energy_eq_half_terminal V η core su p axis]
  let e := V.fairEntryTerminalEquiv η su core
  let f (t : V.Terminal) := (p * V.terminalDisplacement η t axis)^2
  let P := V.IsSource η core (V.orientationFromSigns η core su)
  letI : Fintype (Subtype P) := Fintype.ofFinite _
  change g _ = ∑ t : V.Terminal, if P t then f t else 0
  rw [← Finset.sum_filter, Finset.sum_subtype (p := P) (F := inferInstance)
    (Finset.univ.filter P) (fun t => by simp) f, ← e.sum_comp (fun t => f t.val)]
  apply Finset.sum_congr rfl
  intro i _
  let t := (e i).val
  have ht : V.retentionTerminalEquiv t = (V.exposureBoxOrientation η su).entryTerminal i :=
    V.fairEntryTerminalEquiv_apply η su core i
  change (physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm
    (boxPartner η ((V.exposureBoxOrientation η su).entryTerminal i)))) -
      physicalPotential V ω core axis p (.inr (V.retentionTerminalEquiv.symm
        ((V.exposureBoxOrientation η su).entryTerminal i))))^2 = f t
  rw [← ht,← V.terminalExit_eq_boxPartner,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  unfold f physicalPotential Moments.CutVolume.coordinate Moments.CutVolume.terminalDisplacement
  simp [PiLp.sub_apply, mul_sub, Moments.CutVolume.terminalPosition, realSite, div_eq_mul_inv, mul_comm]

omit ω core s axis p flags hblank hcore in
/-- The normalized root comparison after weighting signed physical
exposures. The exact term is their weighted conditional terminal
energy, and the other terms use the same grounded trial and residual. -/
theorem normalized_fairFibre_trial_comparison {Ω : Type*} [Fintype Ω]
    (field : Ω → Environment d) (cores : Ω → Finset (Site d))
    (signs : ∀ o, V.PathSigns (field o)) (axis : Fin d) (p : ℝ)
    (hp : 0 < p) (weight : Ω → ℝ) (hw : ∀ o, 0 ≤ weight o) (depth : ℕ)
    (mark : Ω → V.sites → Bool)
    (blank : ∀ o x, mark o x = false → field o x.val = Matching.straight d)
    (marked : ∀ o (x : V.sites), x.val ∈ cores o → mark o x = true)
    (hpos : ∀ o, fairProfileLaw V.sites V.cuts p
      ((V.exposureBoxOrientation (field o) (signs o)).endpointFibre
        (mark o) (V.exposureKnown (field o) (cores o))
        (V.exposure_feasible (field o) (signs o) (cores o) (mark o) (blank o))) ≠ 0) :
    let reportOrientation o := V.exposureBoxOrientation (field o) (signs o)
    let orient o := V.orientationFromSigns (field o) (cores o) (signs o)
    let net o := V.directed (field o) (cores o) (orient o)
    let a o := increment V (field o) (cores o) (signs o) axis p
    let fibre o := (reportOrientation o).endpointFibre (mark o) (V.exposureKnown (field o) (cores o))
      (V.exposure_feasible (field o) (signs o) (cores o) (mark o) (blank o))
    let endpoint o := ∫ u, (∑ t : V.Terminal,
        (p * V.terminalDisplacement (profileEnvironment V.sites u.1) t axis)^2) / 2
        ∂cond (fairProfileLaw V.sites V.cuts p) (fibre o)
    |√((∑ o, weight o * endpoint o) / (p * V.sites.card)) -
      √((∑ o, weight o * affineEnergy (net o) (a o) (trial (net o) (a o) depth)) /
        (p * V.sites.card))| ≤
      2 * √((∑ o, weight o * dualEnergy (net o)
        (V.reachesGround (field o) (cores o) (orient o)) (remaining (net o) (a o) depth)) /
        (p * V.sites.card)) := by
  intro reportOrientation orient net a fibre endpoint
  have he (o : Ω) : ∃ chi : V.Interior (field o) (cores o) → ℝ,
      (net o).dirichlet chi = (net o).outFlux (a o) ∧ affineEnergy (net o) (a o) chi = endpoint o :=
    affineEnergy_eq_fairFibre_terminal V (field o) (cores o) (signs o) axis p
      (mark o) (blank o) (marked o) (hpos o)
  choose chi hchi hE using he
  have h := normalized_trial_comparison net weight hw p V.sites.card hp a chi depth
    (fun o => V.orientationFromSigns_balanced (field o) (cores o) (signs o))
    (fun o => V.reachesGround (field o) (cores o) (orient o)) hchi
  simpa only [hE] using h

end CutVolume
end LorentzMirror.Affine
