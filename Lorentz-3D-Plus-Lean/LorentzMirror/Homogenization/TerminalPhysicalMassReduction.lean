import LorentzMirror.Homogenization.TerminalMassErrors
import LorentzMirror.Homogenization.TerminalAnchorAverage
import LorentzMirror.Homogenization.RareRoot.GraphSources

open MeasureTheory Set Filter
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention

noncomputable section
variable {d b : ℕ} [NeZero b]

/-- The original physical sink-minus-source summand at one cut.
The test and prescribed phase are read at the same physical bond
for its two distinctly labelled terminal halves. -/
def rootedTerminalMassSlot (rank : State d → ℕ) (a : State d)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (u : State d → RootedSignedSample b d → ℂ) (s : RootedSignedSample b d) : ℂ :=
  if sampleCut s.1 (physicalBond a) = true then
    φ (physicalBond a) •
      ((if rootedOutgoingCutSource rank a s then -u a s else f (physicalBond a)) +
       (if rootedOutgoingCutSource rank (reverseState a) s then -u (reverseState a) s else f (physicalBond a)))
  else 0

/-- The double-source term after the exact sign and exit replacements,
before replacing the two harmonic means by an anchor average. -/
def rootedDoubleSourceMassSlot (rank : State d → ℕ) (a : State d)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (u : State d → RootedSignedSample b d → ℂ) (s : RootedSignedSample b d) : ℂ :=
  if rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank then
    (2 * φ (physicalBond a)) •
      (f (physicalBond a) - u a s + (f (physicalBond a) - u (reverseState a) s))
  else 0

/-- The exact graph-conditioned true-exit prediction differences at
the source halves of one cut. -/
def rootedSourcePredictionSlot (rank : State d → ℕ) (a : State d)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (u : State d → RootedSignedSample b d → ℂ) (s : RootedSignedSample b d) : ℂ :=
  let gap (q : State d) := rootedAssignedPayoff (f ∘ physicalBond) q s - u q s
  φ (physicalBond a) •
    ((if rootedOutgoingCutSource rank a s then gap a else 0) +
      (if rootedOutgoingCutSource rank (reverseState a) s then gap (reverseState a) else 0))

/-- The four original-law sign and prediction errors give the exact
terminal reduction on each labelled physical bond. This holds also
on cuts whose two halves belong to a single stopped piece. -/
theorem rootedTerminalMassSlot_reduction_ae (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (φ : PhysicalBond d → ℝ) (f : PhysicalBond d → ℂ)
    (u : State d → RootedSignedSample b d → ℂ) :
    ∀ᵐ s ∂rootedSignedLaw b d p rate,
      rootedTerminalMassSlot rank a φ f u s - rootedDoubleSourceMassSlot rank a φ f u s =
        sinkSourceSignResidual rank a (φ (physicalBond a) • f (physicalBond a))
          (rootedDoubleSourceProjection s) +
        originalTerminalSignResidual rank a (fun r => φ (physicalBond a) • f r)
          (rootedDoubleSourceProjection s) +
        rootedSourcePredictionSlot rank a φ f u s -
        (if rootedDoubleSourceProjection s ∈ doubleSourceEvent a rank then
          (2 : ℝ) • rootedSourcePredictionSlot rank a φ f u s else 0) := by
  filter_upwards [(rootedDoubleSourceProjection_preserves (b := b) p rate).quasiMeasurePreserving.ae
      (doubleSource_has_readouts_ae p rate hpos a),
    rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex] with s hs hD
  by_cases hc : sampleCut s.1 (physicalBond a) = true
  · have hcut : (rootedDoubleSourceProjection s).1.2 (physicalBond a) = true := hc
    obtain ⟨n,m,c,e,hc₁,hc₂⟩ := hs hcut
    have hcX : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1)) a = some (n,c) := hc₁
    have heX : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1)) (reverseState a) =
        some (m,e) := hc₂
    have hleft := rootedOutgoingCutSource_iff_terminalForward rank hr s boxes hex heX
    have hcr : terminalReadout (sampleMatching s.1) (infiniteKept (sampleCut s.1))
        (reverseState (reverseState a)) = some (n,c) := by rw [reverseState_reverseState]; exact hcX
    have hright := rootedOutgoingCutSource_iff_terminalForward rank hr s boxes hex hcr
    have hY₁ : rootedAssignedPayoff (f ∘ physicalBond) a s = f (physicalBond e) := by
      unfold rootedAssignedPayoff
      rw [heX]
      rfl
    have hY₂ : rootedAssignedPayoff (f ∘ physicalBond) (reverseState a) s = f (physicalBond c) := by
      unfold rootedAssignedPayoff
      rw [reverseState_reverseState,hcX]
      rfl
    have he₁ : frozenExitLabel a (rootedDoubleSourceProjection s).1 = c := by
      unfold frozenExitLabel
      rw [hc₁]
      rfl
    have he₂ : frozenExitLabel (reverseState a) (rootedDoubleSourceProjection s).1 = e := by
      unfold frozenExitLabel
      rw [hc₂]
      rfl
    rw [sinkSourceSignResidual_eq_of_readouts rank hr a _ _ hcut hc₁ hc₂]
    unfold rootedTerminalMassSlot rootedDoubleSourceMassSlot rootedSourcePredictionSlot
      originalTerminalSignResidual trueExitDoubleSourceResidual
    simp only [hc,hcut,ite_true,he₁,he₂,hY₁,hY₂,hD,hleft,hright,
      Set.indicator_apply,Set.mem_inter_iff,Set.mem_setOf_eq]
    change _ = _
    cases hl : sharedPathForward rank s.2 a e <;>
      cases hh : sharedPathForward rank s.2 (reverseState a) c <;>
      simp [rootedDoubleSourceProjection,hl,hh,Algebra.smul_def] <;> ring
  · have hcut : ¬ (rootedDoubleSourceProjection s).1.2 (physicalBond a) = true := hc
    have hn : ¬ rootedOutgoingCutSource rank a s := fun h => hc h.1
    have hnr : ¬ rootedOutgoingCutSource rank (reverseState a) s :=
      fun h => hc (by simpa only [physicalBond_reverseState] using h.1)
    have hd : rootedDoubleSourceProjection s ∉ doubleSourceEvent a rank := fun h => hn ((hD.mp h).1)
    simp [rootedTerminalMassSlot,rootedDoubleSourceMassSlot,rootedSourcePredictionSlot,
      sinkSourceSignResidual,originalTerminalSignResidual,flipDoubleSourceBits,hc,hcut,hn,hnr,hd]

end
end LorentzMirror.Homogenization
