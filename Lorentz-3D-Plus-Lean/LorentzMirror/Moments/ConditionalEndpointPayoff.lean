import LorentzMirror.Escape.Retention.CompressedPhysicalExitLaw
import LorentzMirror.Homogenization.RootedEnergy

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open LorentzMirror.Homogenization
open scoped Classical ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : region → Bool)
  (known : region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  (a : B.Entry) (b : B.Out) (hb : physicalBond b.val ∉ keptBonds region cuts)

/-- The actual fair exposure's conditional endpoint payoff is the
finite exit Green entry times the physical endpoint power. -/
theorem fairPhysicalExit_endpointPower (p r : ℝ)
    (x y : (B.physicalCompression flags known hW).graph.OccupiedSite)
    (hx : (B.physicalCompression flags known hW).graph.head
      (B.compressedSource flags known hW a).val = some x.val)
    (hy : (B.physicalCompression flags known hW).graph.tail
      (B.compressedSink flags known hW b hb).val = some y.val)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0) :
    let H := (B.physicalCompression flags known hW).graph.supportGraph
    let E : Set (FairProfile region cuts) := {u | B.ObservedProfile flags known u.1 ∧
      B.SignsAgree u ∧
      boxPartner (profileEnvironment region u.1) (B.entryTerminal a) = B.exitTerminal b hb}
    let F := (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))
    let q := ‖bondMidpoint b.val - bondMidpoint (B.entryTerminal a).val.val‖^r
    (∫ u, E.indicator (fun _ => q) u ∂ProbabilityTheory.cond (fairProfileLaw region cuts p) F) =
      (((exitLaplacian (fun v (c : H.ExitArrow v) => H.head c.val)).map
        (Int.castRingHom ℝ))⁻¹ x y) * q := by
  intro H E F q
  rw [integral_indicator (E.toFinite.measurableSet), setIntegral_const, smul_eq_mul]
  congr 1
  exact B.fairPhysicalExit_toReal flags known hW a b hb p x y hx hy hpos

end LorentzMirror.Retention.BoxOrientation
