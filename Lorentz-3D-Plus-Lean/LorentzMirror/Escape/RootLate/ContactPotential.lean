import LorentzMirror.Escape.RootLate.ContactEnergyCharge
import LorentzMirror.Moments.DirectedCutGraph

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [DecidableEq V] (G : ArrowGraph V E)

/-- Extend an occupied-vertex test to all physical vertices of the
refined graph. Isolated vertices have no term in its energy. -/
noncomputable def extendOccupied (u : G.OccupiedSite → ℝ) (v : V) : ℝ :=
  if hv : v ∉ G.emptySites then u ⟨v,hv⟩ else 0

theorem extendOccupied_eq (u : G.OccupiedSite → ℝ) (v : G.OccupiedSite) :
    G.extendOccupied u v.val = u v := dif_pos v.property

private theorem head_not_empty_of_assignment (P : G.DirectedAssignment) {e : E} {v : V}
    (he : G.head e = some v) : v ∉ G.emptySites := by
  have hh : G.head e ≠ none := he.trans_ne (Option.some_ne_none _)
  exact fun hn => hn (P.pair ⟨e,hh⟩).val ((P.atVertex ⟨e,hh⟩).trans he)

theorem grounded_extendOccupied_head (P : G.DirectedAssignment) (u : G.OccupiedSite → ℝ) (e : E) :
    grounded (G.extendOccupied u) (G.head e) = grounded u (G.supportGraph.head e) := by
  cases he : G.head e with
  | none =>
    cases hs : G.supportGraph.head e with
    | none => rfl
    | some z => cases he.symm.trans ((G.support_head_iff e z).mp hs)
  | some v =>
    let z : G.OccupiedSite := ⟨v,G.head_not_empty_of_assignment P he⟩
    rw [(G.support_head_iff e z).mpr he]
    exact G.extendOccupied_eq u z

theorem grounded_extendOccupied_tail (u : G.OccupiedSite → ℝ) (e : E) :
    grounded (G.extendOccupied u) (G.tail e) = grounded u (G.supportGraph.tail e) := by
  cases he : G.tail e with
  | none =>
    cases hs : G.supportGraph.tail e with
    | none => rfl
    | some z => cases he.symm.trans ((G.support_tail_iff e z).mp hs)
  | some v =>
    let z : G.OccupiedSite := ⟨v,fun hn => hn e he⟩
    rw [(G.support_tail_iff e z).mpr he]
    exact G.extendOccupied_eq u z

theorem extendOccupied_energy [Fintype E] (P : G.DirectedAssignment)
    (u : G.OccupiedSite → ℝ) :
    G.edgeEnergy (G.extendOccupied u) = G.supportGraph.edgeEnergy u := by
  unfold edgeEnergy
  exact Finset.sum_congr rfl (fun e _ => by
    rw [G.grounded_extendOccupied_head P u e,G.grounded_extendOccupied_tail u e])

end LorentzMirror.Retention.ArrowGraph

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Moments
open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)

/-- Test a marked cut-volume site using its actual vertex coordinate
in the refined report graph. The path norm lives on occupied vertices. -/
noncomputable def contactMarkedPotential {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}
    (u : (B.physicalContactCompression flags known hW origin width).graph.OccupiedSite → ℝ) :
    V.Interior ω core → ℝ :=
  fun z => (B.physicalContactCompression flags known hW origin width).graph.extendOccupied u (.inl z.val.val)

end LorentzMirror.Retention.BoxOrientation
