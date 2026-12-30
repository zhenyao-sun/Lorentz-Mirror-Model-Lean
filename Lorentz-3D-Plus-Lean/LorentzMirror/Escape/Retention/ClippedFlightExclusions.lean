import LorentzMirror.Escape.Retention.ClippedUnionExterior
import LorentzMirror.Escape.Retention.ProbeLineExclusions

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical

variable {I : Type*} {d : ℕ} {width : I → Fin d → ℕ}

/-- Physical positions of one of the mono-directional fragments of
a clipped fresh flight, truncated at the time cutoff. -/
noncomputable def flightPositions (lower : I → Site d) (positive : I → Fin d → Bool)
    (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool)
    {N : ℕ} (hN : N ≤ width j i) : Fin N ↪ Site d where
  toFun k := clippedSite (lower j) (positive j)
    (flightState j i x sign ⟨k.val,k.isLt.trans_le hN⟩).1.2
  inj' a b h := by
    have hx := clippedSite_injective (lower j) (positive j) h
    have hstate : flightState j i x sign ⟨a.val,a.isLt.trans_le hN⟩ =
        flightState j i x sign ⟨b.val,b.isLt.trans_le hN⟩ :=
      Prod.ext (congrArg (fun t => (⟨j,t⟩ : Σ j, ClippedGrid (width j))) hx) rfl
    exact Fin.ext (congrArg (fun t : Fin (width j i) => t.val) (flightState_injective j i x sign hstate))

theorem flightPositions_on_row (lower : I → Site d) (positive : I → Fin d → Bool)
    (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool)
    {N : ℕ} (hN : N ≤ width j i) (k : Fin N) :
    (ProbeLine.mk i (clippedSite (lower j) (positive j) x)).Contains
      (flightPositions lower positive j i x sign hN k) := by
  intro u hu
  simp [flightPositions,clippedSite,flightState,Function.update_of_ne hu]

/-- Each listed transverse line can exclude at most one decision
in an actual clipped row fragment, independently of its orientation. -/
theorem flightPositions_forbidden_count (lower : I → Site d) (positive : I → Fin d → Bool)
    (j : I) (i : Fin d) (x : ClippedGrid (width j)) (sign : Bool)
    {N : ℕ} (hN : N ≤ width j i) (listed : Finset (ProbeLine d)) :
    (Finset.univ.filter (fun k => ∃ v ∈ listed, i ≠ v.axis ∧
      v.Contains (flightPositions lower positive j i x sign hN k))).card ≤ listed.card :=
  probeFragment_forbidden_count (ProbeLine.mk i (clippedSite (lower j) (positive j) x))
    (flightPositions lower positive j i x sign hN)
    (flightPositions_on_row lower positive j i x sign hN) listed

end LorentzMirror.Retention.ClippedUnionExterior
