import LorentzMirror.Affine.ExteriorTreePath

open MeasureTheory ProbabilityTheory Set

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {erased : Finset (Site d)}

theorem ErasedRoute.congr {ω η : Environment d}
    (hout : ∀ x ∈ V.sites, x ∉ erased → ω x = η x) (a b : V.PortAt) :
    ErasedRoute V ω erased a b ↔ ErasedRoute V η erased a b := by
  unfold ErasedRoute Affine.CutVolume.ErasedLink
  rw [erasedAlternating_congr V ω η erased hout]

/-- Unlike a selector based solely on site labels, this excludes the
registered tree ports. It therefore cannot report an internal tree edge
as an exterior self-connection. -/
noncomputable def danglingPairs (V : CutVolume d) (ω : Environment d) (erased : Finset (Site d))
    (registered : V.PortAt → Prop) (allowed : V.PortAt → V.PortAt → Prop) :
    Finset (V.PortAt × V.PortAt) := by
  classical
  exact Finset.univ.filter fun xy =>
    ¬registered xy.1 ∧ ¬registered xy.2 ∧ allowed xy.1 xy.2 ∧ ErasedRoute V ω erased xy.1 xy.2

theorem mem_danglingPairs {ω : Environment d} {registered : V.PortAt → Prop}
    {allowed : V.PortAt → V.PortAt → Prop} {xy : V.PortAt × V.PortAt} :
    xy ∈ danglingPairs V ω erased registered allowed ↔
      ¬registered xy.1 ∧ ¬registered xy.2 ∧ allowed xy.1 xy.2 ∧ ErasedRoute V ω erased xy.1 xy.2 := by
  simp [danglingPairs]

noncomputable def selectedDangling (V : CutVolume d) (ω : Environment d) (erased : Finset (Site d))
    (registered : V.PortAt → Prop) (allowed : V.PortAt → V.PortAt → Prop) :
    Option (V.PortAt × V.PortAt) :=
  selectPair (danglingPairs V ω erased registered allowed)

theorem selectedDangling_sound {ω : Environment d} {registered : V.PortAt → Prop}
    {allowed : V.PortAt → V.PortAt → Prop} {xy : V.PortAt × V.PortAt}
    (h : selectedDangling V ω erased registered allowed = some xy) :
    ¬registered xy.1 ∧ ¬registered xy.2 ∧ allowed xy.1 xy.2 ∧ ErasedRoute V ω erased xy.1 xy.2 := by
  unfold selectedDangling selectPair at h
  split at h
  · rename_i hh
    exact mem_danglingPairs.mp (Option.some.inj h ▸ hh.choose_spec)
  · contradiction

theorem selectedDangling_congr {ω η : Environment d}
    (hout : ∀ x ∈ V.sites, x ∉ erased → ω x = η x)
    (registered : V.PortAt → Prop) (allowed : V.PortAt → V.PortAt → Prop) :
    selectedDangling V ω erased registered allowed = selectedDangling V η erased registered allowed := by
  apply congrArg selectPair
  ext xy
  simp only [mem_danglingPairs, ErasedRoute.congr hout]

/-- The exterior report determines the selector and, when the selected
ports are joined by an actual registered tree walk, supplies a
distinct-site circuit with a concrete path-length bound. -/
theorem selectedDangling_circuit {ω : Environment d} {registered : V.PortAt → Prop}
    {allowed : V.PortAt → V.PortAt → Prop} {x y : V.PortAt}
    (h : selectedDangling V ω erased registered allowed = some (x, y))
    (w : (interiorGraph V ω erased registered).Walk x.1 y.1) :
    ∃ n ≤ w.length + 1, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
      (C.sites i, C.leave i) = y := by
  obtain ⟨hx, hy, _, hr⟩ := selectedDangling_sound h
  exact circuit_of_tree_walk w hx hy (hr.reverse V)

end LorentzMirror.Affine.Raw
