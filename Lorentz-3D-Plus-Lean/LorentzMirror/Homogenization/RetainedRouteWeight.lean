import LorentzMirror.Homogenization.RouteLoads
import LorentzMirror.Moments.IntervalCongestion

open scoped BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume

variable {d B : ℕ} (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)

local notation "core" => CutVolume.retainedCore V ω mark corners hcell

/-- An actual family of complete-line intervals in disjoint retained cells
charges the cut energy once, with the squared route loads as its second
factor. The endpoints are the physical first-stop labelled jumps on each
interval, including on intervals interrupted by cuts. -/
theorem retainedRouteWeight_sq_le {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B)
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (N : F → ℕ) (idx : F → ℕ → Fin B)
    (h : ∀ i, CutVolume.MarkedInterval (corner := corner i) ω mark (line i) (N i) (idx i))
    (starts : Function.Injective (fun i => (corner i, line i, idx i 0)))
    (ends : Function.Injective (fun i => (corner i, line i, idx i (N i + 1))))
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) (load : F → ℝ) :
    let e := fun i => V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i)
      (idx i 0) true (h i).first_mark
    let f := fun i => V.lineMarkJump ω mark corners hcell (mem i) (line i) (complete i)
      (idx i (N i + 1)) false (h i).last_mark
    (∑ i, load i * |DirectedNetwork.zeroExtend u (V.activeTail ω core (e i)) -
      DirectedNetwork.zeroExtend u (V.activeTail ω core (f i))|) ^ 2 ≤
      4 * (V.directed ω core O).energy u * ∑ i, (load i) ^ 2 := by
  classical
  intro e f
  let drop (i : F) := DirectedNetwork.zeroExtend u (V.activeTail ω core (e i)) -
    DirectedNetwork.zeroExtend u (V.activeTail ω core (f i))
  have henergy : (∑ i, (drop i) ^ 2) ≤ 4 * (V.directed ω core O).energy u :=
    V.retainedIntervals_comparison_sum ω mark corners hcell corner mem
      disjoint line complete N idx h starts ends O u
  have hload := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ load (fun i => |drop i|)
  simp_rw [sq_abs] at hload
  change (∑ i, load i * |drop i|) ^ 2 ≤ _
  exact hload.trans ((mul_le_mul_of_nonneg_left henergy
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (mul_comm _ _))

end LorentzMirror.Homogenization
