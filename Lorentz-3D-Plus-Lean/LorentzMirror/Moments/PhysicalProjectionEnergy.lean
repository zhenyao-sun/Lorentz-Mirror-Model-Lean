import LorentzMirror.Moments.PhysicalExteriorFaces

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped BigOperators Classical
variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark B real)

/-- The common retained cell graph charges interior physical faces
and exterior physical faces of either sign. All three families use
the same physical jump energy. -/
theorem physicalProjection_comparison_charge (b top : ℕ) (roots : Finset (Site d))
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) →
      K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (u : V.Interior ω X.core → ℝ) {C₀ : ℝ}
    (budget : V.FaceJumpBudget ω mark X.corners X.corners_inside u C₀) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let v := projectionZeroExtend (X.mean u)
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    (∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2) ≤
      ((10 * Q + 20) / K) * C₀ := by
  classical
  intro M v Q
  let s := projectionGroundSites b top roots real
  let a (e : M.Edge) := (gridEdgePositive (s := s) e).2
  let x (e : M.Edge) := (gridEdgePositive (s := s) e).1
  let y (e : M.Edge) := GridLink.head (x e,(a e,true))
  let E := C₀
  let I := {e : M.Edge // x e ∈ real ∧ y e ∈ real}
  let P := {e : M.Edge // x e ∈ real ∧ y e ∉ real}
  let N := {e : M.Edge // x e ∉ real ∧ y e ∈ real}
  let lo (f : I) : real := ⟨x f.val,f.property.1⟩
  let hi (f : I) : real := ⟨y f.val,f.property.2⟩
  let pos (f : P) : real := ⟨x f.val,f.property.1⟩
  let neg (f : N) : real := ⟨y f.val,f.property.2⟩
  have uniq (e f : M.Edge) (ha : a e = a f) (hx : x e = x f) : e = f :=
    gridEdgePositive_injective s (Prod.ext hx ha)
  have epos (e : M.Edge) : x e ∈ s ∧ y e ∈ s := by
    rcases gridEdgePositive_ends (s := s) e with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · change (M.tail e).val = x e at hx
      change (M.head e).val = y e at hy
      exact ⟨hx ▸ (M.tail e).property, hy ▸ (M.head e).property⟩
    · change (M.head e).val = x e at hx
      change (M.tail e).val = y e at hy
      exact ⟨hx ▸ (M.head e).property, hy ▸ (M.tail e).property⟩
  have hneg (e : M.Edge) : GridLink.head (y e,(a e,false)) = x e := by
    change x e + Port.displacement (a e,true) + Port.displacement (a e,false) = x e
    rw [show Port.displacement (a e,false) = -Port.displacement (a e,true) from
      Port.displacement_opposite (a e,true), add_neg_cancel_right]
  have hiBound := X.interiorFaceMeans_charge lo hi (fun f => a f.val)
    (fun f => scaledCellCorner_positive_neighbor X.origin B (x f.val) (a f.val))
    (fun f g he => Subtype.ext (uniq _ _ (congrArg (fun t : real × Fin d => t.2) he)
      (congrArg (fun z : real × Fin d => z.1.val) he))) K hK
    (fun f => shared (lo f) (hi f) (a f.val) rfl) u budget hh expand
  have hpout (f : P) : (tileParent b)^[top] (y f.val) ∉ roots :=
    projectionGround_exterior_root (epos f.val).2 f.property.2
  have hnout (f : N) : (tileParent b)^[top] (x f.val) ∉ roots :=
    projectionGround_exterior_root (epos f.val).1 f.property.1
  have hpBound := X.exteriorFaceMeans_charge pos (fun f => a f.val) true
    (fun f g he => Subtype.ext (uniq _ _ (congrArg (fun t : real × Fin d => t.2) he)
      (congrArg (fun z : real × Fin d => z.1.val) he)))
    (fun f L k hk => by
      have hout : (tileParent b)^[top] (GridLink.head ((pos f).val,(L.val.axis,true))) ∉ roots := by
        rw [L.property]; exact hpout f
      exact scaledExteriorFace_terminates V X.origin b top roots volume _ L.val k true _ hk hout)
    K hK (fun f => outer (pos f) (a f.val,true) (hpout f)) u budget hh expand
  have hnUniq : Function.Injective (fun f : N => (neg f, a f.val)) := by
    intro f g he
    have ha : a f.val = a g.val := congrArg (fun t : real × Fin d => t.2) he
    have hy : y f.val = y g.val := congrArg (fun z : real × Fin d => z.1.val) he
    have hx : x f.val = x g.val := by rw [← hneg f.val, ← hneg g.val, ha, hy]
    exact Subtype.ext (uniq _ _ ha hx)
  have hnBound := X.exteriorFaceMeans_charge neg (fun f => a f.val) false hnUniq
    (fun f L k hk => by
      have hout : (tileParent b)^[top] (GridLink.head ((neg f).val,(L.val.axis,false))) ∉ roots := by
        rw [L.property, hneg]; exact hnout f
      exact scaledExteriorFace_terminates V X.origin b top roots volume _ L.val k false _ hk hout)
    K hK (fun f => outer (neg f) (a f.val,false) (by rw [hneg]; exact hnout f)) u budget hh expand
  have hdrop (e : M.Edge) : (v (M.tail e).val - v (M.head e).val)^2 = (v (x e) - v (y e))^2 := by
    rcases gridEdgePositive_ends (s := s) e with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]
    · rw [ht, hh, sub_sq_comm]
  have hsum : (∑ e : M.Edge, (v (x e) - v (y e))^2) =
      (∑ f : I, (X.mean u (lo f) - X.mean u (hi f))^2) +
      (∑ f : P, (X.mean u (pos f))^2) + (∑ f : N, (X.mean u (neg f))^2) := by
    let D (e : M.Edge) := (v (x e) - v (y e))^2
    have hs (test : M.Edge → Prop) [DecidablePred test] :
        (∑ e, if test e then D e else 0) = ∑ e : {e // test e}, D e.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun e => Finset.mem_filter_univ e) D
    calc
      _ = (∑ e, if x e ∈ real ∧ y e ∈ real then D e else 0) +
          (∑ e, if x e ∈ real ∧ y e ∉ real then D e else 0) +
          (∑ e, if x e ∉ real ∧ y e ∈ real then D e else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hx : x e ∈ real <;> by_cases hy : y e ∈ real <;>
          simp [hx, hy, D, v, projectionZeroExtend]
      _ = _ := by
        rw [hs, hs, hs]
        congr 1
        · congr 1
          · apply Finset.sum_congr rfl
            intro f _
            simp [D, v, projectionZeroExtend, f.property.1, f.property.2, lo, hi]
          · apply Finset.sum_congr rfl
            intro f _
            simp [D, v, projectionZeroExtend, f.property.1, f.property.2, pos]
        · apply Finset.sum_congr rfl
          intro f _
          simp [D, v, projectionZeroExtend, f.property.1, f.property.2, neg]
  simp only [hdrop, hsum]
  calc
    _ ≤ (3 / K) * (2 * Q + 4) * E + (2 / K) * (Q + 2) * E + (2 / K) * (Q + 2) * E :=
      add_le_add (add_le_add hiBound hpBound) hnBound
    _ = _ := by change _ = ((10 * Q + 20) / K) * E; ring

/-- The same comparison using the full physical jump energy. -/
theorem physicalProjection_comparison_energy (b top : ℕ) (roots : Finset (Site d))
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) →
      K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {h : ℝ} (hh : 0 < h)
    (expand : X.Expands h) :
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let v := projectionZeroExtend (X.mean u)
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * (d : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    (∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2) ≤
      ((10 * Q + 20) / K) * (V.directed ω X.core O).energy u := by
  exact X.physicalProjection_comparison_charge b top roots volume K hK shared outer u (V.totalFaceJumpBudget ω mark X.corners X.corners_inside O u)
    hh expand

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
