import LorentzMirror.Moments.MeanTransferAssembly
import LorentzMirror.Moments.PhysicalOldFamilyMean

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open scoped BigOperators Classical

/-- The physical core-to-old-mean transfer on a good old top.
The three costs are the core fluctuation, old projection routes,
and the change of the complete-line families at their destinations. -/
theorem physicalOldMean_transfer (b n top : ℕ) (hb : 3 ≤ b)
    {old new : Site (n+3) → Prop} (hbase : ∀ x, old x → new x) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b old top x)
    {B : ℕ} [NeZero B] (sites : Finset (Site (n+3))) (ω : Environment (n+3)) (mark : Site (n+3) → Bool)
    (oldCut newCut : PhysicalBond (n+3) → Bool)
    (hcut : ∀ b, oldCut b = true → newCut b = true)
    (X₀ : PhysicalCellMeans (CutVolume.mk sites oldCut) ω mark B (physicalTileFrontier b top old roots top))
    (X₁ : PhysicalCellMeans (CutVolume.mk sites newCut) ω mark B (physicalTileFrontier b top new roots top))
    (origin : X₀.origin = X₁.origin)
    [∀ i, Nonempty (X₀.Lines i)]
    (volume : ∀ z ∈ sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X₁.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top new roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X₁.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top new roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ ((CutVolume.mk sites newCut).completeFacePorts ω (X₁.inside i) v.1).card)
    (O : (CutVolume.mk sites newCut).Orientation ω X₁.core) {h : ℝ} (hh : 0 < h)
    (expand : X₁.Expands h) :
    let s₀ := physicalTileFrontier b top old roots top
    let s₁ := physicalTileFrontier b top new roots top
    let incl : s₀ ⊆ s₁ := physicalTileFrontier_mono_base (by omega : 0 < b) hbase roots top
    let x : s₁ → FullBottom b top roots := fun i => ⟨i.val, by
      have hx := frontier_ancestor (by omega : 0 < b) new roots 0 top
        (by simpa only [Nat.zero_add] using i.property)
      exact hx⟩
    let q := fun i => retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      old roots hgood (x i)
    let D := fun i => (q i).target
    let j : s₀ → s₁ := fun i => ⟨i.val,incl i.property⟩
    let C : ℝ := 64 * ((n+3 : ℕ) : ℝ)^2 * X₁.maxMarks * (X₁.maxMarks + 1 : ℝ)^2 / h^2
    let Q : ℝ := 8 * (X₁.maxMarks : ℝ) + 2 * C
    let V := CutVolume.mk sites newCut
    let _ : Fintype (V.Arrow ω X₁.core O) := V.instFintypeArrow ω X₁.core O
    let _ : Fintype (V.Interior ω X₁.core) := V.instFintypeInterior ω X₁.core
    ∃ cell : V.Interior ω X₁.core → s₁,
      (∀ x, x.val.val ∈ cellSites (X₁.corner (cell x)) B) ∧
      (∀ i, (Finset.univ.filter fun x => cell x = i).card ≤ B^ (n+3)) ∧
      ∀ u weight : V.Interior ω X₁.core → ℝ,
        let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark oldCut newCut hcut X₀.corners X₁.corners
          (X₀.corners_mono_aligned X₁ incl origin) X₀.corners_inside X₁.corners_inside
        let m := pushCellMass cell weight
        let mo := pushCellMass D m
        ((∑ x, weight x * u x) - ∑ i, mo i * X₀.mean u₀ i)^2 ≤
          3 * ((∑ x, (weight x)^2) *
              ((8 * X₁.maxMarks * (X₁.maxMarks + 1 : ℝ) + 2 * C * (X₁.maxMarks + 1)) *
                (V.directed ω X₁.core O).energy u) +
            (2 * (((10 * Q + 20) / K) * (V.directed ω X₁.core O).energy u)) *
              (∑ i, (b : ℝ)^((2*(n+3)+1)*(q i).level) * (m i)^2) +
            (∑ i, (mo i)^2) * (C * (V.directed ω X₁.core O).energy u)) := by
  intro s₀ s₁ incl x q D j C Q V fin finV
  let _ : Fintype (V.Arrow ω X₁.core O) := fin
  let _ : Fintype (V.Interior ω X₁.core) := finV
  obtain ⟨cell, hcell, hcard, hcore⟩ := X₁.coreCellCharges O hh expand
  refine ⟨cell,hcell,hcard,?_⟩
  intro u weight u₀ m mo
  let energy := (V.directed ω X₁.core O).energy u
  have hc := hcore u weight
  have hr := X₁.physicalOldProjection_dual b n top hb hbase roots hgood volume K hK
    shared outer O u hh expand m
  have hl := actualOldFamilyMeans_energy sites ω mark oldCut newCut hcut s₀ s₁ incl X₀ X₁ origin O u hh expand
  have hcEq : 8 * (X₁.maxMarks : ℝ) * (X₁.maxMarks + 1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X₁.maxMarks * (X₁.maxMarks + 1)^3 / h^2 =
        8 * X₁.maxMarks * (X₁.maxMarks + 1 : ℝ) + 2 * C * (X₁.maxMarks + 1) := by
    dsimp only [C]
    ring
  have hrEq : 8 * (X₁.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X₁.maxMarks * (X₁.maxMarks + 1)^2 / h^2 = Q := by
    dsimp only [Q,C]
    ring
  rw [hcEq] at hc
  dsimp only at hr
  rw [hrEq] at hr
  change (∑ i : s₀, (X₀.mean u₀ i - X₁.mean u (j i))^2) ≤ C * energy at hl
  have hl' : (∑ i : s₀, (X₁.mean u (j i) - X₀.mean u₀ i)^2) ≤ C * energy := by
    calc
      _ = ∑ i : s₀, (X₀.mean u₀ i - X₁.mean u (j i))^2 :=
        Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
      _ ≤ _ := hl
  exact oldMean_threeStage_sq cell D weight u (X₁.mean u) (fun i => X₁.mean u (j i)) (X₀.mean u₀)
    hc hr hl'

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
