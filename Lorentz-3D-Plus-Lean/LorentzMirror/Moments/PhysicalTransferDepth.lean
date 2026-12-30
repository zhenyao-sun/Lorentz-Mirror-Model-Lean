import LorentzMirror.Moments.PhysicalOldMeanTransfer
import LorentzMirror.Moments.ProjectionDepthBudget

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans
open LorentzMirror.Retention
open scoped Classical BigOperators

/-- The actual old mean transfer at unit load. Both the routed cost and
the projected mass multiplicity use the same original pre-cut depth
observable. -/
theorem physicalOldMean_transfer_depth (b n top : ℕ) (hb : 3 ≤ b)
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
    let C : ℝ := 64 * ((n+3 : ℕ) : ℝ)^2 * X₁.maxMarks * (X₁.maxMarks + 1 : ℝ)^2 / h^2
    let Q : ℝ := 8 * (X₁.maxMarks : ℝ) + 2 * C
    let V := CutVolume.mk sites newCut
    let _ : Fintype (V.Arrow ω X₁.core O) := V.instFintypeArrow ω X₁.core O
    let _ : Fintype (V.Interior ω X₁.core) := V.instFintypeInterior ω X₁.core
    ∃ cell : V.Interior ω X₁.core → s₁,
      (∀ i : s₁, (Finset.univ.filter fun y => cell y = i).card ≤ B^(n+3)) ∧
      (∀ i : s₁, pushCellMass cell (fun _ => 1) i ≤ (B : ℝ)^(n+3)) ∧
      ∀ u : V.Interior ω X₁.core → ℝ,
        let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark oldCut newCut hcut X₀.corners X₁.corners
          (X₀.corners_mono_aligned X₁ incl origin) X₀.corners_inside X₁.corners_inside
        let m := pushCellMass cell (fun _ => 1)
        let mo := pushCellMass D m
        ((∑ x, u x) - ∑ i, mo i * X₀.mean u₀ i)^2 ≤
          (3 * ((sites.card : ℝ) *
              (8 * X₁.maxMarks * (X₁.maxMarks + 1 : ℝ) + 2 * C * (X₁.maxMarks + 1)) +
            (2 * ((10 * Q + 20) / K) + 2 * C) * ((B : ℝ)^(n+3))^2 *
              projectionDepthTotal (top := top) (roots := roots) (show 0 < b by omega)
                (show 3 ≤ b^(n+3) from hb.trans (by
                  simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
                old ((b : ℝ)^(2*(n+3)+1)))) * (V.directed ω X₁.core O).energy u := by
  intro s₀ s₁ incl x q D C Q V fin finV
  let _ : Fintype (V.Arrow ω X₁.core O) := fin
  let _ : Fintype (V.Interior ω X₁.core) := finV
  obtain ⟨cell, _, hcell, htrans⟩ := physicalOldMean_transfer b n top hb hbase roots hgood sites ω mark
    oldCut newCut hcut X₀ X₁ origin volume K hK shared outer O hh expand
  let m := pushCellMass cell (fun _ => 1)
  let mc := (B : ℝ)^(n+3)
  have hm (i : s₁) : m i = (Finset.univ.filter (fun y => cell y = i)).card := by
    simp only [m, pushCellMass]
    have hf := Finset.sum_filter (s := Finset.univ) (fun y => cell y = i) (fun _ => (1 : ℝ))
    refine Eq.trans ?_ (hf.symm.trans (by simp))
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : cell y = i <;> simp [hy]
  have hm₀ (i : s₁) : 0 ≤ m i := by rw [hm]; positivity
  have hmB (i : s₁) : m i ≤ mc := by
    rw [hm]
    dsimp only [mc]
    exact_mod_cast hcell i
  refine ⟨cell,hcell,hmB,?_⟩
  intro u u₀ transferMass mo
  let energy := (V.directed ω X₁.core O).energy u
  let W (i : s₁) := (b : ℝ)^((2*(n+3)+1)*(q i).level)
  let start : s₁ ↪ FullBottom b top roots :=
    ⟨x, fun i k he => Subtype.ext (congrArg (fun y : FullBottom b top roots => y.val) he)⟩
  have hcard : (Fintype.card (V.Interior ω X₁.core) : ℝ) ≤ sites.card := by
    have hn := Fintype.card_le_of_injective (fun y : V.Interior ω X₁.core => y.val)
      Subtype.val_injective
    rw [Fintype.card_coe] at hn
    exact_mod_cast hn
  have hW (i : s₁) : 0 ≤ W i := by dsimp [W]; positivity
  have hroute : (∑ i : s₁, W i * (m i)^2) ≤ mc^2 * ∑ i : s₁, W i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm (mc^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm₀ i) (hmB i) 2) (hW i)
  have hmo : (∑ i : s₀, (mo i)^2) ≤ 2 * ∑ i : s₁, W i * (m i)^2 :=
    retainedProjection_mass_sq_le_of_embedding (by omega : 2 ≤ b) start
      (retainedProjection (by omega : 0 < b) (hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
        old roots hgood) m
  let T := projectionDepthTotal (top := top) (roots := roots) (show 0 < b by omega)
    (show 3 ≤ b^(n+3) from hb.trans (by
      simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
    old ((b : ℝ)^(2*(n+3)+1))
  have hgeom (i : s₁) : W i = ((b : ℝ)^(2*(n+3)+1))^
      (sampledProjectionDepth (show 0 < b by omega)
        (show 3 ≤ b^(n+3) from hb.trans (by
          simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
        old (start i)) := by
    rw [sampledProjectionDepth, dite_eq_left hgood, ← pow_mul]
    rfl
  have hT : (∑ i : s₁, W i) ≤ T := by
    letI := fullBottomFintype (top := top) (by omega : 0 < b) roots
    let weight (i : FullBottom b top roots) := ((b : ℝ)^(2*(n+3)+1))^
      sampledProjectionDepth (by omega : 0 < b) (hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega))) old i
    calc
      (∑ i : s₁, W i) = ∑ i : s₁, weight (start i) := Finset.sum_congr rfl (fun i _ => hgeom i)
      _ = ∑ i ∈ (Finset.univ : Finset s₁).map start, weight i :=
        (Finset.sum_map Finset.univ start weight).symm
      _ ≤ T := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
        dsimp [weight]
        positivity)
  have hroute' := hroute.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg mc))
  have hmo' := hmo.trans (mul_le_mul_of_nonneg_left hroute' (by norm_num : (0 : ℝ) ≤ 2))
  have he : 0 ≤ energy := (V.directed ω X₁.core O).energy_nonneg u
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcore : 0 ≤ (8 * (X₁.maxMarks : ℝ) * (X₁.maxMarks + 1 : ℝ) + 2 * C * (X₁.maxMarks + 1)) := by positivity
  have hphys := htrans u (fun _ => 1)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hphys
  refine hphys.trans ?_
  have hh₀ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hcore he)
  have hh₁ := mul_le_mul_of_nonneg_left hroute'
    (show 0 ≤ 2 * (((10 * Q + 20) / K) * energy) by positivity)
  have hh₂ := mul_le_mul_of_nonneg_right hmo' (mul_nonneg hC he)
  have hfinal := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hh₀ hh₁) hh₂) (by norm_num : (0 : ℝ) ≤ 3)
  exact hfinal.trans_eq (by change _ = _ * energy; dsimp [T,mc]; ring)

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
