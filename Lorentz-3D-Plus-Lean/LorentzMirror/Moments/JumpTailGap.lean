import LorentzMirror.Moments.ActualJumpMoments

namespace LorentzMirror.Moments.CutVolume

open scoped Classical
variable {d : ℕ} (V : CutVolume d)

theorem dartSite_sampleDartLabel (a : V.PortAt × Bool) :
    V.dartSite (V.sampleDartLabel a) = a.1.1.val := by
  rcases a with ⟨a,b⟩
  cases b
  · rfl
  · by_cases ha : V.IsTerminated a <;> simp [sampleDartLabel, ha, dartSite]

theorem dartSite_cross_sampleDartLabel (a : V.PortAt × Bool) :
    V.dartSite (V.cross (V.sampleDartLabel a)) = a.1.1.val ∨
      V.dartSite (V.cross (V.sampleDartLabel a)) = a.1.neighbor := by
  rcases a with ⟨a,b⟩
  cases b <;> by_cases ha : V.IsTerminated a <;> simp [sampleDartLabel, ha, cross, dartSite]

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments

open MeasureTheory CutVolume CutVolume.RouteSection LorentzMirror.Retention
open scoped Classical ENNReal unitInterval

variable {d B b : ℕ}

/-- The necessary retention test is on a deterministic list of at
most twice `3^d` level tiles, even when the selected crossing is
terminated by the random cuts. -/
noncomputable def fixedCrossingTiles (sites : Finset (Site d)) (anchor : Site d)
    (width : ℤ) (a : ({x : Site d // x ∈ sites} × Port d) × Bool) : Finset (Site d) :=
  let V : CutVolume d := ⟨sites,fun _ => false⟩
  V.fixedDartNearbyTiles anchor a.1.1.val width ∪
    V.fixedDartNearbyTiles anchor (a.1.1.val + a.1.2.displacement) width

theorem fixedCrossingTiles_card (sites : Finset (Site d)) (anchor : Site d)
    (width : ℤ) (a : ({x : Site d // x ∈ sites} × Port d) × Bool) :
    (fixedCrossingTiles sites anchor width a).card ≤ 2 * 3^d := by
  let V : CutVolume d := ⟨sites,fun _ => false⟩
  unfold fixedCrossingTiles
  exact (Finset.card_union_le _ _).trans ((add_le_add
    (V.fixedDartNearbyTiles_card anchor _ _) (V.fixedDartNearbyTiles_card anchor _ _)).trans_eq (by ring))

/-- Bound the exact gap of the actual jump moment by the bad top,
local retained tests, and the level-tile nonretention probability.
No independence between the neighboring tiles is used. -/
theorem jumpTailGood_gap_le [NeZero B]
    (sites : Finset (Site d)) (p : ℝ) (rate : I) (anchor : Site d) (top n : ℕ)
    (base : MarkedSample sites × CutSample sites → Site d → Prop) (roots : Finset (Site d))
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → cellSites c B ⊆ sites)
    (transverse : Fin d → Fin d) (K M : ℕ)
    (a : ({x : Site d // x ∈ sites} × Port d) × Bool) (ε : ℝ≥0∞) :
    let μ := markedFiniteLaw sites p rate
    let vol := fun z : MarkedSample sites × CutSample sites => sampleVolume sites z.2
    let env := fun z : MarkedSample sites × CutSample sites => extendSample sites (fun i => (z.1 i).2)
    let near := fixedCrossingTiles sites anchor ((B : ℤ) * (b : ℤ)^n) a
    (∀ t ∈ near, μ {z | t ∉ physicalTileFrontier b top (base z) roots (top - n)} ≤ ε) →
    μ {z | ¬ jumpTailGood (vol z) (env z) (sampleMark z.1) anchor B b top n
      (base z) roots (corners z) (inside z) transverse K M ((vol z).sampleDartLabel a)} ≤
    μ {z | ¬ ∀ t ∈ roots, physicalTileGood b (base z) top t} +
      μ {z | ¬ ((∀ t ∈ physicalTileFrontier b top (base z) roots top,
        tileLower anchor B t ∈ corners z) ∧
        JumpLocalTests (vol z) (env z) (sampleMark z.1) anchor B (corners z)
          (inside z) transverse K M)} + (2 * 3^d : ℕ) * ε := by
  intro μ vol env near htail
  let badTop := {z | ¬ ∀ t ∈ roots, physicalTileGood b (base z) top t}
  let badLocal := {z | ¬ ((∀ t ∈ physicalTileFrontier b top (base z) roots top,
      tileLower anchor B t ∈ corners z) ∧
    JumpLocalTests (vol z) (env z) (sampleMark z.1) anchor B (corners z)
      (inside z) transverse K M)}
  let badTile (t : Site d) := {z | t ∉ physicalTileFrontier b top (base z) roots (top - n)}
  let badNear := ⋃ t ∈ near, badTile t
  have hnear : μ badNear ≤ (2 * 3^d : ℕ) * ε := calc
    _ ≤ ∑ t ∈ near, μ (badTile t) := measure_biUnion_finset_le near badTile
    _ ≤ ∑ _ ∈ near, ε := Finset.sum_le_sum fun t ht => htail t ht
    _ = (near.card : ℝ≥0∞) * ε := by simp
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast fixedCrossingTiles_card sites anchor _ a) _
  have hsub : {z | ¬ jumpTailGood (vol z) (env z) (sampleMark z.1) anchor B b top n
      (base z) roots (corners z) (inside z) transverse K M ((vol z).sampleDartLabel a)} ⊆
        (badTop ∪ badLocal) ∪ badNear := by
    intro z hz
    by_contra hn
    have hnt : z ∉ badTop := fun h => hn (Or.inl (Or.inl h))
    have hnl : z ∉ badLocal := fun h => hn (Or.inl (Or.inr h))
    obtain ⟨hbottom, hlocal⟩ := not_not.mp hnl
    refine hz ⟨not_not.mp hnt, hbottom, hlocal, ?_⟩
    intro dart hd t ht
    have hfix : t ∈ near := by
      have hsite : (vol z).dartSite dart = a.1.1.val ∨ (vol z).dartSite dart = a.1.1.val + a.1.2.displacement := by
        rcases Finset.mem_insert.mp hd with h | h
        · rw [h]
          exact Or.inl ((vol z).dartSite_sampleDartLabel a)
        · rw [Finset.mem_singleton.mp h]
          exact (vol z).dartSite_cross_sampleDartLabel a
      rcases hsite with h | h
      · rw [h] at ht
        exact Finset.mem_union_left _ ht
      · rw [h] at ht
        exact Finset.mem_union_right _ ht
    by_contra hnr
    exact hn (Or.inr (Set.mem_iUnion₂.mpr ⟨t, hfix, hnr⟩))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) hnear))

end LorentzMirror.Moments
