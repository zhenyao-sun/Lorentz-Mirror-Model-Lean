import LorentzMirror.Moments.JumpTailGap
import LorentzMirror.Moments.ProjectionDepthBudget
import LorentzMirror.Moments.OldProjectionRoute
import LorentzMirror.Escape.Retention.WitnessRetentionTail

namespace LorentzMirror.Moments
open CutVolume CutVolume.RouteSection LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal unitInterval
variable {d b top : ℕ}

/-- Frontier membership checks the chain below the root. -/
theorem mem_physicalTileFrontier_chain (hb : 0 < b) (base : Site d → Prop)
    (roots : Finset (Site d)) (k : ℕ) (hk : k ≤ top) (x : Site d) :
    x ∈ physicalTileFrontier b top base roots k ↔
      (tileParent b)^[k] x ∈ roots ∧
      ∀ i < k, physicalTileGood b base (top - k + i) ((tileParent b)^[i] x) := by
  induction k generalizing x with
  | zero => simp [physicalTileFrontier]
  | succ k ih =>
    change x ∈ retainedTileChildren b (physicalTileFrontier b top base roots k)
      (physicalChildTest b top base k) ↔ _
    rw [mem_retainedTileChildren hb, ih (by omega), ← Function.iterate_succ_apply]
    have ht : k < top := by omega
    simp only [physicalChildTest, ht, true_implies]
    constructor
    · rintro ⟨⟨hr, ha⟩, h0⟩
      refine ⟨hr, fun i hi => ?_⟩
      cases i with
      | zero => simpa using h0
      | succ i =>
        rw [Function.iterate_succ_apply, show top - (k+1) + (i+1) = top - k + i by omega]
        exact ha i (by omega)
    · rintro ⟨hr, ha⟩
      refine ⟨⟨hr, fun i hi => ?_⟩, ?_⟩
      · have he := ha (i+1) (by omega)
        rwa [Function.iterate_succ_apply, show top - (k+1) + (i+1) = top - k + i by omega] at he
      · simpa using ha 0 (by omega)

/-- Highest bad tile on a specified chain in the full uncut box.
The chain starts at physical height n. -/
def highestBadOnChain {Ω : Type*} (base : Ω → Site d → Prop) (n : ℕ) (x : Site d)
    (i : ℕ) : Set Ω :=
  {z | ¬physicalTileGood b (base z) (n+i) ((tileParent b)^[i] x) ∧
    ∀ j ∈ Finset.Icc 0 (top-n), i < j →
      physicalTileGood b (base z) (n+j) ((tileParent b)^[j] x)}

/-- Transfer the highest-bad uncut witness probabilities to a specified
post-cut tile. The chain includes the top event. -/
theorem measure_physicalFrontier_gap_of_uncut_witness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hb : 0 < b) (old new : Ω → Site d → Prop)
    (mono : ∀ z x, old z x → new z x) (roots : Finset (Site d))
    (n : ℕ) (hn : n ≤ top) (x : Site d) (hx : (tileParent b)^[top-n] x ∈ roots)
    {r : ℝ≥0∞} (hr : r ≤ 1/2)
    (witness : ∀ i ∈ Finset.Icc 0 (top-n),
      μ (highestBadOnChain (b := b) (top := top) old n x i) ≤ r^(2^(n+i))) :
    μ {z | x ∉ physicalTileFrontier b top (new z) roots (top-n)} ≤ 2 * r^(2^n) := by
  let good z i := physicalTileGood b (old z) (n+i) ((tileParent b)^[i] x)
  have hq : r^(2^n) ≤ 1/2 :=
    (pow_le_pow_of_le_one zero_le (hr.trans (by norm_num)) (Nat.one_le_pow n 2 (by decide))).trans
      (by simpa using hr)
  have hbound := measure_not_retained_le_two_mul μ good (bottom := 0) (top := top-n) hq
    (fun i hi => by
      rw [← pow_mul, ← pow_add]
      exact witness i hi)
  refine (measure_mono (t := {z | ¬∀ i ∈ Finset.Icc 0 (top-n), good z i}) ?_).trans hbound
  intro z hz hg
  apply hz
  apply physicalTileFrontier_mono_base hb (mono z) roots (top-n)
  apply (mem_physicalTileFrontier_chain hb (old z) roots (top-n) (by omega) x).mpr
  refine ⟨hx, fun i hi => ?_⟩
  rw [show top - (top-n) = n by omega]
  exact hg i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi.le⟩)

/-- The quotient at physical scale is the iterate of the actual parent. -/
theorem latticeCellIndex_iterate_parent (anchor x : Site d) (B b n : ℕ) :
    (tileParent b)^[n] (latticeCellIndex anchor (B : ℤ) x) =
      latticeCellIndex anchor ((B : ℤ) * (b : ℤ)^n) x := by
  funext i
  rw [iterate_tileParent_apply]
  exact Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ B)

theorem latticeCellIndex_fullBox_top (anchor : Site d) (B b top : ℕ)
    {x : Site d} (hx : x ∈ cellSites anchor (B*b^top)) :
    latticeCellIndex anchor ((B : ℤ) * (b : ℤ)^top) x = 0 := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
  funext i
  have hq : ((q i).val : ℤ) < (B : ℤ) * (b : ℤ)^top := by exact_mod_cast (q i).isLt
  simpa [latticeCellIndex] using Int.ediv_eq_zero_of_lt (by positivity : (0 : ℤ) ≤ (q i).val) hq

/-- All nearby tiles have the genuine root, including lists formed from
the outside endpoint of a boundary dart. -/
theorem fixedCrossingTiles_ancestor_fullBox (anchor : Site d) (B : ℕ)
    (n : ℕ) (hn : n ≤ top)
    {a : ({x : Site d // x ∈ cellSites anchor (B*b^top)} × Port d) × Bool}
    {t : Site d}
    (ht : t ∈ fixedCrossingTiles (cellSites anchor (B*b^top)) anchor
      ((B : ℤ) * (b : ℤ)^n) a) :
    (tileParent b)^[top-n] t ∈ ({(0 : Site d)} : Finset (Site d)) := by
  have himage : t ∈ (cellSites anchor (B*b^top)).image
      (latticeCellIndex anchor ((B : ℤ) * (b : ℤ)^n)) := by
    rcases Finset.mem_union.mp ht with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_inter.mp h).2
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp himage
  rw [← latticeCellIndex_iterate_parent, ← Function.iterate_add_apply,
    show top-n+n = top by omega, latticeCellIndex_iterate_parent,
    latticeCellIndex_fullBox_top anchor B b top hx]
  simp

end LorentzMirror.Moments
