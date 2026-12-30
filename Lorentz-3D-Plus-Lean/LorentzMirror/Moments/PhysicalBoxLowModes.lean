import LorentzMirror.Moments.PhysicalProjectedLowModes
import LorentzMirror.Moments.PhysicalSpectralGrid

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open scoped Classical BigOperators

/-- Construct the physical cell means directly from the actual
line marks. The line tests give nonemptiness and a common mark cap. -/
noncomputable def fromLineTests {d B : ℕ} [NeZero B] {V : CutVolume d}
    {ω : Environment d} {mark : Site d → Bool} {real : Finset (Site d)}
    (origin : Site d) (M : ℕ)
    (inside : ∀ i : real, cellSites (scaledCellCorner origin B i.val) B ⊆ V.sites)
    (line : ∀ (i : real) (L : CellLine d B), V.CompleteLine ω (inside i) L →
      let S := lineMarks (c := scaledCellCorner origin B i.val) L mark
      0 < S.card ∧ S.card ≤ M + 1)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d) :
    PhysicalCellMeans V ω mark B real where
  origin := origin
  inside := inside
  markCount i L _ := (lineMarks (c := scaledCellCorner origin B i.val) L mark).card - 1
  marks i L h := by
    have hs := (line i L h).1
    omega
  maxMarks := M
  count_le i L h := by
    have hs := (line i L h).2
    omega
  blank := blank

/-- The common finite set of physically labelled comparison links.
Its tail is inside the box and its head can reach exterior ground. -/
noncomputable def boxSpectralLinks {d : ℕ} (origin : Site d) (side : ℕ) : Finset (GridLink d) :=
  (spectralCells origin side).product Finset.univ

/-- The physical graph uses the actual retained projection and box
Poincaré constraints to count its grounded eigenvalues. -/
theorem physicalProjectedBoxLowCount (b n top R : ℕ) (hb : 3 ≤ b) (hR : 0 < R)
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ t ∈ roots, physicalTileGood b base top t)
    (origin : Site (n+3))
    (box : ∀ x, (tileParent b)^[top] x ∈ roots ↔ x ∈ spectralCells origin (b^top))
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b top base roots top))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base roots top)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base roots top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) {h : ℝ} (hh : 0 < h) (expand : X.Expands h) {α : ℝ} :
    let links := boxSpectralLinks origin (b^top)
    let hl : ∀ f ∈ links, (tileParent b)^[top] f.1 ∈ roots :=
      fun f hf => (box f.1).mpr (Finset.mem_product.mp hf).1
    let r := (R : ℝ) ^ (1/4 : ℝ)
    let q := retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      base roots hgood
    let level := fun f : links =>
      let left := (q ⟨f.val.1, hl _ f.property⟩).level
      if hy : (tileParent b)^[top] f.val.head ∈ roots then max left (q ⟨f.val.head, hy⟩).level
      else left
    let W := fun f : links => (b : ℝ)^((2 * (n+3) + 1) * level f)
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / h^2
    let cmp := 16 * (n+3 : ℝ) * ((10 * Q + 20) / K)
    let err := 2 * (8 * (X.maxMarks : ℝ) * (X.maxMarks + 1) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1)^3 / h^2)
    let C := err + (2 * (B : ℝ)^(n+3)) * (2 * (n+3 : ℝ)) * cmp
    0 < α → C * (R : ℝ)^(9/4 : ℝ) * α < 1 →
    (lowCount (V.directed ω X.core O).groundedEigenvalues α : ℝ) ≤
      2 * ((Finset.univ.filter fun f : links => r < W f).card : ℝ) +
        ((b^top : ℕ) : ℝ)^(n+3) * (b : ℝ)^(n+3) / (R : ℝ)^3 := by
  intro links hl r q level W Q cmp err C hα hC
  have hcover (x) (hx : x ∈ spectralCells origin (b^top)) (i : Fin (n+3)) :
      (x,(i,true)) ∈ links := Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩
  obtain ⟨N,hN,rect,hp⟩ := physicalSpectralGrid_scale (n+3) b top R (by omega)
    (by omega) hR origin links hcover
  have hp' (v : Site (n+3) → ℝ) (hs : ∀ x, (tileParent b)^[top] x ∉ roots → v x = 0) :
      (∀ j, ∑ x ∈ rect j, v x = 0) →
      (∑ x ∈ spectralCells origin (b^top), (v x)^2) ≤
        (2 * (n+3 : ℝ) * (R : ℝ)^2) * ∑ f : links, (v f.val.head - v f.val.1)^2 :=
    by simpa only [Nat.cast_add, Nat.cast_ofNat] using
      hp v (fun x hx => hs x (fun hx' => hx ((box x).mp hx')))
  have hc : physicalTileFrontier b top base roots top ⊆ spectralCells origin (b^top) := by
    intro x hx
    apply (box x).mp
    apply frontier_ancestor (by omega : 0 < b) base roots 0 top
    simpa only [Nat.zero_add] using hx
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hr : 0 ≤ r := Real.rpow_nonneg hR'.le _
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hsmall : (err + (2 * (B : ℝ)^(n+3)) * (2 * (n+3 : ℝ) * (R : ℝ)^2) * cmp * r) * α < 1 := by
    have hpow : (R : ℝ)^2 * r = (R : ℝ)^(9/4 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_add hR']
      norm_num
    have hbig : 1 ≤ (R : ℝ)^(9/4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)
    calc
      _ = (err + (2*(B : ℝ)^(n+3)) * (2*(n+3 : ℝ)) * cmp * ((R : ℝ)^2 * r)) * α := by ring
      _ ≤ C * (R : ℝ)^(9/4 : ℝ) * α := by
        rw [hpow]
        apply mul_le_mul_of_nonneg_right _ hα.le
        dsimp only [C]
        nlinarith only [mul_le_mul_of_nonneg_left hbig herr]
      _ < 1 := hC
  have hlow := X.physicalProjectedLowCount hb base roots hgood links hl (spectralCells origin (b^top))
    hc volume K hK shared outer O hh expand rect (2 * (n+3 : ℝ) * (R : ℝ)^2) (by positivity)
    hp' hr hsmall
  exact (show (lowCount (V.directed ω X.core O).groundedEigenvalues α : ℝ) ≤
      2 * ((Finset.univ.filter fun f : links => r < W f).card : ℝ) + N from by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_le.mpr hlow : (↑_ : ℝ) ≤ ↑_)).trans (add_le_add le_rfl hN)

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
