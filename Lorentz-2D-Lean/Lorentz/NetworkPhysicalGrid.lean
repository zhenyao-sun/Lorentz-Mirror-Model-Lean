module

public import Lorentz.NetworkGridJoin
public import Lorentz.Model

@[expose] public section

namespace Lorentz.Network.PhysicalGrid

/-- The coarse cell of an original lattice point, using the half-open
cell convention at mesh boundaries. -/
def cellCoord (origin mesh x : ℤ) : ℤ := (x - origin) / mesh

def cellOf (origin : Vertex) (mesh : ℤ) (x : Vertex) : Vertex :=
  (cellCoord origin.1 mesh x.1, cellCoord origin.2 mesh x.2)

theorem cellCoord_interval {mesh : ℤ} (h : 0 < mesh) (origin x : ℤ) :
    origin + mesh * cellCoord origin mesh x ≤ x ∧
      x < origin + mesh * (cellCoord origin mesh x + 1) := by
  have hn := Int.emod_nonneg (x - origin) h.ne'
  have hl := Int.emod_lt_of_pos (x - origin) h
  have he := Int.emod_add_mul_ediv (x - origin) mesh
  unfold cellCoord
  constructor <;> linarith only [hn, hl, he, mul_add mesh ((x - origin) / mesh) 1, mul_one mesh]

/-- A physical span of at most m mesh units has coarse index span
at most m, also across negative coordinates and grid lines. -/
theorem cellCoord_span {mesh : ℤ} (h : 0 < mesh) (origin x y m : ℤ)
    (hspan : |x - y| ≤ mesh * m) :
    |cellCoord origin mesh x - cellCoord origin mesh y| ≤ m := by
  have hxy := abs_le.mp hspan
  have hx := cellCoord_interval h origin x
  have hy := cellCoord_interval h origin y
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra! hn
    have hl : cellCoord origin mesh x + 1 + m ≤ cellCoord origin mesh y := by omega
    have hm := mul_le_mul_of_nonneg_left hl h.le
    linarith only [hm, hx.2, hy.1, hxy.1, mul_add mesh (cellCoord origin mesh x + 1) m]
  · by_contra! hn
    have hl : cellCoord origin mesh y + 1 + m ≤ cellCoord origin mesh x := by omega
    have hm := mul_le_mul_of_nonneg_left hl h.le
    linarith only [hm, hy.2, hx.1, hxy.2, mul_add mesh (cellCoord origin mesh y + 1) m]

/-- A named east or north edge, indexed by its lower endpoint. -/
abbrev Key := Vertex × Bool

def head (e : Key) : Vertex :=
  if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

def translatePoint (base : Vertex) (p : GridPoint n) : Vertex :=
  (base.1 + (p.1.val : ℤ), base.2 + (p.2.val : ℤ))

def gridTail : GridEdge n → GridPoint n
  | .inl (row, k) => (k.castSucc, row)
  | .inr (col, k) => (col, k.castSucc)

def gridHead : GridEdge n → GridPoint n
  | .inl (row, k) => (k.succ, row)
  | .inr (col, k) => (col, k.succ)

def keyAt (base : Vertex) (e : GridEdge n) : Key :=
  (translatePoint base (gridTail e), Sum.isRight e)

theorem keyAt_head (base : Vertex) (e : GridEdge n) :
    head (keyAt base e) = translatePoint base (gridHead e) := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [head, keyAt, translatePoint, gridHead, gridTail] <;> omega

theorem keyAt_injective (base : Vertex) : Function.Injective (@keyAt n base) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h
  all_goals simp [keyAt, gridTail, translatePoint, Fin.ext_iff] at h ⊢
  all_goals omega

/-- Both endpoints of every named patch edge lie in the translated
coordinate box used to restrict the common energy. -/
theorem patch_endpoints_in_box (base : Vertex) (e : GridEdge n) :
    ∀ p ∈ [(keyAt base e).1, head (keyAt base e)],
      base.1 ≤ p.1 ∧ p.1 ≤ base.1 + n ∧
      base.2 ≤ p.2 ∧ p.2 ≤ base.2 + n := by
  have allPoints (p : GridPoint n) :
      base.1 ≤ (translatePoint base p).1 ∧ (translatePoint base p).1 ≤ base.1 + n ∧
      base.2 ≤ (translatePoint base p).2 ∧ (translatePoint base p).2 ≤ base.2 + n := by
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    dsimp [translatePoint]
    omega
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact allPoints (gridTail e)
  · rw [keyAt_head]
    exact allPoints (gridHead e)

/-- Translate the square so that both marked cells have room for
an increasing-quadrant fan of depth m. -/
theorem exists_patch (a b : Vertex) (m : ℕ)
    (hx : |a.1 - b.1| ≤ (m : ℤ)) (hy : |a.2 - b.2| ≤ (m : ℤ)) :
    let base : Vertex := (min a.1 b.1, min a.2 b.2)
    ∃ p q : GridPoint (2 * m), FanFits p m ∧ FanFits q m ∧
      translatePoint base p = a ∧ translatePoint base q = b := by
  let base : Vertex := (min a.1 b.1, min a.2 b.2)
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have h₁ : 0 ≤ a.1 - base.1 ∧ a.1 - base.1 ≤ (m : ℤ) := by
    dsimp [base]; omega
  have h₂ : 0 ≤ a.2 - base.2 ∧ a.2 - base.2 ≤ (m : ℤ) := by
    dsimp [base]; omega
  have h₃ : 0 ≤ b.1 - base.1 ∧ b.1 - base.1 ≤ (m : ℤ) := by
    dsimp [base]; omega
  have h₄ : 0 ≤ b.2 - base.2 ∧ b.2 - base.2 ≤ (m : ℤ) := by
    dsimp [base]; omega
  refine ⟨(⟨(a.1 - base.1).toNat, by omega⟩, ⟨(a.2 - base.2).toNat, by omega⟩),
    (⟨(b.1 - base.1).toNat, by omega⟩, ⟨(b.2 - base.2).toNat, by omega⟩), ?_, ?_, ?_, ?_⟩
  · constructor <;> dsimp <;> omega
  · constructor <;> dsimp <;> omega
  · apply Prod.ext
    · change base.1 + ((a.1 - base.1).toNat : ℤ) = a.1
      rw [Int.toNat_of_nonneg h₁.1]
      omega
    · change base.2 + ((a.2 - base.2).toNat : ℤ) = a.2
      rw [Int.toNat_of_nonneg h₂.1]
      omega
  · apply Prod.ext
    · change base.1 + ((b.1 - base.1).toNat : ℤ) = b.1
      rw [Int.toNat_of_nonneg h₃.1]
      omega
    · change base.2 + ((b.2 - base.2).toNat : ℤ) = b.2
      rw [Int.toNat_of_nonneg h₄.1]
      omega

/-- Center of a cell in one coordinate, in units of the label scale.
For the manuscript use spacing d/R. The origin can translate the label. -/
noncomputable def center (axis : Bool) (origin spacing : ℝ) (p : Vertex) : ℝ :=
  origin + ((if axis then p.2 else p.1 : ℤ) + (1 / 2 : ℝ)) * spacing

noncomputable def midpoint (axis : Bool) (origin spacing : ℝ) (e : Key) : ℝ :=
  (center axis origin spacing e.1 + center axis origin spacing (head e)) / 2

/-- At mesh d and square side R, the normalized coordinate of a
lattice point differs from its cell center by at most d/(2R). -/
theorem scaled_cell_center_error {mesh : ℤ} (hmesh : 0 < mesh) {R : ℝ} (hR : 0 < R)
    (origin x : ℤ) :
    |(x : ℝ) / R - ((origin : ℝ) / R +
      ((cellCoord origin mesh x : ℝ) + 1 / 2) * ((mesh : ℝ) / R))| ≤ (mesh : ℝ) / R / 2 := by
  have h := cellCoord_interval hmesh origin x
  have h₁ : (origin : ℝ) + (mesh : ℝ) * (cellCoord origin mesh x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast h.1
  have h₂ : (x : ℝ) < (origin : ℝ) + (mesh : ℝ) * ((cellCoord origin mesh x : ℝ) + 1) := by
    exact_mod_cast h.2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> field_simp <;> nlinarith only [h₁, h₂]

theorem center_step (axis : Bool) (origin spacing : ℝ) (e : Key) :
    center axis origin spacing (head e) - center axis origin spacing e.1 =
      if axis = e.2 then spacing else 0 := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases axis <;> cases b <;> simp [center, head] <;> ring

/-- Keep the original labels inside the energy square and continue
with prescribed scaled positions outside it. -/
noncomputable def extend (cells : Finset Vertex) (u : Vertex → ℝ)
    (axis : Bool) (origin spacing : ℝ) (p : Vertex) : ℝ :=
  if p ∈ cells then u p else center axis origin spacing p

/-- Actual coarse wire. A crossing is pinned at its face midpoint.
An edge with both cells outside the square has zero weight. -/
noncomputable def coarseWire (cells : Finset Vertex) (axis : Bool) (origin spacing : ℝ)
    (e : Key) : Wire Vertex :=
  if e.1 ∈ cells then
    if head e ∈ cells then Wire.unit e.1 (head e)
    else ⟨.free e.1, .fixed (midpoint axis origin spacing e), 1, zero_le_one⟩
  else if head e ∈ cells then
    ⟨.fixed (midpoint axis origin spacing e), .free (head e), 1, zero_le_one⟩
  else ⟨.fixed 0, .fixed 0, 0, le_rfl⟩

theorem extension_edge_le (cells : Finset Vertex) (u : Vertex → ℝ)
    (axis : Bool) (origin spacing : ℝ) (e : Key) :
    (extend cells u axis origin spacing e.1 - extend cells u axis origin spacing (head e)) ^ 2 ≤
      2 * ((coarseWire cells axis origin spacing e).weight *
        (coarseWire cells axis origin spacing e).step u ^ 2) + spacing ^ 2 := by
  have h := center_step axis origin spacing e
  by_cases h₁ : e.1 ∈ cells <;> by_cases h₂ : head e ∈ cells <;>
    simp only [extend, coarseWire, h₁, h₂, ite_true, ite_false, Wire.unit, Wire.step,
      Endpoint.label, one_mul, zero_mul]
  · nlinarith only [sq_nonneg (u e.1 - u (head e)), sq_nonneg spacing]
  · unfold midpoint
    rw [show center axis origin spacing (head e) = center axis origin spacing e.1 +
      (if axis = e.2 then spacing else 0) by linarith only [h]]
    split <;> nlinarith only [sq_nonneg spacing, sq_nonneg (u e.1 - center axis origin spacing e.1)]
  · unfold midpoint
    rw [show center axis origin spacing e.1 = center axis origin spacing (head e) -
      (if axis = e.2 then spacing else 0) by linarith only [h]]
    split <;> nlinarith only [sq_nonneg spacing, sq_nonneg (u (head e) - center axis origin spacing (head e))]
  · rw [show center axis origin spacing e.1 - center axis origin spacing (head e) =
      -(if axis = e.2 then spacing else 0) by linarith only [h]]
    split <;> nlinarith only [sq_nonneg spacing]

/-- The finite part of the actual coarse energy named by the patch.
It includes the genuine unit midpoint pins on its boundary crossings. -/
noncomputable def patchEnergy (cells : Finset Vertex) (axis : Bool)
    (origin spacing : ℝ) (base : Vertex) (n : ℕ) (u : Vertex → ℝ) : ℝ :=
  energy (fun e : GridEdge n => coarseWire cells axis origin spacing (keyAt base e)) u

theorem patchEnergy_eq_sum (cells : Finset Vertex) (axis : Bool)
    (origin spacing : ℝ) (base : Vertex) (n : ℕ) (u : Vertex → ℝ) :
    patchEnergy cells axis origin spacing base n u =
      ∑ e ∈ (Finset.univ : Finset (GridEdge n)).image (keyAt base),
        (coarseWire cells axis origin spacing e).weight *
          (coarseWire cells axis origin spacing e).step u ^ 2 := by
  classical
  rw [Finset.sum_image (keyAt_injective base).injOn]
  rfl

theorem extension_patch_energy_le (cells : Finset Vertex) (axis : Bool)
    (origin spacing : ℝ) (base : Vertex) (n : ℕ) (u : Vertex → ℝ) :
    variationEnergy (gridGraph n) (extend cells u axis origin spacing ∘ translatePoint base) ≤
      2 * patchEnergy cells axis origin spacing base n u +
        (2 * (n + 1) * n : ℝ) * spacing ^ 2 := by
  let L := extend cells u axis origin spacing
  have hd (e : GridEdge n) :
      (gridGraph n e).drop (L ∘ translatePoint base) =
        L (keyAt base e).1 - L (head (keyAt base e)) := by
    rw [keyAt_head]
    rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
  calc
    _ ≤ ∑ e : GridEdge n, (2 * ((coarseWire cells axis origin spacing (keyAt base e)).weight *
        (coarseWire cells axis origin spacing (keyAt base e)).step u ^ 2) + spacing ^ 2) := by
      unfold variationEnergy
      simp only [gridGraph_weight, one_mul]
      apply Finset.sum_le_sum
      intro e _
      change (gridGraph n e).drop (L ∘ translatePoint base) ^ 2 ≤ _
      rw [hd]
      exact extension_edge_le cells u axis origin spacing (keyAt base e)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, patchEnergy, energy]
      push_cast
      ring

/-- Scaling the extension term using the capped local side length.
For mesh d and normalizing side R, take spacing = d/R and
alpha = min(1,L/R). A ceiling in the patch radius costs at most
one additional mesh. -/
theorem extension_area_charge_le (m : ℕ) {spacing alpha : ℝ}
    (hspacing : 0 ≤ spacing) (hsmall : spacing ≤ alpha)
    (hcap : (m : ℝ) * spacing ≤ alpha + spacing) :
    (2 * ((2 * m : ℕ) + 1) * (2 * m : ℕ) : ℝ) * spacing ^ 2 ≤ 40 * alpha ^ 2 := by
  let x := (m : ℝ) * spacing
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hspacing
  have hα : 0 ≤ alpha := hspacing.trans hsmall
  have htwo : x ≤ 2 * alpha := by dsimp only [x]; linarith
  have hx_sq := pow_le_pow_left₀ hx htwo 2
  have hxs := mul_le_mul htwo hsmall hspacing (by positivity : 0 ≤ 2 * alpha)
  push_cast
  change 2 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ)) * spacing ^ 2 ≤ _
  calc
    _ = 8 * x ^ 2 + 4 * (x * spacing) := by dsimp only [x]; ring
    _ ≤ _ := by nlinarith only [hx_sq, hxs]

/-- Local resistance comparison between any two physical coarse cells
that are within m lattice spacings in both directions. The additive
term is a mesh-area term for extending the labels by prescribed positions. -/
theorem extended_cell_drop_le (cells : Finset Vertex) (axis : Bool)
    (origin spacing : ℝ) (a b : Vertex) (m : ℕ) (u : Vertex → ℝ)
    (hx : |a.1 - b.1| ≤ (m : ℤ)) (hy : |a.2 - b.2| ≤ (m : ℤ)) :
    let base : Vertex := (min a.1 b.1, min a.2 b.2)
    let L := extend cells u axis origin spacing
    (L a - L b) ^ 2 ≤ (6 * Real.log ((m : ℝ) + 1) + 24) *
      (2 * patchEnergy cells axis origin spacing base (2 * m) u +
        (2 * ((2 * m : ℕ) + 1) * (2 * m : ℕ) : ℝ) * spacing ^ 2) := by
  dsimp only
  obtain ⟨p, q, hp, hq, ha, hb⟩ := exists_patch a b m hx hy
  let base : Vertex := (min a.1 b.1, min a.2 b.2)
  let L := extend cells u axis origin spacing
  let K := 6 * Real.log ((m : ℝ) + 1) + 24
  have hK : 0 ≤ K := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) m])
    dsimp only [K]
    linarith
  have h := grid_drop_sq_le_local_patch p q hp hq (L ∘ translatePoint base)
  change (L (translatePoint base p) - L (translatePoint base q)) ^ 2 ≤ _ at h
  rw [ha, hb] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (extension_patch_energy_le cells axis origin spacing base (2 * m) u) hK)

/-- Every point on a side tiled by n full cells lies within half
a mesh of one of the prescribed cell-face midpoints. -/
theorem nearest_side_midpoint {n : ℕ} (hn : 0 < n) {origin spacing x : ℝ}
    (hs : 0 < spacing) (hx₀ : origin ≤ x) (hx₁ : x ≤ origin + n * spacing) :
    ∃ j : Fin n, |x - (origin + ((j.val : ℝ) + 1 / 2) * spacing)| ≤ spacing / 2 := by
  let t := (x - origin) / spacing
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx₀) hs.le
  have ht₁ : t ≤ n := (div_le_iff₀ hs).mpr (by linarith)
  have he : t * spacing = x - origin := div_mul_cancel₀ _ hs.ne'
  have hex : ∃ j : Fin n, (j.val : ℝ) ≤ t ∧ t ≤ (j.val : ℝ) + 1 := by
    by_cases h : t < n
    · have hfloor₀ : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht₀
      have hfloor₁ : ⌊t⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h)
      refine ⟨⟨⌊t⌋.toNat, by omega⟩, ?_, ?_⟩
      · have hc : (↑⌊t⌋.toNat : ℝ) = (↑⌊t⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfloor₀
        rw [hc]
        exact Int.floor_le t
      · have hc : (↑⌊t⌋.toNat : ℝ) = (↑⌊t⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfloor₀
        rw [hc]
        exact (Int.lt_floor_add_one t).le
    · have ht : t = n := le_antisymm ht₁ (le_of_not_gt h)
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      have hn' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (show n - 1 + 1 = n by omega)
      rw [ht]
      constructor <;> linarith
  obtain ⟨j, hj₀, hj₁⟩ := hex
  refine ⟨j, abs_le.mpr ?_⟩
  have hp := mul_le_mul_of_nonneg_right hj₀ hs.le
  have hq := mul_le_mul_of_nonneg_right hj₁ hs.le
  rw [he] at hp hq
  constructor <;> linarith only [hp, hq]

/-- A prescribed end on a vertical face can use the exterior cell
center across from its nearest pinned midpoint. Both scalar errors
are at most half a mesh. Swapping coordinates handles horizontal faces. -/
theorem exterior_center_for_vertical_side {n : ℕ} (hn : 0 < n)
    (right : Bool) {originX originY spacing y : ℝ} (hs : 0 < spacing)
    (hy₀ : originY ≤ y) (hy₁ : y ≤ originY + n * spacing) :
    let x := if right then originX + n * spacing else originX
    ∃ j : Fin n,
      let p : Vertex := (if right then (n : ℤ) else -1, (j.val : ℤ))
      (p.1 < 0 ∨ (n : ℤ) ≤ p.1) ∧
      |x - center false originX spacing p| ≤ spacing / 2 ∧
      |y - center true originY spacing p| ≤ spacing / 2 := by
  obtain ⟨j, hj⟩ := nearest_side_midpoint hn hs hy₀ hy₁
  refine ⟨j, ?_⟩
  cases right <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, center, Int.cast_natCast, Int.cast_neg,
      Int.cast_one]
  · refine ⟨Or.inl (by decide), ?_, hj⟩
    rw [show originX - (originX + (-(1 : ℝ) + 1 / 2) * spacing) = spacing / 2 by ring,
      abs_of_nonneg (by positivity)]
  · refine ⟨Or.inr le_rfl, ?_, hj⟩
    rw [show originX + n * spacing - (originX + ((n : ℝ) + 1 / 2) * spacing) =
      -(spacing / 2) by ring, abs_neg, abs_of_nonneg (by positivity)]

/-- Network endpoints used by changed reduced wires. A free endpoint
uses the label of its own coarse cell as its anchor. A fixed endpoint
uses an exterior center selected on its prescribed face. -/
structure AnchoredEndpoint (V : Type*) where
  endpoint : Endpoint V
  cell : Vertex

/-- Each changed edge has a concrete pointwise charge from its two
connection energies, prescribed-position errors, and the coarse patch. -/
theorem changed_step_sq_le {V : Type*} (u : V → ℝ) (L : Vertex → ℝ)
    (a b : AnchoredEndpoint V) {ε A gridCost pointError : ℝ}
    (hε : 0 < ε) (hA : 0 ≤ A) (hgrid : (L a.cell - L b.cell) ^ 2 ≤ gridCost * A)
    (ha : match a.endpoint with
      | .free v => ε * (u v - L a.cell) ^ 2 ≤ A
      | .fixed g => (g - L a.cell) ^ 2 ≤ pointError * A)
    (hb : match b.endpoint with
      | .free v => ε * (u v - L b.cell) ^ 2 ≤ A
      | .fixed g => (g - L b.cell) ^ 2 ≤ pointError * A) :
    (a.endpoint.label u - b.endpoint.label u) ^ 2 ≤
      3 * (2 * (ε⁻¹ + max 0 pointError) + gridCost) * A := by
  have hend (p : AnchoredEndpoint V)
      (hp : match p.endpoint with
        | .free v => ε * (u v - L p.cell) ^ 2 ≤ A
        | .fixed g => (g - L p.cell) ^ 2 ≤ pointError * A) :
      (p.endpoint.label u - L p.cell) ^ 2 ≤ (ε⁻¹ + max 0 pointError) * A := by
    have hm : 0 ≤ max 0 pointError := le_max_left _ _
    cases p with
    | mk e z =>
      cases e with
      | free v =>
        have h := (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hp)
        change (u v - L z) ^ 2 ≤ _
        apply h.trans
        rw [div_eq_mul_inv, mul_comm A, add_mul]
        exact le_add_of_nonneg_right (mul_nonneg hm hA)
      | fixed g =>
        apply hp.trans
        apply mul_le_mul_of_nonneg_right _ hA
        exact (le_max_right _ _).trans (le_add_of_nonneg_left (inv_nonneg.mpr hε.le))
  have h₁ := hend a ha
  have h₂ := hend b hb
  let x := a.endpoint.label u - L a.cell
  let y := L a.cell - L b.cell
  let z := b.endpoint.label u - L b.cell
  have hs : (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z)]
  have he : a.endpoint.label u - b.endpoint.label u = x + y - z := by
    dsimp only [x, y, z]
    ring
  rw [he]
  apply hs.trans
  dsimp only [x, y, z]
  linarith only [h₁, h₂, hgrid]

/-- Competitor estimate in a common grid and connection network.
The changed wires have weight at most one, including reduced terminal
edges with weight two thirds. The sum is linear in their actual count. -/
theorem changed_energy_le {V I : Type*} [Fintype I] (D : Graph V I)
    (u : V → ℝ) (L : Vertex → ℝ) (a b : I → AnchoredEndpoint V)
    {ε A gridCost pointError : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (ht : ∀ i, (D i).tail = (a i).endpoint) (hh : ∀ i, (D i).head = (b i).endpoint)
    (hw : ∀ i, (D i).weight ≤ 1)
    (hgrid : ∀ i, (L (a i).cell - L (b i).cell) ^ 2 ≤ gridCost * A)
    (hlink : ∀ i, ∀ p ∈ [a i, b i], match p.endpoint with
      | .free v => ε * (u v - L p.cell) ^ 2 ≤ A
      | .fixed g => (g - L p.cell) ^ 2 ≤ pointError * A) :
    energy D u ≤ (Fintype.card I : ℝ) *
      (3 * (2 * (ε⁻¹ + max 0 pointError) + gridCost) * A) := by
  unfold energy
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  have h := changed_step_sq_le u L (a i) (b i) hε hA (hgrid i)
    (hlink i (a i) (by simp)) (hlink i (b i) (by simp))
  have hstep : (D i).step u = (a i).endpoint.label u - (b i).endpoint.label u := by
    rw [Wire.step, ht, hh]
  calc
    _ ≤ 1 * (D i).step u ^ 2 := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    _ ≤ _ := by rw [one_mul, hstep]; exact h

/-- Apply the physical patches to the changed-wire competitor.
The span inequalities and patch containment determine the local
coarse energy window. -/
theorem changed_energy_of_physical_patches {V I : Type*} [Fintype I] (D : Graph V I)
    (u : V → ℝ) (gridLabels : Vertex → ℝ) (cells : Finset Vertex)
    (axis : Bool) (origin spacing : ℝ) (m : ℕ) (localKeys : Finset Key)
    (a b : I → AnchoredEndpoint V)
    {ε A pointError : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (ht : ∀ i, (D i).tail = (a i).endpoint) (hh : ∀ i, (D i).head = (b i).endpoint)
    (hw : ∀ i, (D i).weight ≤ 1)
    (hx : ∀ i, |(a i).cell.1 - (b i).cell.1| ≤ (m : ℤ))
    (hy : ∀ i, |(a i).cell.2 - (b i).cell.2| ≤ (m : ℤ))
    (hlocal : ∀ i, (Finset.univ : Finset (GridEdge (2 * m))).image
      (keyAt (min (a i).cell.1 (b i).cell.1, min (a i).cell.2 (b i).cell.2)) ⊆ localKeys)
    (hcommon : 2 * (∑ e ∈ localKeys, (coarseWire cells axis origin spacing e).weight *
      (coarseWire cells axis origin spacing e).step gridLabels ^ 2) +
      (2 * ((2 * m : ℕ) + 1) * (2 * m : ℕ) : ℝ) * spacing ^ 2 ≤ A)
    (hlink : ∀ i, ∀ p ∈ [a i, b i], match p.endpoint with
      | .free v => ε * (u v - extend cells gridLabels axis origin spacing p.cell) ^ 2 ≤ A
      | .fixed g => (g - extend cells gridLabels axis origin spacing p.cell) ^ 2 ≤ pointError * A) :
    energy D u ≤ (Fintype.card I : ℝ) *
      (3 * (2 * (ε⁻¹ + max 0 pointError) + (6 * Real.log ((m : ℝ) + 1) + 24)) * A) := by
  apply changed_energy_le D u (extend cells gridLabels axis origin spacing) a b hε hA ht hh hw _ hlink
  intro i
  have h := extended_cell_drop_le cells axis origin spacing (a i).cell (b i).cell m gridLabels
    (hx i) (hy i)
  dsimp only at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 1 by
      linarith only [Nat.cast_nonneg (α := ℝ) m])
    linarith only [hlog])
  rw [patchEnergy_eq_sum]
  apply le_trans _ hcommon
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (hlocal i) (fun e _ _ =>
      mul_nonneg (coarseWire cells axis origin spacing e).weight_nonneg (sq_nonneg _)))
    (by norm_num)) le_rfl

end Lorentz.Network.PhysicalGrid
