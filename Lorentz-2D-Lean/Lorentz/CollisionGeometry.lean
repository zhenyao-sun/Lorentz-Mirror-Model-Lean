module

public import Lorentz.SupportLine

@[expose] public section

namespace Lorentz.Geometry

/-- Sup distance in the real embedding used for tiles and radial supports. -/
def pointRadius (origin p : Point) : ℝ := max |p.1 - origin.1| |p.2 - origin.2|

theorem pointRadius_triangle (origin p q : Point) :
    pointRadius origin p ≤ pointRadius origin q + pointRadius q p := by
  unfold pointRadius
  apply max_le
  · have he : p.1 - origin.1 = (q.1 - origin.1) + (p.1 - q.1) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have he : p.2 - origin.2 = (q.2 - origin.2) + (p.2 - q.2) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- A common radial envelope for the U-shaped route. Coordinates are
relative to its origin and positive depth points toward the core. -/
def supportTube (s : ℝ) (p : Point) : Prop :=
  (|p.1 + 11 * s / 2| ≤ s / 4 ∧ -s / 4 ≤ p.2 ∧ p.2 ≤ 23 * s / 4) ∨
  (|p.1 - 11 * s / 2| ≤ s / 4 ∧ -s / 4 ≤ p.2 ∧ p.2 ≤ 23 * s / 4) ∨
  (|p.1| ≤ 23 * s / 4 ∧ |p.2 - 11 * s / 2| ≤ s / 4)

theorem supportTube_radial (s : ℝ) (hs : 0 < s) {p : Point} (hp : supportTube s p) :
    5 * s ≤ pointRadius 0 p ∧ pointRadius 0 p ≤ 10 * s := by
  change 5 * s ≤ max |p.1 - 0| |p.2 - 0| ∧ max |p.1 - 0| |p.2 - 0| ≤ 10 * s
  simp only [sub_zero, max_le_iff]
  rcases hp with ⟨hx, hy₁, hy₂⟩ | ⟨hx, hy₁, hy₂⟩ | ⟨hx, hy⟩
  · obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    exact ⟨(show 5 * s ≤ |p.1| by linarith [neg_le_abs p.1]).trans (le_max_left _ _),
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    exact ⟨(show 5 * s ≤ |p.1| by linarith [le_abs_self p.1]).trans (le_max_left _ _),
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    exact ⟨(show 5 * s ≤ |p.2| by linarith [le_abs_self p.2]).trans (le_max_right _ _),
      hx.trans (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩⟩

def supportScale (u : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then u else if i = 1 then 4 * u else 16 * u

def supportBand (origin : Point) (u : ℝ) (i : Fin 3) : Set Point :=
  {p | 5 * supportScale u i ≤ pointRadius origin p ∧ pointRadius origin p ≤ 10 * supportScale u i}

theorem supportBand_separation (origin : Point) {u : ℝ} (hu : 0 < u)
    {i j : Fin 3} (hij : i < j) {p q : Point}
    (hp : p ∈ supportBand origin u i) (hq : q ∈ supportBand origin u j) :
    10 * u ≤ pointRadius p q := by
  have htri := pointRadius_triangle origin q p
  have hlo := hq.1
  have hhi := hp.2
  fin_cases i <;> fin_cases j <;> simp_all [supportScale] <;> linarith

/-- A tile of sup diameter less than the gap cannot meet two of the
three candidate supports. -/
theorem tile_hits_at_most_one_support (tile : Set Point) (origin : Point) {u : ℝ} (hu : 0 < u)
    (hdiam : ∀ p ∈ tile, ∀ q ∈ tile, pointRadius p q < 10 * u)
    {i j : Fin 3} {p q : Point} (hp : p ∈ tile ∩ supportBand origin u i)
    (hq : q ∈ tile ∩ supportBand origin u j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (not_lt_of_ge (supportBand_separation origin hu h hp.2 hq.2) (hdiam p hp.1 q hq.1)).elim
  · exact h
  · exact (not_lt_of_ge (supportBand_separation origin hu h hq.2 hp.2) (hdiam q hq.1 p hp.1)).elim

/-- In the two-tile collision argument, at least one of the three radial
supports misses both tiles. This result is deterministic. -/
theorem exists_support_misses_tiles (tileA tileB : Set Point) (origin : Point) {u : ℝ}
    (hu : 0 < u)
    (hA : ∀ p ∈ tileA, ∀ q ∈ tileA, pointRadius p q < 10 * u)
    (hB : ∀ p ∈ tileB, ∀ q ∈ tileB, pointRadius p q < 10 * u) :
    ∃ i : Fin 3, Disjoint tileA (supportBand origin u i) ∧
      Disjoint tileB (supportBand origin u i) := by
  by_contra! h
  have hit (i : Fin 3) : (tileA ∩ supportBand origin u i).Nonempty ∨
      (tileB ∩ supportBand origin u i).Nonempty := by
    by_cases ha : Disjoint tileA (supportBand origin u i)
    · exact Or.inr (Set.not_disjoint_iff.mp (h i ha))
    · exact Or.inl (Set.not_disjoint_iff.mp ha)
  have atMost (tile : Set Point) (hdiam : ∀ p ∈ tile, ∀ q ∈ tile, pointRadius p q < 10 * u)
      (i j : Fin 3) (ha : (tile ∩ supportBand origin u i).Nonempty)
      (hb : (tile ∩ supportBand origin u j).Nonempty) : i = j := by
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact tile_hits_at_most_one_support tile origin hu hdiam hp hq
  rcases hit 0 with h₀ | h₀ <;> rcases hit 1 with h₁ | h₁ <;> rcases hit 2 with h₂ | h₂
  all_goals
    first
    | exact (by decide : (0 : Fin 3) ≠ 1) (atMost tileA hA 0 1 h₀ h₁)
    | exact (by decide : (0 : Fin 3) ≠ 2) (atMost tileA hA 0 2 h₀ h₂)
    | exact (by decide : (1 : Fin 3) ≠ 2) (atMost tileA hA 1 2 h₁ h₂)
    | exact (by decide : (0 : Fin 3) ≠ 1) (atMost tileB hB 0 1 h₀ h₁)
    | exact (by decide : (0 : Fin 3) ≠ 2) (atMost tileB hB 0 2 h₀ h₂)
    | exact (by decide : (1 : Fin 3) ≠ 2) (atMost tileB hB 1 2 h₁ h₂)

/-- With the actual far-pair scale separation of the collision proof,
tiles of diameter at most 2d fit strictly inside the gap between the
three supports at the selected extreme. -/
theorem exists_support_misses_tiles_dyadic (tileA tileB : Set Point) (origin : Point)
    (b ell k : ℕ) (hsep : b + 30 ≤ ell) (hk : ell - 1 ≤ k)
    (hA : ∀ p ∈ tileA, ∀ q ∈ tileA, pointRadius p q ≤ 2 * (2 : ℝ)^b)
    (hB : ∀ p ∈ tileB, ∀ q ∈ tileB, pointRadius p q ≤ 2 * (2 : ℝ)^b) :
    ∃ i : Fin 3, Disjoint tileA (supportBand origin (2 ^ (k - 24)) i) ∧
      Disjoint tileB (supportBand origin (2 ^ (k - 24)) i) := by
  have hpow : (2 : ℝ)^b ≤ 2 ^ (k - 24) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hstrict : 2 * (2 : ℝ)^b < 10 * 2 ^ (k - 24) := by
    have hp : (0 : ℝ) < 2 ^ (k - 24) := by positivity
    linarith
  exact exists_support_misses_tiles tileA tileB origin (by positivity)
    (fun p hp q hq ↦ (hA p hp q hq).trans_lt hstrict)
    (fun p hp q hq ↦ (hB p hp q hq).trans_lt hstrict)

end Lorentz.Geometry
