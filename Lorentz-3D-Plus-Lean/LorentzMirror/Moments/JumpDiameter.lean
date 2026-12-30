import LorentzMirror.Moments.JumpSlabs
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace LorentzMirror.Moments

variable {d : ℕ}

/-- The first prefix with a specified positive coordinate diameter
has exactly that diameter. One endpoint of an attaining
coordinate difference is its last physical site. -/
theorem first_diameter_prefix (x : ℕ → Site d) (n : ℕ) {s : ℤ} (hs : 0 < s)
    (hstep : ∀ t < n, ∀ i : Fin d, x t i - 1 ≤ x (t + 1) i ∧ x (t + 1) i ≤ x t i + 1)
    (hlong : ∃ a ≤ n, ∃ b ≤ n, ∃ i : Fin d, s ≤ x b i - x a i) :
    ∃ r ≤ n, (∀ a ≤ r, ∀ b ≤ r, ∀ i : Fin d, x b i - x a i ≤ s) ∧
      ∃ l < r, ∃ i : Fin d, x r i - x l i = s ∨ x l i - x r i = s := by
  classical
  let exceeds (r : ℕ) : Prop := ∃ a ≤ r, ∃ b ≤ r, ∃ i : Fin d, s ≤ x b i - x a i
  have hex : ∃ r, exceeds r := ⟨n, hlong⟩
  let r := Nat.find hex
  have hrn : r ≤ n := Nat.find_min' hex hlong
  have hcross : exceeds r := Nat.find_spec hex
  have hrpos : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    obtain ⟨a, ha, b, hb, i, hi⟩ := hcross
    have ha' : a = 0 := by omega
    have hb' : b = 0 := by omega
    subst a
    subst b
    omega
  have hbefore (a b : ℕ) (ha : a < r) (hb : b < r) (i : Fin d) : x b i - x a i < s := by
    by_contra! hi
    exact Nat.find_min hex (show r - 1 < r by omega)
      ⟨a, by omega, b, by omega, i, hi⟩
  have hstep' (i : Fin d) : x (r - 1) i - 1 ≤ x r i ∧ x r i ≤ x (r - 1) i + 1 := by
    have h := hstep (r - 1) (by omega) i
    rwa [show r - 1 + 1 = r by omega] at h
  have hupper (a : ℕ) (ha : a ≤ r) (b : ℕ) (hb : b ≤ r) (i : Fin d) : x b i - x a i ≤ s := by
    rcases eq_or_lt_of_le ha with rfl | ha
    · rcases eq_or_lt_of_le hb with rfl | hb
      · omega
      · have h := hbefore (r - 1) b (by omega) hb i
        have h' := (hstep' i).1
        omega
    · rcases eq_or_lt_of_le hb with rfl | hb
      · have h := hbefore a (r - 1) ha (by omega) i
        have h' := (hstep' i).2
        omega
      · exact (hbefore a b ha hb i).le
  refine ⟨r, hrn, hupper, ?_⟩
  obtain ⟨a, ha, b, hb, i, hi⟩ := hcross
  have hval := le_antisymm (hupper a ha b hb i) hi
  rcases eq_or_lt_of_le ha with rfl | ha
  · have hb' : b < r := by
      by_contra! hn
      have he : b = r := by omega
      rw [he] at hi
      omega
    exact ⟨b, hb', i, Or.inr hval⟩
  · have hb' : b = r := by
      by_contra! hn
      exact (not_le_of_gt (hbefore a b ha (by omega) i)) hi
    subst b
    exact ⟨a, ha, i, Or.inl hval⟩

/-- Integer cell index at positive side length, relative to the
physical lattice anchor. -/
def latticeCellIndex (anchor : Site d) (w : ℤ) (x : Site d) : Site d :=
  fun i => (x i - anchor i) / w

private theorem floor_diff_le_one {a b w : ℤ} (hw : 0 < w) (h : b - a ≤ w) :
    b / w ≤ a / w + 1 := by
  have he : b ≤ a + w := by omega
  calc
    _ ≤ (a + w) / w := Int.ediv_le_ediv hw he
    _ = _ := by rw [Int.add_ediv_of_dvd_right (dvd_refl w), Int.ediv_self hw.ne']

/-- Sites within one tile width in either direction have tile indices
within one in that direction. The proof uses signed integer division. -/
theorem latticeCellIndex_near (anchor x y : Site d) {w : ℤ} (hw : 0 < w) (i : Fin d)
    (hxy : x i - y i ≤ w) (hyx : y i - x i ≤ w) :
    latticeCellIndex anchor w x i - 1 ≤ latticeCellIndex anchor w y i ∧
      latticeCellIndex anchor w y i ≤ latticeCellIndex anchor w x i + 1 := by
  have h₁ := floor_diff_le_one hw (a := y i - anchor i) (b := x i - anchor i) (by omega)
  have h₂ := floor_diff_le_one hw (a := x i - anchor i) (b := y i - anchor i) (by omega)
  exact ⟨by dsimp [latticeCellIndex] at *; omega, h₂⟩

/-- A finite lattice trail of site diameter at most one cell side
visits at most (3^d) grid cells. The anchor and side are arbitrary
and include the centered hierarchy tiling. -/
theorem visited_lattice_cells_card (anchor : Site d) (w : ℤ) (hw : 0 < w)
    {T : Type*} (visits : Finset T) (site : T → Site d) (t₀ : T) (ht₀ : t₀ ∈ visits)
    (hdiam : ∀ t ∈ visits, ∀ u ∈ visits, ∀ i : Fin d, site t i - site u i ≤ w) :
    (visits.image (fun t => latticeCellIndex anchor w (site t))).card ≤ 3 ^ d := by
  classical
  let cells := visits.image (fun t => latticeCellIndex anchor w (site t))
  let base := latticeCellIndex anchor w (site t₀)
  have hb (c : cells) (i : Fin d) : base i - 1 ≤ c.val i ∧ c.val i ≤ base i + 1 := by
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp c.property
    rw [← he]
    exact latticeCellIndex_near anchor (site t₀) (site t) hw i
      (hdiam t₀ ht₀ t ht i) (hdiam t ht t₀ ht₀ i)
  let tag (c : cells) (i : Fin d) : Fin 3 :=
    ⟨(c.val i - base i + 1).toNat, by have h := hb c i; omega⟩
  have hi : Function.Injective tag := by
    intro c c' h
    apply Subtype.ext
    funext i
    have hh := congrArg (fun f : Fin d → Fin 3 => (f i).val) h
    change (c.val i - base i + 1).toNat = (c'.val i - base i + 1).toNat at hh
    have h₁ := hb c i
    have h₂ := hb c' i
    omega
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective tag hi

namespace CutVolume

variable (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Trim a prefix of an actual jump to the first appearance of a
prescribed diameter. The result is a contiguous physical subroute. -/
theorem jump_first_diameter_prefix (e : V.Jump ω core) (k n : ℕ) {s : ℤ} (hs : 0 < s) :
    let A := V.alternating ω core
    let x := fun j => V.dartSite (A.step^[k + j] e.val).val
    (∃ a ≤ n, ∃ b ≤ n, ∃ i : Fin d, s ≤ x b i - x a i) →
    ∃ r ≤ n, (∀ a ≤ r, ∀ b ≤ r, ∀ i : Fin d, x b i - x a i ≤ s) ∧
      ∃ l < r, ∃ i : Fin d, x r i - x l i = s ∨ x l i - x r i = s := by
  intro A x h
  exact first_diameter_prefix x n hs
    (fun t _ i => by simpa only [x, Nat.add_assoc] using V.jumpSite_step_bounds ω core e i (k + t)) h

end CutVolume
end LorentzMirror.Moments
