module

public import Lorentz.ExposureEntrance
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Lorentz.Exposure

open SimpleGraph
open MeasureTheory
open scoped ENNReal

/-- Corner adjacency of cells on the integer lattice. -/
def entranceCellGraph : SimpleGraph Vertex where
  Adj x y := y - x ∈ square (0, 0) 1 ∧ x ≠ y
  symm := by
    constructor
    intro x y ⟨h, hne⟩
    refine ⟨?_, hne.symm⟩
    rw [mem_square] at h ⊢
    change -1 ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ 1 ∧
      -1 ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ 1 at h
    change -1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ 1 ∧
      -1 ≤ x.2 - y.2 ∧ x.2 - y.2 ≤ 1
    omega
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Every pair of cells is joined by a walk staying inside the given set. -/
def EntranceCellsConnected (s : Finset Vertex) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ p : entranceCellGraph.Walk x y, p.support.toFinset ⊆ s

private theorem cellWalk_exit {x y : Vertex} (p : entranceCellGraph.Walk x y)
    (s : Finset Vertex) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ u ∈ s, ∃ v ∈ p.support, v ∉ s ∧ entranceCellGraph.Adj u v := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y h p ih =>
    by_cases hz : z ∈ s
    · obtain ⟨u, hu, v, hv, hvs, ha⟩ := ih hz hy
      exact ⟨u, hu, v, List.mem_cons_of_mem _ hv, hvs, ha⟩
    · exact ⟨x, hx, z, List.mem_cons_of_mem _ p.start_mem_support, hz, h⟩

/-- A finite corner-connected set can be covered by a closed walk with two
steps per cell after the root. -/
theorem EntranceCellsConnected.closedWalk {s : Finset Vertex}
    (hc : EntranceCellsConnected s) {root : Vertex} (hr : root ∈ s) :
    ∃ p : entranceCellGraph.Walk root root,
      p.support.toFinset = s ∧ p.length = 2 * (s.card - 1) := by
  classical
  have extend (n : ℕ) : ∀ p : entranceCellGraph.Walk root root,
      p.support.toFinset ⊆ s → (s \ p.support.toFinset).card = n →
      ∃ q : entranceCellGraph.Walk root root,
        q.support.toFinset = s ∧ q.length = p.length + 2 * n := by
    induction n with
    | zero =>
      intro p hp hn
      refine ⟨p, Finset.Subset.antisymm hp ?_, by simp⟩
      simpa using Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    | succ n ih =>
      intro p hp hn
      have hpos : 0 < (s \ p.support.toFinset).card := by omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨r, hrs⟩ := hc root hr y (Finset.mem_sdiff.mp hy).1
      have hroot : root ∈ p.support.toFinset :=
        List.mem_toFinset.mpr p.start_mem_support
      obtain ⟨u, hu, v, hv, hvp, huv⟩ :=
        cellWalk_exit r p.support.toFinset hroot (Finset.mem_sdiff.mp hy).2
      have hvs := hrs (List.mem_toFinset.mpr hv)
      obtain ⟨a, b, hab⟩ := Walk.mem_support_iff_exists_append.mp (List.mem_toFinset.mp hu)
      let loop : entranceCellGraph.Walk u u := .cons huv (.cons huv.symm .nil)
      let p' := a.append (loop.append b)
      have supp : p'.support.toFinset = insert v p.support.toFinset := by
        ext z
        simp only [p', List.mem_toFinset, Walk.mem_support_append_iff, loop,
          Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert]
        rw [hab, Walk.mem_support_append_iff]
        have hua : u ∈ a.support := a.end_mem_support
        by_cases h : z = u
        · subst z
          simp [hua]
        · tauto
      have hsubset : p'.support.toFinset ⊆ s := by
        rw [supp, Finset.insert_subset_iff]
        exact ⟨hvs, hp⟩
      have hs : s \ p'.support.toFinset = (s \ p.support.toFinset).erase v := by
        ext z
        simp [supp, and_left_comm, not_or]
      have hn' : (s \ p'.support.toFinset).card = n := by
        rw [hs, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvs, hvp⟩), hn]
        simp
      obtain ⟨q, hq, hl⟩ := ih p' hsubset hn'
      refine ⟨q, hq, ?_⟩
      have hlen : p'.length = p.length + 2 := by
        simp [p', loop, Walk.length_append, Walk.length_cons, hab]
        omega
      omega
  let base : entranceCellGraph.Walk root root := .nil
  have hs : base.support.toFinset ⊆ s := by simpa [base]
  obtain ⟨q, hq, hl⟩ := extend _ base hs rfl
  refine ⟨q, hq, ?_⟩
  simpa [base, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hr] using hl

/-- All cell sets that can be visited by a walk of a given length from
one root. The finite enumeration also allows a stationary step. -/
noncomputable def cellWalkFootprints (root : Vertex) : ℕ → Finset (Finset Vertex)
  | 0 => {{root}}
  | n + 1 => (square root 1).biUnion fun next ↦
      (cellWalkFootprints next n).image (insert root)

private theorem entranceCellGraph_adj_mem_square {x y : Vertex}
    (h : entranceCellGraph.Adj x y) : y ∈ square x 1 := by
  have hd := (mem_square (0, 0) (y - x) 1).mp h.1
  rw [mem_square]
  change -1 ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ 1 ∧ -1 ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ 1 at hd
  omega

theorem cellWalkFootprints_mem {x y : Vertex} (p : entranceCellGraph.Walk x y) :
    p.support.toFinset ∈ cellWalkFootprints x p.length := by
  classical
  induction p with
  | nil => simp [cellWalkFootprints]
  | @cons x z y h p ih =>
    rw [Walk.length_cons, cellWalkFootprints]
    refine Finset.mem_biUnion.mpr ⟨z, entranceCellGraph_adj_mem_square h, ?_⟩
    exact Finset.mem_image.mpr ⟨p.support.toFinset, ih, by simp⟩

theorem card_cellWalkFootprints (root : Vertex) (n : ℕ) :
    (cellWalkFootprints root n).card ≤ 9 ^ n := by
  classical
  induction n generalizing root with
  | zero => simp [cellWalkFootprints]
  | succ n ih =>
    rw [cellWalkFootprints]
    calc
      _ ≤ ∑ next ∈ square root 1, ((cellWalkFootprints next n).image (insert root)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _next ∈ square root 1, 9 ^ n :=
        Finset.sum_le_sum fun next _ ↦ Finset.card_image_le.trans (ih next)
      _ = _ := by
        have hc : (square root 1).card = 9 := by
          rw [square, Finset.card_product, Int.card_Icc, Int.card_Icc]
          have hx : (root.1 + 1 + 1 - (root.1 - 1)).toNat = 3 := by omega
          have hy : (root.2 + 1 + 1 - (root.2 - 1)).toNat = 3 := by omega
          simp [hx, hy]
        simp [hc, pow_succ, Nat.mul_comm]

/-- Connected nonempty sets of a fixed size inside the test region. -/
noncomputable def connectedEntranceCells (domain : Finset Vertex) (j : ℕ) :
    Finset (Finset Vertex) :=
  open Classical in domain.powersetCard j |>.filter EntranceCellsConnected

theorem mem_connectedEntranceCells {s domain : Finset Vertex} {j : ℕ} :
    s ∈ connectedEntranceCells domain j ↔
      s ⊆ domain ∧ s.card = j ∧ EntranceCellsConnected s := by
  classical
  simp [connectedEntranceCells, and_assoc]

/-- The required exponential count uses a walk with two steps per edge of
a spanning tree and nine possible moves at each step. -/
theorem card_connectedEntranceCells (domain : Finset Vertex) {j : ℕ} (hj : 0 < j) :
    (connectedEntranceCells domain j).card ≤ domain.card * 9 ^ (2 * (j - 1)) := by
  classical
  calc
    _ ≤ (domain.biUnion (fun x ↦ cellWalkFootprints x (2 * (j - 1)))).card := by
      apply Finset.card_le_card
      intro s h
      obtain ⟨hs, hc, hconn⟩ := mem_connectedEntranceCells.mp h
      obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.mp (by simpa [hc] using hj)
      obtain ⟨p, hp, hl⟩ := hconn.closedWalk hx
      exact Finset.mem_biUnion.mpr ⟨x, hs hx, by simpa [hp, hl, hc] using cellWalkFootprints_mem p⟩
    _ ≤ ∑ x ∈ domain, (cellWalkFootprints x (2 * (j - 1))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ domain, 9 ^ (2 * (j - 1)) :=
      Finset.sum_le_sum fun x _ ↦ card_cellWalkFootprints x _
    _ = _ := by simp

/-- A residue class modulo 21 in cell units has disjoint radius-ten
neighborhoods. -/
def entranceCellColor (x : Vertex) : Vertex := (x.1 % 21, x.2 % 21)

private abbrev entranceCellPalette : Finset Vertex :=
  (Finset.Icc (0 : ℤ) 20) ×ˢ (Finset.Icc (0 : ℤ) 20)

private theorem entranceCellColor_mem (x : Vertex) :
    entranceCellColor x ∈ entranceCellPalette := by
  simp [entranceCellColor, Int.emod_nonneg, show (21 : ℤ) ≠ 0 by norm_num]
  omega

/-- A color class within any prescribed set of bad cells accounts for
at least the integer quotient by 441. -/
theorem exists_entranceCellColor_subset (s : Finset Vertex) :
    ∃ (c : Vertex) (t : Finset Vertex), t ⊆ s ∧
      (∀ x ∈ t, entranceCellColor x = c) ∧ s.card < 441 * (t.card + 1) := by
  classical
  have hcard : entranceCellPalette.card = 441 := by
    rw [Finset.card_product, Int.card_Icc]
    decide
  obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := entranceCellColor) (s := s) (t := entranceCellPalette)
    (n := s.card / 441) (fun x _ ↦ entranceCellColor_mem x)
    (by simp) (by rw [hcard]; omega)
  refine ⟨c, s.filter (fun x ↦ entranceCellColor x = c), Finset.filter_subset _ _, ?_, ?_⟩
  · exact fun x hx ↦ (Finset.mem_filter.mp hx).2
  · omega

private theorem same_residue_eq_of_close {x y : ℤ} (hc : x % 21 = y % 21)
    (hl : -20 ≤ x - y) (hu : x - y ≤ 20) : x = y := by
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc
  omega

/-- Distinct same-color cells have disjoint physical neighborhoods at the
radius used for the good-cell tests. -/
theorem entranceCellColor_disjoint {origin x y : Vertex} {step : ℕ} (ht : 0 < step)
    (hc : entranceCellColor x = entranceCellColor y) (hne : x ≠ y) :
    Disjoint (square (entranceCellCenter origin step x) (10 * step))
      (square (entranceCellCenter origin step y) (10 * step)) := by
  rw [Finset.disjoint_left]
  intro v hx hy
  rw [mem_square] at hx hy
  simp only [entranceCellCenter, Nat.cast_mul, Nat.cast_ofNat] at hx hy
  have hstep : (0 : ℤ) < step := by exact_mod_cast ht
  have coordinate (a b c z : ℤ)
      (ha : c + (step : ℤ) * a - 10 * step ≤ z ∧ z ≤ c + (step : ℤ) * a + 10 * step)
      (hb : c + (step : ℤ) * b - 10 * step ≤ z ∧ z ≤ c + (step : ℤ) * b + 10 * step)
      (hm : a % 21 = b % 21) : a = b := by
    refine same_residue_eq_of_close hm ?_ ?_
    · by_contra! h
      have hpos := mul_pos hstep (show 0 < b - a - 20 by omega)
      nlinarith only [ha.1, hb.2, ha.2, hb.1, hpos]
    · by_contra! h
      have hpos := mul_pos hstep (show 0 < a - b - 20 by omega)
      nlinarith only [ha.1, hb.2, hpos]
  exact hne (Prod.ext
    (coordinate x.1 y.1 origin.1 v.1 ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ (congrArg Prod.fst hc))
    (coordinate x.2 y.2 origin.2 v.2 hx.2.2 hy.2.2 (congrArg Prod.snd hc)))

/-- Some connected set of size `j` has at least half its cells bad. -/
noncomputable def badConnectedCellEvent {Ω : Type*} (bad : Vertex → Set Ω)
    (domain : Finset Vertex) (j : ℕ) : Set Ω :=
  ⋃ s ∈ connectedEntranceCells domain j,
    ⋃ b ∈ s.powerset.filter (fun b ↦ j ≤ 2 * b.card), ⋂ x ∈ b, bad x

/-- The separated test input is needed only for one residue class of
any proposed bad half. The losses of 441 colors and a factor two for
choosing a bad half give the exponent offset 882. -/
theorem measure_badConnectedCellEvent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Vertex → Set Ω) (domain : Finset Vertex)
    {θ : ℝ≥0∞} (hθ : θ ≤ 1) {j : ℕ} (hj : 0 < j)
    (hsep : ∀ (c : Vertex) (b : Finset Vertex), b ⊆ domain →
      (∀ x ∈ b, entranceCellColor x = c) →
        μ (⋂ x ∈ b, bad x) ≤ (θ ^ 882) ^ b.card) :
    μ (badConnectedCellEvent bad domain j) ≤
      (domain.card : ℝ≥0∞) * 162 ^ j * θ ^ (j - 882) := by
  classical
  let C := connectedEntranceCells domain j
  let halves (s : Finset Vertex) := s.powerset.filter (fun b ↦ j ≤ 2 * b.card)
  have hb (s : Finset Vertex) (hs : s ∈ C) (b : Finset Vertex) (hb : b ∈ halves s) :
      μ (⋂ x ∈ b, bad x) ≤ θ ^ (j - 882) := by
    have hh := (Finset.mem_filter.mp hb).2
    have hbs := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
    obtain ⟨c, b', hsub, hc, hcard⟩ := exists_entranceCellColor_subset b
    calc
      μ (⋂ x ∈ b, bad x) ≤ μ (⋂ x ∈ b', bad x) := by
        apply measure_mono
        intro ω hω
        exact Set.mem_iInter.mpr fun x ↦ Set.mem_iInter.mpr fun hx ↦
          Set.mem_iInter.mp (Set.mem_iInter.mp hω x) (hsub hx)
      _ ≤ (θ ^ 882) ^ b'.card :=
        hsep c b' (hsub.trans (hbs.trans (mem_connectedEntranceCells.mp hs).1)) hc
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right_of_le_one' hθ (by omega)
  have hhalf (s : Finset Vertex) (hs : s ∈ C) :
      μ (⋃ b ∈ halves s, ⋂ x ∈ b, bad x) ≤ 2 ^ j * θ ^ (j - 882) := by
    calc
      _ ≤ ∑ b ∈ halves s, μ (⋂ x ∈ b, bad x) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ halves s, θ ^ (j - 882) :=
        Finset.sum_le_sum fun b hb' ↦ hb s hs b hb'
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcount : (halves s).card ≤ 2 ^ s.card :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset s)
        rw [(mem_connectedEntranceCells.mp hs).2.1] at hcount
        have hcount' : ((halves s).card : ℝ≥0∞) ≤ 2 ^ j := by exact_mod_cast hcount
        gcongr
  have hcard : (C.card : ℝ≥0∞) ≤ (domain.card : ℝ≥0∞) * 81 ^ j := by
    have h : C.card ≤ domain.card * 81 ^ j := by
      refine (card_connectedEntranceCells domain hj).trans ?_
      rw [pow_mul, show (9 : ℕ) ^ 2 = 81 by decide]
      exact Nat.mul_le_mul_left _ (pow_le_pow_right' (by decide : (1 : ℕ) ≤ 81)
        (Nat.sub_le j 1))
    exact_mod_cast h
  change μ (⋃ s ∈ C, ⋃ b ∈ halves s, ⋂ x ∈ b, bad x) ≤ _
  calc
    _ ≤ ∑ s ∈ C, μ (⋃ b ∈ halves s, ⋂ x ∈ b, bad x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ C, 2 ^ j * θ ^ (j - 882) :=
      Finset.sum_le_sum hhalf
    _ ≤ ((domain.card : ℝ≥0∞) * 81 ^ j) * (2 ^ j * θ ^ (j - 882)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by
      rw [show (162 : ℝ≥0∞) = 81 * 2 by norm_num, mul_pow]
      simp only [mul_assoc]

/-- A connected occupation of size at least `882 + m` is exceptional with
probability bounded by a geometric tail. The test margins make the estimate
uniform in the number of cells in the region. -/
theorem measure_badConnectedCellEvent_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Vertex → Set Ω) (domain : Finset Vertex) (m : ℕ)
    (hsep : ∀ (c : Vertex) (b : Finset Vertex), b ⊆ domain →
      (∀ x ∈ b, entranceCellColor x = c) →
        μ (⋂ x ∈ b, bad x) ≤ (((324 : ℝ≥0∞)⁻¹) ^ 882) ^ b.card) :
    μ (⋃ n : ℕ, badConnectedCellEvent bad domain (882 + m + n)) ≤
      (domain.card : ℝ≥0∞) * 162 ^ 882 * (2 : ℝ≥0∞)⁻¹ ^ m * 2 := by
  have hθ : (324 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
  have hstep : (162 : ℝ≥0∞) * (324 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (324 : ℝ≥0∞) = 2 * 162 by norm_num]
    rw [ENNReal.mul_inv (by norm_num) (by norm_num)]
    rw [← mul_assoc, mul_comm (162 : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  calc
    _ ≤ ∑' n : ℕ, μ (badConnectedCellEvent bad domain (882 + m + n)) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ((domain.card : ℝ≥0∞) * 162 ^ 882 * (2 : ℝ≥0∞)⁻¹ ^ m) *
        ((2 : ℝ≥0∞)⁻¹ ^ n) := by
      refine ENNReal.tsum_le_tsum fun n ↦ (measure_badConnectedCellEvent μ bad domain hθ
        (by omega : 0 < 882 + m + n) hsep).trans_eq ?_
      rw [show 882 + m + n - 882 = m + n by omega,
        show 882 + m + n = 882 + (m + n) by omega, pow_add 162 882,
        mul_assoc, mul_assoc, ← mul_pow, hstep, pow_add, ← mul_assoc, ← mul_assoc]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      congr 1
      rw [show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by norm_num]
      simp

end Lorentz.Exposure
