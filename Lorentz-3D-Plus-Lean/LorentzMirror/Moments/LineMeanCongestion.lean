import LorentzMirror.Moments.IntervalCongestion
import LorentzMirror.Moments.MarkedEnumeration
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)

local notation "core" => V.retainedCore ω mark corners hcell

/-- The total energy between successive marks on all complete lines
is bounded by the actual cut energy. -/
theorem actualLineConsecutiveDrops_charge {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (u : V.Interior ω core → ℝ) {C : ℝ}
    (budget : V.LineJumpBudget ω mark corners hcell u C) :
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    (∑ i, ∑ j : Fin (m i), (value i j.succ - value i j.castSucc) ^ 2) ≤
      4 * C := by
  classical
  intro point value
  let J := Σ i : F, Fin (m i)
  let : Fintype J := inferInstanceAs (Fintype (Σ i : F, Fin (m i)))
  choose N idx h starts ends using fun q : J =>
    lineMarks_consecutiveInterval (line q.1) ω mark blank (hcard q.1) q.2
  have hstart : Function.Injective (fun q : J => (corner q.1, line q.1, idx q 0)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hq
    have hij : i = j := unique (Prod.ext (congrArg (fun p : Site d × CellLine d B × Fin B => p.1) hq)
      (congrArg (fun p : Site d × CellLine d B × Fin B => p.2.1) hq))
    subst j
    have hk := congrArg (fun p => p.2.2) hq
    dsimp only at hk
    rw [starts, starts] at hk
    exact congrArg (Sigma.mk i) (Fin.castSucc_injective _ ((point i).injective hk))
  have hend : Function.Injective (fun q : J => (corner q.1, line q.1, idx q (N q + 1))) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hq
    have hij : i = j := unique (Prod.ext (congrArg (fun p : Site d × CellLine d B × Fin B => p.1) hq)
      (congrArg (fun p : Site d × CellLine d B × Fin B => p.2.1) hq))
    subst j
    have hk := congrArg (fun p => p.2.2) hq
    dsimp only at hk
    rw [ends, ends] at hk
    exact congrArg (Sigma.mk i) (Fin.succ_injective _ ((point i).injective hk))
  have henergy : (∑ i, ∑ j : Fin (m i), (value i j.succ - value i j.castSucc) ^ 2) ≤
      4 * C := by
    have hs := V.retainedIntervals_comparison_charge ω mark corners hcell
      (fun q : J => corner q.1) (fun q => mem q.1) disjoint (fun q => line q.1)
      (fun q => complete q.1) N idx h hstart hend u budget.selected C budget.charge
      (fun q => budget.consecutive _ (mem q.1) _ (complete q.1) (N q) (idx q) (h q))
    dsimp only at hs
    simp only [V.activeTail_lineMarkJump, DirectedNetwork.zeroExtend_inl, starts, ends] at hs
    rw [Fintype.sum_sigma] at hs
    refine le_trans ?_ hs
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact le_of_eq (sub_sq_comm _ _)
  exact henergy

theorem actualLineConsecutiveDrops_comparison_sum {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    (∑ i, ∑ j : Fin (m i), (value i j.succ - value i j.castSucc) ^ 2) ≤
      4 * (V.directed ω core O).energy u := by
  exact V.actualLineConsecutiveDrops_charge ω mark corners hcell corner mem disjoint line unique complete
    blank m hcard u (V.totalLineJumpBudget ω mark corners hcell O u)

/-- Compare actual marked core values to their complete-line means across
all the retained cells simultaneously. The same global energy pays for
all directions, with congestion controlled at the physical ports. -/
theorem actualLineMeans_charge {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (u : V.Interior ω core → ℝ) {C : ℝ}
    (budget : V.LineJumpBudget ω mark corners hcell u C) :
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    (∑ i, ∑ j, (value i j - (∑ k, value i k) / (m i + 1 : ℝ)) ^ 2) ≤
      4 * (M : ℝ) * (M + 1 : ℝ) * C := by
  classical
  intro point value
  have henergy := V.actualLineConsecutiveDrops_charge ω mark corners hcell
    corner mem disjoint line unique complete blank m hcard u budget
  let cost (i : F) := ∑ j : Fin (m i), (value i j.succ - value i j.castSucc) ^ 2
  have hlocal (i : F) (j : Fin (m i + 1)) :
      (value i j - (∑ k, value i k) / (m i + 1 : ℝ)) ^ 2 ≤ (m i : ℝ) * cost i := by
    let v (k : ℕ) := if hk : k < m i + 1 then value i ⟨k, hk⟩ else 0
    have hv (k : Fin (m i + 1)) : v k = value i k := dite_eq_left k.isLt
    have hcomp := line_sq_mean_deviation_le (m i) v (i := j.val) (Nat.le_of_lt_succ j.isLt)
    rw [hv j, ← Fin.sum_univ_eq_sum_range v,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => (v (k + 1) - v k) ^ 2)] at hcomp
    have he : ∀ k : Fin (m i), (v (k.val + 1) - v k.val) ^ 2 =
        (value i k.succ - value i k.castSucc) ^ 2 := fun k => by rw [← hv k.succ, ← hv k.castSucc]; rfl
    simpa only [cost, hv, he] using hcomp
  calc
    _ ≤ ∑ i, ∑ _ : Fin (m i + 1), (M : ℝ) * cost i := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun j _ => (hlocal i j).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ ∑ i, ((M : ℝ) * (M + 1)) * cost i := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      have hc : 0 ≤ (M : ℝ) * cost i := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hmi : (m i : ℝ) + 1 ≤ M + 1 := by exact_mod_cast Nat.add_le_add_right (hm i) 1
      calc
        _ ≤ ((M : ℝ) + 1) * ((M : ℝ) * cost i) := mul_le_mul_of_nonneg_right hmi hc
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left henergy (show 0 ≤ (M : ℝ) * (M + 1) by positivity)
      linarith only [h]

/-- The comparison with all actual cut jumps charged. -/
theorem actualLineMeans_comparison_sum {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    (∑ i, ∑ j, (value i j - (∑ k, value i k) / (m i + 1 : ℝ)) ^ 2) ≤
      4 * (M : ℝ) * (M + 1 : ℝ) * (V.directed ω core O).energy u := by
  exact V.actualLineMeans_charge ω mark corners hcell corner mem disjoint line unique complete
    blank m hcard M hm u (V.totalLineJumpBudget ω mark corners hcell O u)

/-- Selecting one mark per complete line costs one factor of the
line's mark cap when comparing to the line mean. This is the factor
needed for averages over a shared face. -/
theorem actualLineSelectedMeans_charge {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (chosen : ∀ i, Fin (m i + 1))
    (u : V.Interior ω core → ℝ) {C : ℝ}
    (budget : V.LineJumpBudget ω mark corners hcell u C) :
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    (∑ i, (value i (chosen i) - (∑ k, value i k) / (m i + 1 : ℝ)) ^ 2) ≤
      4 * (M : ℝ) * C := by
  classical
  intro point value
  have henergy := V.actualLineConsecutiveDrops_charge ω mark corners hcell
    corner mem disjoint line unique complete blank m hcard u budget
  let cost (i : F) := ∑ j : Fin (m i), (value i j.succ - value i j.castSucc) ^ 2
  have hlocal (i : F) (j : Fin (m i + 1)) :
      (value i j - (∑ k, value i k) / (m i + 1 : ℝ)) ^ 2 ≤ (m i : ℝ) * cost i := by
    let v (k : ℕ) := if hk : k < m i + 1 then value i ⟨k, hk⟩ else 0
    have hv (k : Fin (m i + 1)) : v k = value i k := dite_eq_left k.isLt
    have hcomp := line_sq_mean_deviation_le (m i) v (i := j.val) (Nat.le_of_lt_succ j.isLt)
    rw [hv j, ← Fin.sum_univ_eq_sum_range v,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => (v (k + 1) - v k) ^ 2)] at hcomp
    have he : ∀ k : Fin (m i), (v (k.val + 1) - v k.val) ^ 2 =
        (value i k.succ - value i k.castSucc) ^ 2 := fun k => by rw [← hv k.succ, ← hv k.castSucc]; rfl
    simpa only [cost, hv, he] using hcomp
  calc
    _ ≤ ∑ i, (M : ℝ) * cost i := by
      apply Finset.sum_le_sum
      intro i _
      exact (hlocal i (chosen i)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm i)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
      linarith only [h]

/-- The comparison with all actual cut jumps charged. -/
theorem actualLineSelectedMeans_comparison_sum {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (chosen : ∀ i, Fin (m i + 1))
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    (∑ i, (value i (chosen i) - (∑ k, value i k) / (m i + 1 : ℝ)) ^ 2) ≤
      4 * (M : ℝ) * (V.directed ω core O).energy u := by
  exact V.actualLineSelectedMeans_charge ω mark corners hcell corner mem disjoint line unique complete
    blank m hcard M hm chosen u (V.totalLineJumpBudget ω mark corners hcell O u)

/-- Ordered contacts of complete retained lines at actual marks. The graph
energy of their line means is paid by the same global cut energy. Each
marked occurrence meets at most one other line of each transverse axis. -/
theorem actualLineContact_charge {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (u : V.Interior ω core → ℝ) {C : ℝ}
    (budget : V.LineJumpBudget ω mark corners hcell u C) :
    let Occ := Σ i : F, Fin (m i + 1)
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let site := fun a : Occ => (line a.1).site (corner a.1) (point a.1 a.2)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    let mean := fun i => (∑ k, value i k) / (m i + 1 : ℝ)
    let contact := fun a b : Occ =>
      corner a.1 = corner b.1 ∧ site a = site b ∧ (line a.1).axis ≠ (line b.1).axis
    (∑ a : Occ, ∑ b : Occ, if contact a b then (mean a.1 - mean b.1) ^ 2 else 0) ≤
      16 * (d : ℝ) * M * (M + 1 : ℝ) * C := by
  classical
  intro Occ point site value mean contact
  let e (a : Occ) := (value a.1 a.2 - mean a.1) ^ 2
  let fan (a : Occ) := Finset.univ.filter (contact a)
  have hsymm (a b : Occ) : contact a b ↔ contact b a := by
    change (_ = _ ∧ _ = _ ∧ _ ≠ _) ↔ (_ = _ ∧ _ = _ ∧ _ ≠ _)
    exact ⟨fun ⟨hc, hs, ha⟩ => ⟨hc.symm, hs.symm, ha.symm⟩,
      fun ⟨hc, hs, ha⟩ => ⟨hc.symm, hs.symm, ha.symm⟩⟩
  have hfan (a : Occ) : (fan a).card ≤ d := by
    let axis (b : fan a) := (line b.val.1).axis
    have hi : Function.Injective axis := by
      rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ haxis
      have hh := (Finset.mem_filter.mp hj).2
      have hh' := (Finset.mem_filter.mp hj').2
      change corner a.1 = corner i ∧ site a = site ⟨i, j⟩ ∧ _ at hh
      change corner a.1 = corner i' ∧ site a = site ⟨i', j'⟩ ∧ _ at hh'
      have hcorner := hh.1.symm.trans hh'.1
      have hsite := hh.2.1.symm.trans hh'.2.1
      have hline : line i = line i' := CellLine.eq_of_site_eq_of_axis_eq
        (by simpa only [site, hcorner] using hsite) haxis
      have hi' : i = i' := unique (Prod.ext hcorner hline)
      subst i'
      have hpoint : point i j = point i j' :=
        (line i).site_injective (corner i) hsite
      exact Subtype.ext (congrArg (Sigma.mk i) ((point i).injective hpoint))
    have ha := Fintype.card_le_of_injective axis hi
    simpa using ha
  have he (a b : Occ) (h : contact a b) : value a.1 a.2 = value b.1 b.2 := by
    apply congrArg u
    exact Subtype.ext (Subtype.ext h.2.1)
  have hsum (a : Occ) : (∑ b : Occ, if contact a b then e a else 0) ≤ d * e a := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfan a) (sq_nonneg _)
  have hcomm : (∑ a : Occ, ∑ b : Occ, if contact a b then e b else 0) =
      ∑ a : Occ, ∑ b : Occ, if contact a b then e a else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      by_cases h : contact b a
      · simp only [h, (hsymm b a).mp h, ite_true]
      · simp only [h, mt (hsymm a b).mp h, ite_false]
  have hlocal (a b : Occ) :
      (if contact a b then (mean a.1 - mean b.1) ^ 2 else 0) ≤
        2 * (if contact a b then e a else 0) + 2 * (if contact a b then e b else 0) := by
    by_cases hh : contact a b
    · simp only [hh, ite_true, e, he a b hh]
      nlinarith [sq_nonneg (mean a.1 + mean b.1 - 2 * value b.1 b.2)]
    · simp [hh]
  have hs := V.actualLineMeans_charge ω mark corners hcell corner mem disjoint line
    unique complete blank m hcard M hm u budget
  have hs' : (∑ a : Occ, e a) ≤ 4 * (M : ℝ) * (M + 1 : ℝ) * C := by
    rw [Fintype.sum_sigma]
    exact hs
  calc
    _ ≤ ∑ a : Occ, ∑ b : Occ, (2 * (if contact a b then e a else 0) +
        2 * (if contact a b then e b else 0)) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hlocal a b
    _ ≤ 4 * d * ∑ a : Occ, e a := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]
      have he' := Finset.sum_le_sum (s := Finset.univ) fun a _ => hsum a
      rw [← Finset.mul_sum] at he'
      linarith only [he']
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 4 * (d : ℝ) by positivity)
      linarith only [hp]

/-- The comparison with all actual cut jumps charged. -/
theorem actualLineContact_energy_le {F : Type*} [Fintype F]
    (corner : F → Site d) (mem : ∀ i, corner i ∈ corners)
    (disjoint : ∀ c ∈ corners, ∀ c' ∈ corners, c ≠ c' →
      Disjoint (cellSites c B) (cellSites c' B))
    (line : F → CellLine d B) (unique : Function.Injective (fun i => (corner i, line i)))
    (complete : ∀ i, V.CompleteLine ω (hcell (corner i) (mem i)) (line i))
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (m : F → ℕ) (hcard : ∀ i, (lineMarks (c := corner i) (line i) mark).card = m i + 1)
    (M : ℕ) (hm : ∀ i, m i ≤ M)
    (O : V.Orientation ω core) (u : V.Interior ω core → ℝ) :
    let Occ := Σ i : F, Fin (m i + 1)
    let point := fun i => (lineMarks (c := corner i) (line i) mark).orderEmbOfFin (hcard i)
    let site := fun a : Occ => (line a.1).site (corner a.1) (point a.1 a.2)
    let value := fun i j => u (V.markedLineVertex ω mark corners hcell (mem i) (line i) (complete i)
      (point i j) (lineMarks_isMarked (line i) mark (hcard i) j))
    let mean := fun i => (∑ k, value i k) / (m i + 1 : ℝ)
    let contact := fun a b : Occ =>
      corner a.1 = corner b.1 ∧ site a = site b ∧ (line a.1).axis ≠ (line b.1).axis
    (∑ a : Occ, ∑ b : Occ, if contact a b then (mean a.1 - mean b.1) ^ 2 else 0) ≤
      16 * (d : ℝ) * M * (M + 1 : ℝ) * (V.directed ω core O).energy u := by
  exact V.actualLineContact_charge ω mark corners hcell corner mem disjoint line unique complete
    blank m hcard M hm u (V.totalLineJumpBudget ω mark corners hcell O u)

end LorentzMirror.Moments.CutVolume
