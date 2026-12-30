import LorentzMirror.Moments.JumpStraightPieces
import LorentzMirror.Moments.PhysicalJumpHierarchy

open scoped BigOperators Classical
open LorentzMirror.Moments.CutVolume.RouteSection (tileLower)

namespace LorentzMirror.Moments

variable {d : ℕ}

/-- The run number of the visit counts the changes before that visit. -/
noncomputable def turnRank (v : ℕ → Port d) (j : ℕ) : ℕ := by
  classical
  exact ((Finset.range j).filter fun i => v (i + 1) ≠ v i).card

theorem turnRank_monotone (v : ℕ → Port d) : Monotone (turnRank v) := by
  intro i j hij
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))

private theorem turnRank_succ_of_change (v : ℕ → Port d) (j : ℕ)
    (h : v (j + 1) ≠ v j) : turnRank v (j + 1) = turnRank v j + 1 := by
  classical
  simp [turnRank, Finset.range_add_one, Finset.filter_insert, h]

/-- Equal turn counts along a physical sequence imply constant signed
direction and an exact axial displacement for the whole interval. -/
theorem same_turnRank_geometry (v : ℕ → Port d) (x : ℕ → Site d) (n : ℕ)
    (hstep : ∀ j < n, x (j + 1) = x j + (v j).displacement)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hr : turnRank v i = turnRank v j) :
    v j = v i ∧ ∀ a : Fin d, x j a = x i a + ((j : ℤ) - i) * (v i).displacement a := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hrj := le_antisymm ((turnRank_monotone v) (Nat.le_succ j)) (by
      rw [← hr]
      exact (turnRank_monotone v) hij)
    have hsame : v (j + 1) = v j := by
      by_contra h
      have hchange := turnRank_succ_of_change v j h
      exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (hrj.trans hchange)
    obtain ⟨hv, hx⟩ := ih (by omega) (hr.trans hrj.symm)
    refine ⟨hsame.trans hv, fun a => ?_⟩
    rw [hstep j (by omega), Pi.add_apply, hv, hx a]
    push_cast
    ring

/-- All visits with the same turn count have constant transverse
coordinates. In a window shorter than a cell side their axial
cell indices are within one of each other. -/
theorem same_turnRank_tile (v : ℕ → Port d) (x : ℕ → Site d) (n B : ℕ)
    (hB : n < B) (hstep : ∀ j < n, x (j + 1) = x j + (v j).displacement)
    (anchor : Site d) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hr : turnRank v i = turnRank v j) :
    v j = v i ∧
      (∀ a ≠ (v i).1, x j a = x i a) ∧
      (latticeCellIndex anchor B (x i) (v i).1 - 1 ≤
        latticeCellIndex anchor B (x j) (v i).1 ∧
        latticeCellIndex anchor B (x j) (v i).1 ≤
          latticeCellIndex anchor B (x i) (v i).1 + 1) ∧
      ((x j (v i).1 = x i (v i).1) → i = j) := by
  obtain ⟨hv, hx⟩ := same_turnRank_geometry v x n hstep hij hjn hr
  refine ⟨hv, fun a ha => by simp [hx a, Port.displacement, ha], ?_, ?_⟩
  · apply latticeCellIndex_near anchor (x i) (x j) (by omega)
    all_goals
      have ha := hx (v i).1
      cases hsign : (v i).2 <;> simp [Port.displacement, hsign] at ha <;> omega
  · intro he
    have ha := hx (v i).1
    cases hsign : (v i).2 <;> simp [Port.displacement, hsign] at ha <;> omega

/-- Each lattice site has a unique remainder in its elementary cell. -/
def latticeOffset (anchor x : Site d) (B : ℕ) [NeZero B] (i : Fin d) : Fin B :=
  ⟨((x i - anchor i) % (B : ℤ)).toNat, by
    have hB : 0 < (B : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
    have h := Int.emod_lt_of_pos (x i - anchor i) hB
    omega⟩

theorem latticeOffset_eq (anchor x : Site d) (B : ℕ) [NeZero B] (i : Fin d) :
    tileLower anchor B (latticeCellIndex anchor B x) i + (latticeOffset anchor x B i : ℤ) =
      x i := by
  have hB : 0 < (B : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hnon := Int.emod_nonneg (x i - anchor i) hB.ne'
  have he := Int.emod_add_mul_ediv (x i - anchor i) (B : ℤ)
  change anchor i + (x i - anchor i) / (B : ℤ) * B +
    (((x i - anchor i) % (B : ℤ)).toNat : ℤ) = x i
  rw [Int.toNat_of_nonneg hnon, mul_comm]
  omega

/-- Rank counts changes entirely within the finite interval. -/
theorem turnRank_eq_changes (v : ℕ → Port d) (n : ℕ) :
    turnRank v n =
      (Finset.univ.filter (fun j : Fin n => v (j.val + 1) ≠ v j.val)).card := by
  classical
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : ((Finset.univ : Finset (Fin n)).filter
      (fun j => v (j.val + 1) ≠ v j.val)).map emb =
      (Finset.range n).filter (fun j => v (j + 1) ≠ v j) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
    · rintro ⟨hj, hv⟩
      exact ⟨⟨j, hj⟩, hv, rfl⟩
  rw [turnRank, ← hmap, Finset.card_map]

/-- A run is split only when its axial cell index changes. -/
noncomputable def straightPieceKey (anchor : Site d) (B : ℕ)
    (v : ℕ → Port d) (x : ℕ → Site d) (j : ℕ) : ℕ × ℤ :=
  (turnRank v j, latticeCellIndex anchor B (x j) (v j).1)

/-- On a window shorter than a cell side, each turn rank contributes
at most two pieces. Equal keys give fixed transverse coordinates,
a common cell, and injectivity of the axial coordinate. -/
theorem straightPieceKey_partition (anchor : Site d) (B n M : ℕ) (hB : n < B)
    (v : ℕ → Port d) (x : ℕ → Site d)
    (hstep : ∀ j < n, x (j + 1) = x j + (v j).displacement)
    (hM : turnRank v n ≤ M) :
    let key := straightPieceKey anchor B v x
    ((Finset.univ : Finset (Fin (n + 1))).image (fun j => key j.val)).card ≤ 2 * (M + 1) ∧
    ∀ i j : Fin (n + 1), key i.val = key j.val →
      v i.val = v j.val ∧ (∀ a ≠ (v i.val).1, x i.val a = x j.val a) ∧
      latticeCellIndex anchor B (x i.val) = latticeCellIndex anchor B (x j.val) ∧
      (x i.val (v i.val).1 = x j.val (v i.val).1 → i = j) := by
  classical
  intro key
  have hordered (i j : Fin (n + 1)) (hij : i ≤ j)
      (hr : (key i.val).1 = (key j.val).1) :
      v j.val = v i.val ∧ (∀ a ≠ (v i.val).1, x j.val a = x i.val a) ∧
      (key i.val).2 - 1 ≤ (key j.val).2 ∧ (key j.val).2 ≤ (key i.val).2 + 1 ∧
      (x j.val (v i.val).1 = x i.val (v i.val).1 → i = j) := by
    obtain ⟨hv, hx, hb, hne⟩ := same_turnRank_tile v x n B hB hstep anchor
      (show i.val ≤ j.val from hij) (by omega) hr
    exact ⟨hv, hx, by simpa [key, straightPieceKey, hv] using hb.1,
      by simpa [key, straightPieceKey, hv] using hb.2, fun h => Fin.ext (hne h)⟩
  have hclose (i j : Fin (n + 1)) (hr : (key i.val).1 = (key j.val).1) :
      (key j.val).2 ≤ (key i.val).2 + 1 := by
    rcases le_total i j with h | h
    · exact (hordered i j h hr).2.2.2.1
    · have hh := (hordered j i h hr.symm).2.2.1
      omega
  have hline (i j : Fin (n + 1)) (hij : i ≤ j) (hk : key i.val = key j.val) :
      v i.val = v j.val ∧ (∀ a ≠ (v i.val).1, x i.val a = x j.val a) ∧
      latticeCellIndex anchor B (x i.val) = latticeCellIndex anchor B (x j.val) ∧
      (x i.val (v i.val).1 = x j.val (v i.val).1 → i = j) := by
    obtain ⟨hv, hx, _, _, hi⟩ := hordered i j hij (congrArg Prod.fst hk)
    refine ⟨hv.symm, fun a ha => (hx a ha).symm, ?_, fun he => hi he.symm⟩
    funext a
    by_cases ha : a = (v i.val).1
    · subst a
      simpa [key, straightPieceKey, hv] using congrArg Prod.snd hk
    · simp [latticeCellIndex, hx a ha]
  refine ⟨?_, fun i j hk => ?_⟩
  · let pieces := (Finset.univ : Finset (Fin (n + 1))).image (fun j => key j.val)
    have hw (k : pieces) : ∃ j : Fin (n + 1), key j.val = k.val := by
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp k.property
      exact ⟨j, h⟩
    let values (r : ℕ) := ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun j => (key j.val).1 = r)).image (fun j => (key j.val).2)
    have hmem (k : pieces) : k.val.2 ∈ values k.val.1 := by
      obtain ⟨j, hj⟩ := hw k
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, congrArg Prod.fst hj⟩, congrArg Prod.snd hj⟩
    let low (k : pieces) := (values k.val.1).min' ⟨k.val.2, hmem k⟩
    have hb (k : pieces) : low k ≤ k.val.2 ∧ k.val.2 ≤ low k + 1 := by
      refine ⟨Finset.min'_le _ _ (hmem k), ?_⟩
      obtain ⟨i, hi, hmin⟩ := Finset.mem_image.mp
        (Finset.min'_mem (values k.val.1) ⟨k.val.2, hmem k⟩)
      obtain ⟨j, hj⟩ := hw k
      change k.val.2 ≤ (values k.val.1).min' _ + 1
      rw [← hmin, ← congrArg Prod.snd hj]
      exact hclose i j ((Finset.mem_filter.mp hi).2.trans (congrArg Prod.fst hj).symm)
    have hr (k : pieces) : k.val.1 < M + 1 := by
      obtain ⟨j, hj⟩ := hw k
      rw [← congrArg Prod.fst hj]
      exact Nat.lt_succ_of_le (((turnRank_monotone v) (by omega : j.val ≤ n)).trans hM)
    let tag (k : pieces) : Fin (M + 1) × Fin 2 :=
      (⟨k.val.1, hr k⟩, ⟨(k.val.2 - low k).toNat, by have := hb k; omega⟩)
    have hinj : Function.Injective tag := by
      intro a b he
      have h₁ : a.val.1 = b.val.1 := congrArg (fun p : Fin (M + 1) × Fin 2 => p.1.val) he
      have h₂ : (a.val.2 - low a).toNat = (b.val.2 - low b).toNat :=
        congrArg (fun p : Fin (M + 1) × Fin 2 => p.2.val) he
      have hl : low a = low b := by
        unfold low
        congr 1
        exact congrArg values h₁
      apply Subtype.ext
      exact Prod.ext h₁ (by have ha := hb a; have hb' := hb b; omega)
    simpa [pieces, mul_comm] using Fintype.card_le_of_injective tag hinj
  · rcases le_total i j with h | h
    · exact hline i j h hk
    · obtain ⟨hv, hx, hc, hi⟩ := hline j i h hk.symm
      refine ⟨hv.symm, fun a ha => (hx a (by simpa [hv] using ha)).symm, hc.symm, ?_⟩
      intro he
      exact (hi (by simpa [hv] using he.symm)).symm

end LorentzMirror.Moments

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- Before the first stop, every positive index of a jump carries a physical
outward port. Terminal half-bonds can occur only at the starting or stopping
index. -/
theorem route_interior_port (e : V.Jump ω core)
    (i : Fin ((V.alternating ω core).length e)) (hi : 0 < i.val) :
    ∃ a : V.PortAt, V.route ω core e i = .inl a := by
  cases h : V.route ω core e i with
  | inl a => exact ⟨a, rfl⟩
  | inr t =>
    exfalso
    apply (V.alternating ω core).not_stop_of_lt_length e hi i.isLt
    apply Subtype.ext
    change V.exposedTurn ω core (V.route ω core e i) = V.route ω core e i
    rw [h]
    rfl

private theorem route_succ (e : V.Jump ω core) (i : ℕ)
    (hi : i + 1 < (V.alternating ω core).length e) :
    V.route ω core e ⟨i + 1, hi⟩ =
      V.exposedTurn ω core (V.cross (V.route ω core e ⟨i, by omega⟩)) := by
  unfold route
  rw [Function.iterate_succ_apply']
  rfl

/-- Two consecutive physical outward darts are joined by the full elementary
bond, and a blank arrival preserves the signed direction. -/
theorem route_physical_step (e : V.Jump ω core) (i : ℕ)
    (hi : i + 1 < (V.alternating ω core).length e) (a b : V.PortAt)
    (ha : V.route ω core e ⟨i, by omega⟩ = .inl a)
    (hb : V.route ω core e ⟨i + 1, hi⟩ = .inl b) :
    b.1.val = a.1.val + a.2.displacement ∧
      (ω b.1.val = Matching.straight d → b.2 = a.2) := by
  classical
  have hs := V.route_succ ω core e i hi
  rw [ha, hb] at hs
  by_cases hc : V.IsTerminated a
  · rw [cross, dite_eq_left hc] at hs
    cases hs
  · rw [cross, dite_eq_right hc] at hs
    let x : V.PortAt := (⟨a.neighbor, by
      by_contra hn
      exact hc (Or.inl hn)⟩, a.2.opposite)
    change Sum.inl b = V.exposedTurn ω core (.inl x) at hs
    have hsite : b.1.val = a.neighbor := by
      by_cases hx : x.1.val ∈ core
      · simp only [exposedTurn, ite_eq_left hx, Sum.inl.injEq] at hs
        exact congrArg (fun c : V.PortAt => c.1.val) hs
      · simp only [exposedTurn, ite_eq_right hx, scatter, Sum.inl.injEq] at hs
        exact congrArg (fun c : V.PortAt => c.1.val) hs
    refine ⟨hsite, fun hblank => ?_⟩
    have hnot := V.route_interior_not_core ω core e ⟨i + 1, hi⟩ (Nat.succ_pos i) b hb
    rw [hsite] at hnot hblank
    have hnot' : x.1.val ∉ core := hnot
    simp only [exposedTurn, ite_eq_right hnot', scatter, Sum.inl.injEq] at hs
    have hport : b.2 = ω a.neighbor a.2.opposite := congrArg Prod.snd hs
    rw [hport, hblank]
    exact Port.opposite_opposite a.2

variable {V ω core} {e : V.Jump ω core}

/-- The first test controls the possible direction changes of the strict
interior of a physical jump, by counting mark encounters along that interval. -/
theorem strict_interval_turns_le_marks (mark : Site d → Bool)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (s n M : ℕ) (hp : 0 < s)
    (hwithin : s + n < (V.alternating ω core).length e) :
    ∃ a : Fin (n + 1) → V.PortAt,
      (∀ j, V.route ω core e ⟨s + j.val, by have := j.isLt; omega⟩ = .inl (a j)) ∧
      (∀ j : Fin n, (a j.succ).1.val = (a j.castSucc).1.val + (a j.castSucc).2.displacement) ∧
      ((Finset.univ.filter (fun j : Fin n => mark (a j.succ).1.val = true)).card ≤ M →
        (Finset.univ.filter (fun j : Fin n => (a j.succ).2 ≠ (a j.castSucc).2)).card ≤ M) := by
  classical
  let idx (j : Fin (n + 1)) : Fin ((V.alternating ω core).length e) :=
    ⟨s + j.val, (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) s).trans_lt hwithin⟩
  have hport (j : Fin (n + 1)) : ∃ a : V.PortAt, V.route ω core e (idx j) = .inl a :=
    V.route_interior_port ω core e (idx j) (Nat.lt_of_lt_of_le hp (Nat.le_add_right s j.val))
  let a (j : Fin (n + 1)) := (hport j).choose
  have ha (j : Fin (n + 1)) : V.route ω core e (idx j) = .inl (a j) := (hport j).choose_spec
  have hstep (j : Fin n) :
      (a j.succ).1.val = (a j.castSucc).1.val + (a j.castSucc).2.displacement ∧
        (ω (a j.succ).1.val = Matching.straight d → (a j.succ).2 = (a j.castSucc).2) := by
    have hj : j.val < n := j.isLt
    have hnext : s + j.val + 1 < (V.alternating ω core).length e := by omega
    have hs : V.route ω core e ⟨s + j.val + 1, hnext⟩ = .inl (a j.succ) := by
      have he : (⟨s + j.val + 1, hnext⟩ : Fin ((V.alternating ω core).length e)) =
          ⟨s + j.succ.val, by simp only [Fin.val_succ]; omega⟩ := by
        apply Fin.ext
        exact Nat.add_assoc s j.val 1
      rw [he]
      exact ha j.succ
    exact V.route_physical_step ω core e (s + j.val) hnext (a j.castSucc) (a j.succ)
      (ha j.castSucc) hs
  refine ⟨a, ha, fun j => (hstep j).1, fun hM => (Finset.card_le_card ?_).trans hM⟩
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hchange := (Finset.mem_filter.mp hj).2
  cases h : mark (a j.succ).1.val
  · exact (hchange ((hstep j).2 (hblank _ h))).elim
  · rfl

/-- Every strict physical window shorter than one cell side yields a blank
witness after the first and slice tests. The loss is at most two slice
budgets for each run, and all visits are used, including piece ends. -/
theorem retained_leaf_blank_witness {B : ℕ} [NeZero B]
    (mark : Site d → Bool) (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (anchor : Site d) (transverse : Fin d → Fin d)
    (K : ℕ)
    (slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
          V.actualCompleteLines c (hcell c hc) ω)).card ≤ K)
    (e : V.Jump ω (V.retainedCore ω mark corners hcell))
    (s n M : ℕ) (hp : 0 < s) (hB : n < B)
    (hwithin : s + n < (V.alternating ω (V.retainedCore ω mark corners hcell)).length e)
    (firstTest : (Finset.univ.filter (fun j : Fin n =>
      mark (V.dartSite (V.route ω (V.retainedCore ω mark corners hcell) e
        ⟨s + (j.val + 1), by have := j.isLt; omega⟩)) = true)).card ≤ M)
    (hret : ∀ j : Fin (n + 1), tileLower anchor B
      (latticeCellIndex anchor B (V.dartSite (V.route ω (V.retainedCore ω mark corners hcell) e
        ⟨s + j.val, by have := j.isLt; omega⟩))) ∈ corners) :
    ∃ sites : Finset (Site d), sites ⊆ V.sites ∧
      n + 1 ≤ 2 * d * sites.card + (2 * (M + 1)) * K ∧
      (∀ y ∈ sites, mark y = false) ∧
      ∀ y ∈ sites, ∃ j : Fin (n + 1), y =
        V.dartSite (V.route ω (V.retainedCore ω mark corners hcell) e
          ⟨s + j.val, by have := j.isLt; omega⟩) ∧
        ∃ (c : Site d) (hc : c ∈ corners) (L : CellLine d B) (k : Fin B),
          c = tileLower anchor B (latticeCellIndex anchor B y) ∧
          V.CompleteLine ω (hcell c hc) L ∧ L.site c k = y := by
  classical
  let J := Fin (n + 1)
  let C := V.retainedCore ω mark corners hcell
  let idx (j : J) : Fin ((V.alternating ω C).length e) :=
    ⟨s + j.val, (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) s).trans_lt hwithin⟩
  obtain ⟨a, ha, hstep, hcap⟩ :=
    strict_interval_turns_le_marks (V := V) (ω := ω) (core := C) (e := e)
      mark hblank s n M hp hwithin
  let X (j : J) : Site d := (a j).1.val
  have hs (j : J) : V.dartSite (V.route ω C e (idx j)) = X j := by
    rw [ha j]
    rfl
  have hmarks : (Finset.univ.filter (fun j : Fin n => mark (a j.succ).1.val = true)).card ≤ M := by
    have he : (fun j : Fin n => mark (a j.succ).1.val = true) =
        (fun j : Fin n => mark (V.dartSite (V.route ω C e (idx j.succ))) = true) := by
      funext j
      change (mark (X j.succ) = true) = _
      rw [hs j.succ]
    rw [Finset.filter_congr (fun j _ => iff_of_eq (congrFun he j))]
    exact firstTest
  let f (j : ℕ) : J := ⟨min j n, Nat.lt_succ_of_le (min_le_right ..)⟩
  have hf (j : J) : f j.val = j := Fin.ext (min_eq_left (by have := j.isLt; omega))
  let v (j : ℕ) := (a (f j)).2
  let x (j : ℕ) := X (f j)
  have hx (j : J) : x j.val = X j := congrArg X (hf j)
  have hv (j : J) : v j.val = (a j).2 := congrArg (fun j => (a j).2) (hf j)
  have hgeom (j : ℕ) (hj : j < n) : x (j + 1) = x j + (v j).displacement :=
    calc
      x (j + 1) = X (⟨j, hj⟩ : Fin n).succ := hx (⟨j, hj⟩ : Fin n).succ
      _ = X (⟨j, hj⟩ : Fin n).castSucc + (a (⟨j, hj⟩ : Fin n).castSucc).2.displacement :=
        hstep ⟨j, hj⟩
      _ = x j + (v j).displacement := by
        rw [show X (⟨j, hj⟩ : Fin n).castSucc = x j from (hx _).symm,
          show (a (⟨j, hj⟩ : Fin n).castSucc).2 = v j from (hv _).symm]
  have hM : turnRank v n ≤ M := by
    rw [turnRank_eq_changes]
    have he : (fun j : Fin n => v (j.val + 1) ≠ v j.val) =
        (fun j : Fin n => (a j.succ).2 ≠ (a j.castSucc).2) := by
      funext j
      change (v j.succ.val ≠ v j.castSucc.val) = _
      rw [hv j.succ, hv j.castSucc]
    rw [Finset.filter_congr (fun j _ => iff_of_eq (congrFun he j))]
    exact hcap hmarks
  let key (j : J) := straightPieceKey anchor B v x j.val
  have hpartition := straightPieceKey_partition anchor B n M hB v x hgeom hM
  let pieces := Finset.univ.image key
  have hw (z : pieces) : ∃ j, key j = z.val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp z.property
    exact ⟨j, hj⟩
  let rep (z : pieces) := (hw z).choose
  let corner (z : pieces) := tileLower anchor B (latticeCellIndex anchor B (X (rep z)))
  have hcorner (z : pieces) : corner z ∈ corners := by
    have h := hret (rep z)
    change tileLower anchor B (latticeCellIndex anchor B
      (V.dartSite (V.route ω C e (idx (rep z))))) ∈ corners at h
    rwa [hs (rep z)] at h
  let axis (z : pieces) := (a (rep z)).2.1
  let line (z : pieces) : CellLine d B :=
    CellLine.atOffset (axis z) (latticeOffset anchor (X (rep z)) B)
  let off (j : J) := latticeOffset anchor (X j) B (a j).2.1
  have hkey {j k : J} (h : key j = key k) :
      (a j).2 = (a k).2 ∧ (∀ t ≠ (a j).2.1, X j t = X k t) ∧
      latticeCellIndex anchor B (X j) = latticeCellIndex anchor B (X k) ∧
      (off j = off k → j = k) := by
    obtain ⟨hdir, htransverse, ht, hi⟩ := hpartition.2 j k h
    rw [hv j, hv k] at hdir
    simp only [hx, hv] at htransverse ht hi
    refine ⟨hdir, htransverse, ht, fun he => hi ?_⟩
    have h₁ := latticeOffset_eq anchor (X j) B (a j).2.1
    have h₂ := latticeOffset_eq anchor (X k) B (a k).2.1
    change tileLower anchor B (latticeCellIndex anchor B (X j)) (a j).2.1 +
      (off j : ℤ) = X j (a j).2.1 at h₁
    rw [ht, hdir, he] at h₁
    rw [hdir, ← h₂]
    exact h₁.symm
  have hsite (z : pieces) (j : J) (h : key j = z.val) :
      (line z).site (corner z) (off j) = X j := by
    have he : key j = key (rep z) := h.trans (hw z).choose_spec.symm
    obtain ⟨hdir, htransverse, ht, _⟩ := hkey he
    funext t
    have hbase := latticeOffset_eq anchor (X (rep z)) B t
    have hj := latticeOffset_eq anchor (X j) B t
    rw [ht] at hj
    by_cases ht' : t = axis z
    · subst t
      simpa [line, CellLine.atOffset, CellLine.site, corner, off, axis, hdir] using hj
    · have hxt : X j t = X (rep z) t :=
        htransverse t (by simpa [axis, hdir] using ht')
      simpa [line, CellLine.atOffset, CellLine.site, corner, ht', hxt] using hbase
  let offsets (z : pieces) := (Finset.univ.filter (fun j => key j = z.val)).image off
  let P := Σ z : pieces, offsets z
  have hvisit (p : P) : ∃ j, key j = p.1.val ∧ off j = p.2.val := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp p.2.property
    exact ⟨j, (Finset.mem_filter.mp hj).2, he⟩
  let visit (p : P) := (hvisit p).choose
  have hvisit_spec (p : P) : key (visit p) = p.1.val ∧ off (visit p) = p.2.val :=
    (hvisit p).choose_spec
  have hbij : Function.Bijective visit := by
    constructor
    · intro p q he
      have hz : p.1 = q.1 := Subtype.ext ((hvisit_spec p).1.symm.trans
        ((congrArg key he).trans (hvisit_spec q).1))
      have ho : p.2.val = q.2.val := (hvisit_spec p).2.symm.trans
        ((congrArg off he).trans (hvisit_spec q).2)
      apply Sigma.ext hz
      rcases p with ⟨zp, xp⟩
      rcases q with ⟨zq, xq⟩
      dsimp only at hz ho ⊢
      subst zq
      exact heq_of_eq (Subtype.ext ho)
    · intro j
      let z : pieces := ⟨key j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      let p : P := ⟨z, ⟨off j, Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩⟩
      exact ⟨p, (hkey (hvisit_spec p).1).2.2.2 (hvisit_spec p).2⟩
  let index : P ↪ Fin ((V.alternating ω C).length e) :=
    ⟨idx ∘ visit, fun _ _ h => hbij.1 (Fin.ext (by
      have he := congrArg Fin.val h
      dsimp [idx] at he
      omega))⟩
  obtain ⟨sites, hsV, hsK, hsblank, hsorigin⟩ :=
    V.markedJump_straightPieces_blank_count ω mark corners hcell e corner hcorner line
      (fun z => transverse (line z).axis) offsets K (fun z => slice (corner z) (hcorner z) (line z))
      index (a ∘ visit) (fun p => ha (visit p))
      (fun p => by simpa [(hvisit_spec p).2] using (hsite p.1 (visit p) (hvisit_spec p).1).symm)
      (fun p => by change 0 < s + (visit p).val; omega)
  have hc : (∑ z, (offsets z).card) = n + 1 := by
    have h := Fintype.card_congr (Equiv.ofBijective visit hbij)
    simpa only [P, Fintype.card_sigma, Fintype.card_coe, J, Fintype.card_fin] using h
  rw [hc] at hsK
  exact ⟨sites, hsV, hsK.trans (Nat.add_le_add_left (Nat.mul_le_mul_right K (by
    simpa only [Fintype.card_coe] using hpartition.1)) _), hsblank, by
    intro y hy
    obtain ⟨p, rfl, L, k, hL, he⟩ := hsorigin y hy
    have ht := (hkey ((hvisit_spec p).1.trans (hw p.1).choose_spec.symm)).2.2.1
    refine ⟨visit p, (hs (visit p)).symm, corner p.1, hcorner p.1, L, k, ?_, hL, he⟩
    change tileLower anchor B (latticeCellIndex anchor B (X (rep p.1))) =
      tileLower anchor B (latticeCellIndex anchor B (X (visit p)))
    rw [ht]⟩

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} {V : CutVolume d} {ω : Environment d}
variable {core : Finset (Site d)} {e : V.Jump ω core}

/-- Trimmed leaves last at least their attained axial diameter. -/
theorem RouteSection.diameter_le_length (p : V.RouteSection ω core e)
    {r : ℤ} (hp : p.HasDiameter r) : r ≤ p.length := by
  have hforward (i j : ℕ) (hij : i ≤ j) (a : Fin d) :
      p.site i a - ((j : ℤ) - i) ≤ p.site j a ∧
       p.site j a ≤ p.site i a + ((j : ℤ) - i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hstep : p.site j a - 1 ≤ p.site (j + 1) a ∧
          p.site (j + 1) a ≤ p.site j a + 1 := by
        simpa only [RouteSection.site, Nat.add_assoc] using
          V.jumpSite_step_bounds ω core e a (p.start + j)
      omega
  obtain ⟨j, hj, a, ha⟩ := hp.2
  obtain ⟨h₁, h₂⟩ := hforward j p.length hj.le a
  rcases ha with ha | ha <;> omega

/-- The first window can omit the leaf's first index and still
contain (B / 3 + 1) physical visits if the leaf has diameter (B / 2). -/
theorem RouteSection.base_leaf_window (p : V.RouteSection ω core e)
    (B : ℕ) (hB : 6 ≤ B) (hp : p.HasDiameter ((B / 2 : ℕ) : ℤ)) :
    p.start + 1 + B / 3 ≤ p.start + p.length ∧
      p.start + 1 + B / 3 < (V.alternating ω core).length e := by
  have hd := p.diameter_le_length hp
  have hw : p.start + 1 + B / 3 ≤ p.start + p.length := by omega
  exact ⟨hw, hw.trans_lt p.within⟩

/-- Distinct spatial leaves give additive witness counts, even
if they belong to the same fully paired terminal path. -/
theorem RouteSection.combine_blank_witnesses {F : Type*} [Fintype F]
    (leaf : F → V.RouteSection ω core e) (hsep : Pairwise (fun a b => (leaf a).SiteDisjoint (leaf b)))
    (mark : Site d → Bool) (N : ℕ)
    (h : ∀ a, ∃ S : Finset (Site d), S ⊆ V.sites ∧ N ≤ S.card ∧
      (∀ x ∈ S, mark x = false) ∧ ∀ x ∈ S, ∃ j ≤ (leaf a).length, x = (leaf a).site j) :
    ∃ S : Finset (Site d), S ⊆ V.sites ∧ N * Fintype.card F ≤ S.card ∧
      (∀ x ∈ S, mark x = false) ∧ ∀ x ∈ S, ∃ a j, j ≤ (leaf a).length ∧ x = (leaf a).site j := by
  classical
  choose S hS using h
  let T := Finset.univ.biUnion S
  have hd : (↑(Finset.univ : Finset F) : Set F).PairwiseDisjoint S := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, he⟩ := (hS a).2.2.2 x hx
    obtain ⟨j, hj, he'⟩ := (hS b).2.2.2 x hy
    exact hsep hab i hi j hj (he.symm.trans he')
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, hax⟩ := Finset.mem_biUnion.mp hx
    exact (hS a).1 hax
  · rw [show T.card = ∑ a, (S a).card from Finset.card_biUnion hd]
    calc
      _ = ∑ _ : F, N := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun a _ => (hS a).2.1
  · intro x hx
    obtain ⟨a, _, hax⟩ := Finset.mem_biUnion.mp hx
    exact (hS a).2.2.1 x hax
  · intro x hx
    obtain ⟨a, _, hax⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, he⟩ := (hS a).2.2.2 x hax
    exact ⟨a, j, hj, he⟩

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d}

/-- The base leaves of one decoded binary record supply distinct blank
complete-line sites. The first test and slice loss are charged once
per physical window. -/
theorem retained_base_leaves_blank_count {F : Type*} [Fintype F]
    (mark : Site d → Bool) (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (anchor : Site d) (transverse : Fin d → Fin d) (K M N : ℕ)
    (slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
          V.actualCompleteLines c (hcell c hc) ω)).card ≤ K)
    (e : V.Jump ω (V.retainedCore ω mark corners hcell))
    (leaf : F → V.RouteSection ω (V.retainedCore ω mark corners hcell) e)
    (hsep : Pairwise (fun a b => (leaf a).SiteDisjoint (leaf b)))
    (hd : 0 < d) (hB : 6 ≤ B) (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ B / 3 + 1)
    (hdiam : ∀ a, (leaf a).HasDiameter ((B / 2 : ℕ) : ℤ))
    (hmarkCap : ∀ a, (Finset.univ.filter (fun j : Fin (B / 3) =>
      mark ((leaf a).site (1 + (j.val + 1))) = true)).card ≤ M)
    (hret : ∀ a j, j ≤ (leaf a).length →
      tileLower anchor B (latticeCellIndex anchor B ((leaf a).site j)) ∈ corners) :
    ∃ S : Finset (Site d), S ⊆ V.sites ∧ N * Fintype.card F ≤ S.card ∧
      (∀ x ∈ S, mark x = false) ∧ ∀ x ∈ S, ∃ a j, j ≤ (leaf a).length ∧ x = (leaf a).site j := by
  classical
  apply RouteSection.combine_blank_witnesses leaf hsep mark N
  intro a
  have hw := (leaf a).base_leaf_window B hB (hdiam a)
  have hsite (j : ℕ) (hj : (leaf a).start + 1 + j <
      (V.alternating ω (V.retainedCore ω mark corners hcell)).length e) :
      V.dartSite (V.route ω (V.retainedCore ω mark corners hcell) e
        ⟨(leaf a).start + 1 + j, hj⟩) = (leaf a).site (1 + j) := by
    simp only [route, RouteSection.site, Nat.add_assoc]
  obtain ⟨S, hS, hcount, hSblank, horigin⟩ := retained_leaf_blank_witness
    mark hblank corners hcell anchor transverse K slice e ((leaf a).start + 1) (B / 3) M
    (Nat.succ_pos _) (by omega) hw.2
    (by simpa only [hsite] using hmarkCap a)
    (fun j => by rw [hsite]; exact hret a (1 + j.val) (by have := j.isLt; omega))
  refine ⟨S, hS, ?_, hSblank, ?_⟩
  · by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h (show 0 < 2 * d by omega)
    omega
  · intro x hx
    obtain ⟨j, hj, _⟩ := horigin x hx
    exact ⟨1 + j.val, by have := j.isLt; omega, hj.trans (hsite _ _)⟩

end LorentzMirror.Moments.CutVolume
