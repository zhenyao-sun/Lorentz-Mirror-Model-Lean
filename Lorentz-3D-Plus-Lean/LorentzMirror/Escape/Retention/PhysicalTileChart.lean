import LorentzMirror.Escape.Retention.RectangularRefinement
import LorentzMirror.Foundation.Model
import Mathlib.Data.Fin.Tuple.Basic

namespace LorentzMirror.Retention

open SimpleGraph

/-- A positive nearest-neighbor step of the physical lattice on the
specified coordinate. -/
def axisStep {d : ℕ} (x y : Site d) (a : Fin d) : Prop :=
  y a = x a + 1 ∧ ∀ i, i ≠ a → y i = x i

/-- The nearest-neighbor graph of cell indices in physical coordinates. -/
def tileGrid (d : ℕ) : SimpleGraph (Site d) where
  Adj x y := ∃ a, axisStep x y a ∨ axisStep y x a
  symm := by
    constructor
    intro _ _ h
    rcases h with ⟨a,h⟩
    exact ⟨a,h.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with ⟨a,h | h⟩ <;> have := h.1 <;> omega

private def gridTuple (b : ℕ) : (k : ℕ) → GridCoordinates b k ≃ (Fin k → Fin b)
  | 0 => ⟨fun _ => Fin.elim0,fun _ => (),fun x => by cases x; rfl,
      fun f => funext fun i => Fin.elim0 i⟩
  | k+1 => ((Equiv.refl (Fin b)).prodCongr (gridTuple b k)).trans
      (Fin.consEquiv (fun _ : Fin (k+1) => Fin b))

/-- Coordinates of a finite tangential row box. -/
private def rowCoordinates (b k : ℕ) (x : GridCoordinates b k) : Site k :=
  fun i => (gridTuple b k x i).val

private theorem rowCoordinates_succ_zero (b k : ℕ) (x : GridCoordinates b (k+1)) :
    rowCoordinates b (k+1) x 0 = x.1.val := by
  change ((@Fin.cons k (fun _ => Fin b) x.1 (gridTuple b k x.2) 0).val : ℤ) = _
  simp

private theorem rowCoordinates_succ_succ (b k : ℕ) (x : GridCoordinates b (k+1)) (i : Fin k) :
    rowCoordinates b (k+1) x i.succ = rowCoordinates b k x.2 i := by
  change ((@Fin.cons k (fun _ => Fin b) x.1 (gridTuple b k x.2) i.succ).val : ℤ) = _
  simp [rowCoordinates]

private theorem rowCoordinates_adj (b k : ℕ) {x y : GridCoordinates b k}
    (h : (gridCoordinatesGraph b k).Adj x y) :
    (tileGrid k).Adj (rowCoordinates b k x) (rowCoordinates b k y) := by
  induction k with
  | zero => exact False.elim h
  | succ k ih =>
    change (pathGraph b □ gridCoordinatesGraph b k).Adj x y at h
    rcases h with ⟨hxy,hr⟩ | ⟨hr,hxy⟩
    · have hs (i : Fin (k+1)) (hi : i ≠ 0) :
          rowCoordinates b (k+1) y i = rowCoordinates b (k+1) x i := by
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp only [rowCoordinates_succ_succ,hr]
      rcases pathGraph_adj.mp hxy with hs' | hs'
      · exact ⟨0,Or.inl ⟨by simp only [rowCoordinates_succ_zero]; omega,hs⟩⟩
      · exact ⟨0,Or.inr ⟨by simp only [rowCoordinates_succ_zero]; omega,fun i hi => (hs i hi).symm⟩⟩
    · obtain ⟨a,ha | ha⟩ := ih hr
      · refine ⟨a.succ,Or.inl ⟨by simpa only [rowCoordinates_succ_succ] using ha.1,?_⟩⟩
        refine Fin.cases (by simp [rowCoordinates_succ_zero,hxy]) (fun i hi => ?_)
        simpa only [rowCoordinates_succ_succ] using ha.2 i (fun h => hi (congrArg Fin.succ h))
      · refine ⟨a.succ,Or.inr ⟨by simpa only [rowCoordinates_succ_succ] using ha.1,?_⟩⟩
        refine Fin.cases (by simp [rowCoordinates_succ_zero,hxy]) (fun i hi => ?_)
        simpa only [rowCoordinates_succ_succ] using ha.2 i (fun h => hi (congrArg Fin.succ h))

/-- An adjacent pair has one normal coordinate of length `2*b`,
and `n+2` tangential coordinates of length `b`. -/
def joinedCoordinates (b n : ℕ) (x : Child b n) : Site (n+3) :=
  Fin.cons x.1.val (rowCoordinates b (n+2) x.2)

@[simp] theorem joinedCoordinates_zero (b n : ℕ) (x : Child b n) :
    joinedCoordinates b n x 0 = x.1.val := rfl

@[simp] theorem joinedCoordinates_succ (b n : ℕ) (x : Child b n) (i : Fin (n+2)) :
    joinedCoordinates b n x i.succ = rowCoordinates b (n+2) x.2 i := by
  simp [joinedCoordinates]

theorem joinedCoordinates_injective (b n : ℕ) : Function.Injective (joinedCoordinates b n) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    have h := congrFun h (0 : Fin (n+3))
    simp only [joinedCoordinates_zero] at h
    omega
  · apply (gridTuple b (n+2)).injective
    funext i
    apply Fin.ext
    have h := congrFun h i.succ
    simp only [joinedCoordinates_succ,rowCoordinates] at h
    omega

theorem joinedCoordinates_adj (b n : ℕ) {x y : Child b n}
    (h : (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj x y) :
    (tileGrid (n+3)).Adj (joinedCoordinates b n x) (joinedCoordinates b n y) := by
  rcases h with ⟨hxy,hr⟩ | ⟨hr,hxy⟩
  · have hs (i : Fin (n+3)) (hi : i ≠ 0) :
        joinedCoordinates b n y i = joinedCoordinates b n x i := by
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [hr]
    rcases pathGraph_adj.mp hxy with hs' | hs'
    · exact ⟨0,Or.inl ⟨by simp only [joinedCoordinates_zero]; omega,hs⟩⟩
    · exact ⟨0,Or.inr ⟨by simp only [joinedCoordinates_zero]; omega,fun i hi => (hs i hi).symm⟩⟩
  · obtain ⟨a,ha | ha⟩ := rowCoordinates_adj b (n+2) hr
    · refine ⟨a.succ,Or.inl ⟨by simpa using ha.1,?_⟩⟩
      refine Fin.cases (by simp [hxy]) (fun i hi => ?_)
      simpa using ha.2 i (fun h => hi (congrArg Fin.succ h))
    · refine ⟨a.succ,Or.inr ⟨by simpa using ha.1,?_⟩⟩
      refine Fin.cases (by simp [hxy]) (fun i hi => ?_)
      simpa using ha.2 i (fun h => hi (congrArg Fin.succ h))

/-- Parent cell of an integer cell index, using the same half-open
side-`b` blocks in every coordinate. -/
def tileParent {d : ℕ} (b : ℕ) (x : Site d) : Site d := fun i => x i / b

/-- Place the joined rectangle at the actual adjacent pair of parents.
`frame` sends the normal coordinate to the step direction. -/
def physicalTileChart (b n : ℕ) (base : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) (x : Child b n) : Site (n+3) :=
  fun i => base i * b + joinedCoordinates b n x (frame.symm i)

theorem physicalTileChart_injective (b n : ℕ) (base : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) :
    Function.Injective (physicalTileChart b n base frame) := by
  intro x y h
  apply joinedCoordinates_injective b n
  funext i
  have hi := congrFun h (frame i)
  simpa [physicalTileChart] using hi

private theorem axisStep_chart (b n : ℕ) (base : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) {x y : Child b n} {a : Fin (n+3)}
    (h : axisStep (joinedCoordinates b n x) (joinedCoordinates b n y) a) :
    axisStep (physicalTileChart b n base frame x) (physicalTileChart b n base frame y) (frame a) := by
  refine ⟨?_,?_⟩
  · simp [physicalTileChart,h.1,add_assoc]
  · intro i hi
    have hne : frame.symm i ≠ a := by
      intro he
      apply hi
      rw [← he,Equiv.apply_symm_apply]
    simp [physicalTileChart,h.2 _ hne]

theorem physicalTileChart_adj (b n : ℕ) (base : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) {x y : Child b n}
    (h : (pathGraph (2*b) □ gridCoordinatesGraph b (n+2)).Adj x y) :
    (tileGrid (n+3)).Adj (physicalTileChart b n base frame x) (physicalTileChart b n base frame y) := by
  obtain ⟨a,h | h⟩ := joinedCoordinates_adj b n h
  · exact ⟨frame a,Or.inl (axisStep_chart b n base frame h)⟩
  · exact ⟨frame a,Or.inr (axisStep_chart b n base frame h)⟩

private theorem joinedCoordinates_bounds (b n : ℕ) (x : Child b n) (i : Fin (n+3)) :
    0 ≤ joinedCoordinates b n x i ∧
      joinedCoordinates b n x i < if i = 0 then (2*b : ℤ) else b := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [joinedCoordinates_zero,if_true]
    have hx := x.1.isLt
    constructor <;> omega
  · simp only [joinedCoordinates_succ,Fin.succ_ne_zero,if_false,rowCoordinates]
    exact ⟨by positivity,by exact_mod_cast (gridTuple b (n+2) x.2 j).isLt⟩

private theorem joinedCoordinates_div (b n : ℕ) (x : Child b n) (i : Fin (n+3)) :
    joinedCoordinates b n x i / (b : ℤ) = if i = 0 ∧ b ≤ x.1.val then 1 else 0 := by
  obtain ⟨hn,hlt⟩ := joinedCoordinates_bounds b n x i
  by_cases hi : i = 0
  · subst i
    simp only [joinedCoordinates_zero, true_and, if_true] at hn hlt ⊢
    split
    · rename_i hc
      have hb : (0 : ℤ) < b := by omega
      have he : ((x.1.val : ℕ) : ℤ) = ((x.1.val : ℤ) - b) + 1 * b := by ring
      conv_lhs => rw [he,Int.add_mul_ediv_right _ _ hb.ne']
      rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (x.1.val : ℤ)-b) (by omega : (x.1.val : ℤ)-b < b)]
      omega
    · exact Int.ediv_eq_zero_of_lt hn (by omega)
  · simp only [hi,false_and,if_false] at hlt ⊢
    exact Int.ediv_eq_zero_of_lt hn hlt

/-- The physical chart has the required parent on each side, even when
the pair lies at negative lattice coordinates. -/
theorem physicalTileChart_parent (b n : ℕ) (hb : 0 < b) (base : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) (x : Child b n) :
    tileParent b (physicalTileChart b n base frame x) =
      fun i => base i + if i = frame 0 ∧ b ≤ x.1.val then 1 else 0 := by
  funext i
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold tileParent physicalTileChart
  rw [add_comm,Int.add_mul_ediv_right _ _ hb0,joinedCoordinates_div,add_comm]
  simp [Equiv.symm_apply_eq]

private theorem joinedCoordinates_range (b n : ℕ) (z : Site (n+3))
    (h : ∀ i, 0 ≤ z i ∧ z i < if i = 0 then (2*b : ℤ) else b) :
    ∃ x, joinedCoordinates b n x = z := by
  let u : Fin (2*b) := ⟨(z 0).toNat, by have h0 := h 0; simp at h0; omega⟩
  let v (i : Fin (n+2)) : Fin b := ⟨(z i.succ).toNat,by
    have hi := h i.succ
    simp only [Fin.succ_ne_zero,ite_false] at hi
    omega⟩
  refine ⟨(u,(gridTuple b (n+2)).symm v),funext fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [joinedCoordinates_zero,u] using Int.toNat_of_nonneg (h 0).1
  · simpa [joinedCoordinates_succ,rowCoordinates,v] using Int.toNat_of_nonneg (h j.succ).1

/-- Each child of either actual parent occurs in the joined chart.
There are no holes before the goodness tests delete children. -/
theorem physicalTileChart_cover (b n : ℕ) (hb : 0 < b) (base next x : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) (hstep : axisStep base next (frame 0))
    (hx : tileParent b x = base ∨ tileParent b x = next) :
    ∃ z, physicalTileChart b n base frame z = x := by
  let z : Site (n+3) := fun i => x (frame i) - base (frame i) * b
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hz (i : Fin (n+3)) :
      0 ≤ z i ∧ z i < if i = 0 then (2*b : ℤ) else b := by
    have hrem := Int.emod_add_mul_ediv (x (frame i)) (b : ℤ)
    have hn := Int.emod_nonneg (x (frame i)) (ne_of_gt hb')
    have hl := Int.emod_lt_of_pos (x (frame i)) hb'
    have hparent (q : Site (n+3)) (hq : tileParent b x = q) :
        x (frame i) / (b : ℤ) = q (frame i) := congrFun hq (frame i)
    have hzero : z i = x (frame i) % (b : ℤ) +
        ((x (frame i) / (b : ℤ) - base (frame i)) * (b : ℤ)) := by
      dsimp [z]
      calc
        _ = (x (frame i) % (b : ℤ) + (b : ℤ) * (x (frame i) / (b : ℤ))) - base (frame i) * b := by rw [hrem]
        _ = _ := by ring
    rcases hx with hx | hx
    · rw [hzero,hparent base hx,sub_self,zero_mul,add_zero]
      split <;> omega
    · by_cases hi : i = 0
      · subst i
        rw [hzero,hparent next hx,hstep.1,add_sub_cancel_left,one_mul,if_pos rfl]
        omega
      · have hne : frame i ≠ frame 0 := fun he => hi (frame.injective he)
        rw [hzero,hparent next hx,hstep.2 _ hne,sub_self,zero_mul,add_zero,if_neg hi]
        exact ⟨hn,hl⟩
  obtain ⟨c,hc⟩ := joinedCoordinates_range b n z hz
  refine ⟨c,funext fun i => ?_⟩
  simp [physicalTileChart,hc,z]

end LorentzMirror.Retention

namespace LorentzMirror.Retention

theorem physicalTileChart_side (b n : ℕ) (hb : 0 < b) (base next : Site (n+3))
    (frame : Fin (n+3) ≃ Fin (n+3)) (hstep : axisStep base next (frame 0)) (x : Child b n) :
    (tileParent b (physicalTileChart b n base frame x) = base ↔ x.1.val < b) ∧
    (tileParent b (physicalTileChart b n base frame x) = next ↔ b ≤ x.1.val) := by
  rw [physicalTileChart_parent b n hb]
  have hne : base ≠ next := by
    intro he
    have hs := hstep.1
    rw [← he] at hs
    omega
  by_cases h : b ≤ x.1.val
  · have he : (fun i => base i + if i = frame 0 ∧ b ≤ x.1.val then 1 else 0) = next := by
      funext i
      by_cases hi : i = frame 0
      · subst i
        simp [h,hstep.1]
      · simp [hi,hstep.2 _ hi]
    rw [he]
    simp [h,hne.symm,not_lt_of_ge h]
  · simp [h,hne,lt_of_not_ge h]

end LorentzMirror.Retention
