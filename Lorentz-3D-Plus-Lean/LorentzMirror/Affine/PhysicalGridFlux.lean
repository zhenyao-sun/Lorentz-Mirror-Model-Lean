import LorentzMirror.Affine.GridCrossings
import LorentzMirror.Affine.ProjectedResidual

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

local notation "G" => V.directed ω core O

private theorem terminal_turn_fixed {a : V.ActiveDart ω} {t : V.Terminal}
    (h : a.val = .inr t) : (V.alternating ω core).turn a = a := by
  apply Subtype.ext
  change V.exposedTurn ω core a.val = a.val
  rw [h]
  rfl

/-- Every elementary crossing of a jump between two interior vertices
is an uncut crossing between sites. The first-return property rules out
a hidden terminal at any intermediate crossing. -/
theorem regularRoute_cross_sites (e : V.Arrow ω core O) (he : ¬ (G).HasTerminal e)
    (i : Fin ((V.alternating ω core).length e.val)) :
    ∃ x y : V.PortAt, V.route ω core e.val i = .inl x ∧
      V.cross (V.route ω core e.val i) = .inl y := by
  let A := V.alternating ω core
  let a := A.step^[i.val] e.val.val
  have hra : V.route ω core e.val i = a.val := rfl
  have hstart (t : V.Terminal) : e.val.val.val ≠ .inr t := by
    intro ht
    exact he (Or.inl ⟨t, by
      change V.activeTail ω core e.val = .inr t
      rw [V.terminalJump_unique ω core t e.val ht, V.activeTail_terminalJump]⟩)
  have hlast (t : V.Terminal) : (A.opposite e.val).val.val ≠ .inr t := by
    intro ht
    exact he (Or.inr ⟨t, by
      change V.activeTail ω core (V.reverseJump ω core e.val) = .inr t
      rw [V.terminalJump_unique ω core t (V.reverseJump ω core e.val) ht, V.activeTail_terminalJump]⟩)
  have ha (t : V.Terminal) : a.val ≠ .inr t := by
    intro ht
    by_cases hz : i.val = 0
    · apply hstart t
      simpa only [a, hz, Function.iterate_zero, id_eq] using ht
    · exact A.not_stop_of_lt_length e.val (Nat.pos_of_ne_zero hz) i.isLt
        (terminal_turn_fixed V ω core ht)
  have hc (t : V.Terminal) : (A.cross a).val ≠ .inr t := by
    intro ht
    have hfix := terminal_turn_fixed V ω core ht
    have hs : A.step^[i.val + 1] e.val.val = A.cross a := by
      rw [Function.iterate_succ_apply', Alternating.step]
      exact hfix
    by_cases hi : i.val + 1 < A.length e.val
    · apply A.not_stop_of_lt_length e.val (Nat.succ_pos _) hi
      rw [hs]
      exact hfix
    · have hi' : i.val + 1 = A.length e.val := by have hil : i.val < A.length e.val := i.isLt; omega
      rw [hi'] at hs
      exact hlast t (by change (A.step^[A.length e.val] e.val.val).val = _; rw [hs]; exact ht)
  rw [hra]
  cases hx : a.val with
  | inr t => exact (ha t hx).elim
  | inl x =>
    have hcx (t : V.Terminal) : V.cross (.inl x) ≠ .inr t := by
      rw [← hx]
      exact hc t
    cases hy : V.cross (.inl x) with
    | inr t => exact (hcx t hy).elim
    | inl y => exact ⟨x,y,rfl,rfl⟩

/-- A positive coordinate face is labelled by its lower cell and its
axis. Negative crossings of the same face carry coefficient minus one. -/
abbrev GridFace (d : ℕ) := Site d × Fin d

def faceDrop (test : Site d → ℝ) (f : GridFace d) : ℝ :=
  test f.1 - test (f.1 + Port.displacement (f.2,true))

noncomputable def crossingFace (origin : Site d) (B : ℤ) (x y : V.PortAt) :
    Option (GridFace d × ℝ) :=
  let a := gridCell origin B x.1.val
  let b := gridCell origin B y.1.val
  if a = b then none
  else if x.2.2 then some ((a,x.2.1),1) else some ((b,x.2.1),-1)

theorem crossingFace_eval (origin : Site d) (B : ℤ) (hB : 0 < B)
    (test : Site d → ℝ) (x y : V.PortAt) (h : V.cross (.inl x) = .inl y) :
    ((crossingFace V origin B x y).elim 0 (fun zs => zs.2 * faceDrop test zs.1)) =
      test (gridCell origin B x.1.val) - test (gridCell origin B y.1.val) := by
  by_cases heq : gridCell origin B x.1.val = gridCell origin B y.1.val
  · simp [crossingFace,heq]
  · have hs := (gridCell_actual_cross V origin B hB h).resolve_left (Ne.symm heq)
    rcases hx : x.2 with ⟨j,b⟩
    cases b with
    | true =>
      unfold crossingFace
      dsimp only
      rw [if_neg heq,hx]
      simp [faceDrop,hs,hx]
    | false =>
      have hh : gridCell origin B y.1.val + Port.displacement (j,true) =
          gridCell origin B x.1.val := by
        rw [hs,hx,show Port.displacement (j,false) = -Port.displacement (j,true)
          from Port.displacement_opposite (j,true),neg_add_cancel_right]
      simp [crossingFace,heq,hx,faceDrop,hh]

/-- The signed face of an elementary crossing on a particular actual jump.
Internal same-cell crossings do not contribute a face. -/
noncomputable def routeFace (origin : Site d) (B : ℤ) (e : V.Arrow ω core O)
    (i : Fin ((V.alternating ω core).length e.val)) : Option (GridFace d × ℝ) :=
  let z := V.route ω core e.val i
  match z,V.cross z with
  | .inl x,.inl y => crossingFace V origin B x y
  | _,_ => none

def siteTest (origin : Site d) (B : ℤ) (test : Site d → ℝ) : V.Vertex → ℝ
  | .inl x => test (gridCell origin B x.val)
  | .inr _ => 0

/-- Signed faces telescope to the exact drop even if a jump backtracks
across a face or crosses it multiple times. -/
theorem regularRoute_faceDrop (origin : Site d) (B : ℤ) (hB : 0 < B)
    (test : Site d → ℝ) (e : V.Arrow ω core O) (he : ¬ (G).HasTerminal e) :
    (∑ i : Fin ((V.alternating ω core).length e.val),
      ((routeFace V ω core O origin B e i).elim 0 (fun zs => zs.2 * faceDrop test zs.1))) =
      siteTest V origin B test (V.tail ω core e.val) -
        siteTest V origin B test (V.head ω core e.val) := by
  rw [← sum_route_drops V ω core e.val (siteTest V origin B test)]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨x,y,hx,hy⟩ := regularRoute_cross_sites V ω core O e he i
  unfold routeFace
  dsimp only
  rw [hx] at hy ⊢
  rw [hy]
  exact crossingFace_eval V origin B hB test x y hy

/-- Actual signed flux on a positive coordinate face. Contributions are
indexed by physical crossings, so repeated crossings count with their sign. -/
noncomputable def actualGridFlux (origin : Site d) (B : ℤ) (w : V.Arrow ω core O → ℝ)
    (f : GridFace d) : ℝ :=
  ∑ e ∈ (G).regularEdges, ∑ i : Fin ((V.alternating ω core).length e.val),
    (routeFace V ω core O origin B e i).elim 0 (fun zs => if zs.1 = f then zs.2 * w e else 0)

/-- A finite collection containing all visited faces may also include
outer faces that receive zero flux. -/
def CoversGridFlux (origin : Site d) (B : ℤ) (faces : Finset (GridFace d)) : Prop :=
  ∀ e ∈ (G).regularEdges, ∀ i f σ, routeFace V ω core O origin B e i = some (f,σ) → f ∈ faces

theorem pair_actualGridFlux (origin : Site d) (B : ℤ) (hB : 0 < B)
    (faces : Finset (GridFace d)) (cover : CoversGridFlux V ω core O origin B faces)
    (w : V.Arrow ω core O → ℝ) (test : Site d → ℝ) :
    (∑ f ∈ faces, actualGridFlux V ω core O origin B w f * faceDrop test f) =
      ∑ e ∈ (G).regularEdges, w e * (siteTest V origin B test (V.tail ω core e.val) -
        siteTest V origin B test (V.head ω core e.val)) := by
  unfold actualGridFlux
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_comm]
  have hreg : ¬ (G).HasTerminal e := by
    simpa only [regularEdges, Finset.mem_filter, Finset.mem_univ, true_and] using he
  rw [← regularRoute_faceDrop V ω core O origin B hB test e hreg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hr : routeFace V ω core O origin B e i with
  | none => simp
  | some zs =>
    rcases zs with ⟨f,σ⟩
    have hf := cover e he i f σ hr
    simp only [Option.elim_some, ite_mul, zero_mul, Finset.sum_ite_eq, hf, ite_true]
    ring

/-- Constant signed face means cancel on all full rows with zero outer
tests. The weighted centered action then controls the actual interior
part of the residual, including faces touching the exterior. -/
theorem centered_actualGridFlux_sq_le {R : Type*} [Fintype R]
    (origin : Site d) (B : ℤ) (hB : 0 < B)
    (w : V.Arrow ω core O → ℝ) (test : Site d → ℝ)
    (n : R → ℕ) (rowSite : R → ℕ → Site d) (axis : R → Fin d)
    (step : ∀ r j, j < n r → rowSite r (j+1) = rowSite r j + Port.displacement (axis r,true))
    (outer₁ : ∀ r, test (rowSite r 0) = 0) (outer₂ : ∀ r, test (rowSite r (n r)) = 0)
    (index : (Σ r : R, Fin (n r)) ↪ GridFace d)
    (hindex : ∀ i, index i = (rowSite i.1 i.2,axis i.1))
    (cover : CoversGridFlux V ω core O origin B (Finset.univ.map index))
    (mean : R → ℝ) (weight : (Σ r : R, Fin (n r)) → ℝ) (hw : ∀ i, 0 < weight i) :
    (∑ e ∈ (G).regularEdges, w e * (siteTest V origin B test (V.tail ω core e.val) -
        siteTest V origin B test (V.head ω core e.val)))^2 ≤
      (∑ i, weight i * (actualGridFlux V ω core O origin B w (index i) - mean i.1)^2) *
      (∑ i, (faceDrop test (index i))^2 / weight i) := by
  rw [← pair_actualGridFlux V ω core O origin B hB (Finset.univ.map index) cover w test, Finset.sum_map]
  have hcenter :
      (∑ i : Σ r : R, Fin (n r), actualGridFlux V ω core O origin B w (index i) * faceDrop test (index i)) =
        ∑ i : Σ r : R, Fin (n r), (actualGridFlux V ω core O origin B w (index i) - mean i.1) *
          faceDrop test (index i) := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    suffices hz : (∑ i : Σ r : R, Fin (n r), mean i.1 * faceDrop test (index i)) = 0 by rw [hz,sub_zero]
    rw [Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro r _
    change (∑ j : Fin (n r), mean r * faceDrop test (index ⟨r,j⟩)) = 0
    rw [← Finset.mul_sum]
    have he (j : Fin (n r)) : faceDrop test (index ⟨r,j⟩) =
        test (rowSite r j.val) - test (rowSite r (j.val+1)) := by
      rw [hindex,faceDrop,step r j.val j.isLt]
    simp only [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => test (rowSite r j) - test (rowSite r (j+1))),
      sum_cell_drops, outer₁, outer₂, sub_self,mul_zero]
  rw [hcenter]
  exact weighted_face_flux_bound
    (fun i => actualGridFlux V ω core O origin B w (index i) - mean i.1)
    (fun i => faceDrop test (index i)) weight hw

end LorentzMirror.Affine.CutVolume
