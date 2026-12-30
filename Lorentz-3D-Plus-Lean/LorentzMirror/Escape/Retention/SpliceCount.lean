import LorentzMirror.Escape.Retention.SpliceAssignment
import LorentzMirror.Escape.Retention.RelabelAssignment
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace LorentzMirror.Retention.ArrowGraph

open scoped BigOperators Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

private theorem all_incidence_counts (endpoint : E → Option V) :
    ∑ v : Option V, (Finset.univ.filter fun a => endpoint a = v).card = Fintype.card E := by
  calc
    _ = ∑ v : Option V, ∑ _ : {a : E // endpoint a = v}, 1 := by
      simp [Fintype.card_subtype]
    _ = _ := by simpa using (Fintype.sum_fiberwise endpoint (fun _ : E => (1 : ℕ)))

/-- Interior degree balance implies balance at the common boundary. -/
theorem balance_boundary (hb : ∀ v, (G.outgoing Finset.univ (some v)).card =
    (G.incoming Finset.univ (some v)).card) :
    ∀ v, (G.outgoing Finset.univ v).card = (G.incoming Finset.univ v).card := by
  intro v
  cases v with
  | some v => exact hb v
  | none =>
    have h : (∑ v : Option V, (G.outgoing Finset.univ v).card) =
        ∑ v : Option V, (G.incoming Finset.univ v).card :=
      (all_incidence_counts G.tail).trans (all_incidence_counts G.head).symm
    rw [Fintype.sum_option, Fintype.sum_option] at h
    rw [Finset.sum_congr rfl (fun v _ => hb v)] at h
    omega

variable {s t : E} (hs : G.tail s = none) (ht : G.head t = none) (hsh : G.head s ≠ none)

include hs ht hsh in
/-- The actual spliced graph is balanced if the old graph was balanced. -/
theorem spliceGraph_balanced (hb : ∀ v, (G.outgoing Finset.univ (some v)).card =
    (G.incoming Finset.univ (some v)).card) :
    ∀ v, ((G.spliceGraph s t).outgoing Finset.univ v).card =
      ((G.spliceGraph s t).incoming Finset.univ v).card := by
  apply balance_boundary
  intro v
  have hout := Fintype.card_congr (G.spliceExitEquiv (t := t) hs v)
  have hin := Fintype.card_congr (G.spliceEntranceEquiv ht hsh v)
  simp only [Fintype.card_subtype] at hout hin
  exact hout.symm.trans ((hb v).trans hin)

include hs ht in
/-- Splicing redirects exactly the sink's labelled exit to the head of the
removed source. -/
theorem spliceGraph_laplacian {x y : V} (hx : G.head s = some x) (hy : G.tail t = some y) :
    exitLaplacian (fun v (a : (G.spliceGraph s t).ExitArrow v) => (G.spliceGraph s t).head a.val) =
      exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val) - Matrix.single y x 1 := by
  let target v (a : G.ExitArrow v) := G.head a.val
  let e v := G.spliceExitEquiv (t := t) hs v
  let a : G.ExitArrow y := ⟨t, hy⟩
  rw [← exitLaplacian_reindex e]
  rw [← exitLaplacian_redirect_sink target (a := a) (x := x) ht]
  congr 1
  funext v b
  change (if b.val = t then G.head s else G.head b.val) =
    redirectExit target y a (some x) v b
  by_cases hv : v = y
  · subst v
    rw [redirectExit, Function.update_self]
    by_cases he : b.val = t
    · have hba : b = a := Subtype.ext he
      subst b
      simp [a, hx]
    · have hba : b ≠ a := fun hh => he (congrArg Subtype.val hh)
      simp [he, Function.update, hba, target]
  · have he : b.val ≠ t := fun hh => hv (Option.some.inj (b.property.symm.trans (hh ▸ hy)))
    simp [he, redirectExit, Function.update_of_ne hv, target]

include hs ht in
/-- Exact determinant counts before and after an actual terminal splice.
The old assignments which join different terminal paths are counted by the
redirected Laplacian, with the same factorial factor as the original
assignment count. -/
theorem card_acyclicAssignments_splice {x y : V} (hx : G.head s = some x) (hy : G.tail t = some y)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card) :
    (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ ¬ EndsAt (P.next G) s t} : ℤ) =
      (exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val) - Matrix.single y x 1).det *
        ∏ v, ((Fintype.card (G.ExitArrow v) - 1).factorial : ℤ) := by
  let e := G.spliceAcyclicEquiv hs ht (show G.head s ≠ none by rw [hx]; exact Option.some_ne_none x)
  rw [Nat.card_congr e]
  have hv (v) : Nonempty ((G.spliceGraph s t).ExitArrow v) :=
    let ⟨a⟩ := hn v
    ⟨G.spliceExitEquiv (t := t) hs v a⟩
  rw [card_acyclicAssignments_general _ hv
    (G.spliceGraph_balanced hs ht (show G.head s ≠ none by rw [hx]; exact Option.some_ne_none x) hb),
    G.spliceGraph_laplacian hs ht hx hy]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Fintype.card_congr (G.spliceExitEquiv (t := t) hs v)]

include hs ht in
/-- Under the uniform finite law on acyclic assignments, the probability
that the source path ends at the designated sink is the corresponding
entry of the inverse outgoing Laplacian. Here the probability is written as
a ratio of cardinalities. -/
theorem terminal_connection_ratio {x y : V} (hx : G.head s = some x) (hy : G.tail t = some y)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ EndsAt (P.next G) s t} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} =
    ((exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).map
      (Int.castRingHom ℝ))⁻¹ x y := by
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {P : G.DirectedAssignment // P.Acyclic G ∧ EndsAt (P.next G) s t}
  let Z := {P : G.DirectedAssignment // P.Acyclic G ∧ ¬ EndsAt (P.next G) s t}
  let L := exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)
  let M := L.map (Int.castRingHom ℝ)
  let factor := ∏ v, ((Fintype.card (G.ExitArrow v) - 1).factorial : ℤ)
  let _ : Finite G.DirectedAssignment :=
    Finite.of_injective (fun P : G.DirectedAssignment => P.pair)
      (fun _ _ h => DirectedAssignment.ext_pair G h)
  let _ : Fintype X := Fintype.ofFinite X
  let q (P : X) := EndsAt (P.val.next G) s t
  let eY : {P : X // q P} ≃ Y :=
    ⟨fun p => ⟨p.val.val, p.val.property, p.property⟩,
      fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  let eZ : {P : X // ¬ q P} ≃ Z :=
    ⟨fun p => ⟨p.val.val, p.val.property, p.property⟩,
      fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hc : Nat.card Y + Nat.card Z = Nat.card X := by
    rw [← Nat.card_congr eY, ← Nat.card_congr eZ]
    simp only [Nat.card_eq_fintype_card]
    have hle := Fintype.card_subtype_le q
    rw [Fintype.card_subtype_compl q]
    omega
  have hpos : 0 < (Nat.card X : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos_iff.mpr hfeas
  have hX : (Nat.card X : ℝ) = M.det * (factor : ℝ) := by
    have h := G.card_acyclicAssignments_general hn (G.balance_boundary hb)
    change (Nat.card X : ℤ) = L.det * factor at h
    have h' := congrArg (Int.castRingHom ℝ) h
    simpa [map_mul, M, Int.cast_det] using h'
  have hZ : (Nat.card Z : ℝ) = (M - Matrix.single y x 1).det * (factor : ℝ) := by
    have h := G.card_acyclicAssignments_splice hs ht hx hy hn hb
    change (Nat.card Z : ℤ) = (L - Matrix.single y x 1).det * factor at h
    have hmap : (L - Matrix.single y x 1).map (fun n : ℤ => (n : ℝ)) =
        M - Matrix.single y x 1 := by
      ext i j
      simp [M, Matrix.map_apply, Matrix.sub_apply, Matrix.single]
    have h' := congrArg (Int.castRingHom ℝ) h
    rw [map_mul] at h'
    change ((Nat.card Z : ℤ) : ℝ) = ((L - Matrix.single y x 1).det : ℝ) * (factor : ℝ) at h'
    rw [Int.cast_det, hmap] at h'
    simpa using h'
  have hM : M.det ≠ 0 := by
    intro h
    rw [hX, h, zero_mul] at hpos
    exact (lt_irrefl _ hpos)
  have hf : (factor : ℝ) ≠ 0 := by
    intro h
    rw [hX, h, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hsplit : (Nat.card Y : ℝ) + (Nat.card Z : ℝ) = (Nat.card X : ℝ) := by exact_mod_cast hc
  change (Nat.card Y : ℝ) / Nat.card X = M⁻¹ x y
  have ratioZ : (Nat.card Z : ℝ) / Nat.card X = 1 - M⁻¹ x y := by
    rw [hZ, hX, mul_div_mul_right _ _ hf, det_splice_ratio M hM]
  have hsum : (Nat.card Y : ℝ) / Nat.card X + (Nat.card Z : ℝ) / Nat.card X = 1 := by
    rw [← add_div, hsplit, div_self hpos.ne']
  linarith

end
end LorentzMirror.Retention.ArrowGraph
