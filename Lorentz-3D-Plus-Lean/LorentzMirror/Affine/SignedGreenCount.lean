import LorentzMirror.Affine.RestoredCircuits
import Mathlib.Algebra.BigOperators.Field
import LorentzMirror.Escape.Retention.SplitConnection

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ArrowGraph V E)

private abbrev FullAcyclic := {P : G.DirectedAssignment // P.Acyclic G}

private theorem follows_height_le (P : G.DirectedAssignment) (hP : P.Acyclic G) {x y : E}
    (h : P.Follows G x y) : Nat.find (hP y) ≤ Nat.find (hP x) := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact (sinkHeight_lt hP he).le.trans ih

private theorem not_opposite_follows (P : G.DirectedAssignment) (hP : P.Acyclic G)
    {x y : E} (hne : x ≠ y) (h : P.Follows G x y) : ¬P.Follows G y x := by
  cases h with
  | refl => exact (hne rfl).elim
  | tail h he =>
    have hh := (sinkHeight_lt hP he).trans_le (follows_height_le G P hP h)
    exact fun hrev => hh.not_ge (follows_height_le G P hP hrev)

private theorem next_of_single_exit (P : G.DirectedAssignment) {v : V} {e f : E}
    (he : G.head e = some v) (hf : ∀ g, G.tail g = some v → g = f) :
    P.next G e = some f := by
  have h : G.head e ≠ none := by rw [he]; simp
  rw [DirectedAssignment.next,dite_eq_right h]
  exact congrArg some (hf _ ((P.atVertex ⟨e,h⟩).trans he))

private theorem follows_exit_iff_follows_enter (P : G.DirectedAssignment) {v : V} {x a b : E}
    (hab : x ≠ a) (hb : G.head b = some v) (ha : ∀ g, G.tail g = some v → g = a) :
    P.Follows G x a ↔ P.Follows G x b := by
  have hn := next_of_single_exit G P hb ha
  refine ⟨?_,fun h => h.tail hn⟩
  intro h
  cases h with
  | refl => exact (hab rfl).elim
  | tail h he => exact (G.next_left_unique P he hn) ▸ h

private theorem same_path_count_eq_order_counts
    {i j : V} {a b c d : E} (ha : G.tail a = some i) (hc : G.tail c = some j)
    (hb : G.head b = some j) (hd : G.head d = some i) (hij : i ≠ j)
    (hi : ∀ f, G.tail f = some i → f = a) (hj : ∀ f, G.tail f = some j → f = c) :
    Nat.card {P : (FullAcyclic G) // G.terminalOf P.val P.property a = G.terminalOf P.val P.property c} =
      Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b} +
      Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G c d} := by
  let A := {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b}
  let B := {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G c d}
  let C := {P : (FullAcyclic G) // G.terminalOf P.val P.property a = G.terminalOf P.val P.property c}
  let _ : Finite G.DirectedAssignment :=
    Finite.of_injective (fun P => P.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  have hac : a ≠ c := fun h => hij (Option.some.inj (ha.symm.trans (h.symm ▸ hc)))
  let use₁ (P : G.DirectedAssignment) := follows_exit_iff_follows_enter G P hac hb hj
  let use₂ (P : G.DirectedAssignment) := follows_exit_iff_follows_enter G P hac.symm hd hi
  let equiv : A ⊕ B ≃ C :=
    { toFun := fun P => match P with
      | .inl Q => ⟨⟨Q.val,Q.property.1⟩,(G.terminalOf_eq_iff Q.val Q.property.1).2
          (Or.inl ((use₁ Q.val).2 Q.property.2))⟩
      | .inr Q => ⟨⟨Q.val,Q.property.1⟩,(G.terminalOf_eq_iff Q.val Q.property.1).2
          (Or.inr ((use₂ Q.val).2 Q.property.2))⟩
      invFun := fun Q => if h : Q.val.val.Follows G a c then
        .inl ⟨Q.val.val,Q.val.property,(use₁ Q.val.val).1 h⟩
        else .inr ⟨Q.val.val,Q.val.property,(use₂ Q.val.val).1
          (((G.terminalOf_eq_iff Q.val.val Q.val.property).1 Q.property).resolve_left h)⟩
      left_inv := by
        intro Q
        cases Q with
        | inl P =>
          dsimp only
          rw [dite_eq_left ((use₁ P.val).2 P.property.2)]
        | inr P =>
          dsimp only
          rw [dite_eq_right (not_opposite_follows G P.val P.property.1 hac.symm ((use₂ P.val).2 P.property.2))]
      right_inv := by
        intro Q
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        by_cases h : Q.val.val.Follows G a c
        · rw [dite_eq_left h]
        · rw [dite_eq_right h] }
  rw [← Nat.card_congr equiv,Nat.card_sum]

variable {M : Type*} [Fintype M] [DecidableEq M]
  (v : M ↪ V) (depart arrive : M → E)
  (ht : ∀ k, G.tail (depart k) = some (v k)) (hh : ∀ k, G.head (arrive k) = some (v k))
  (hut : ∀ k e, G.tail e = some (v k) → e = depart k)
  (huh : ∀ k e, G.head e = some (v k) → e = arrive k)

noncomputable def commonPathCount (i j : M) : ℕ :=
  Nat.card {P : (FullAcyclic G) //
    G.terminalOf P.val P.property (depart i) = G.terminalOf P.val P.property (depart j)}

include ht hut in
private theorem unique_exit_card (k : M) : Fintype.card (G.ExitArrow (v k)) = 1 := by
  have hsub : Subsingleton (G.ExitArrow (v k)) :=
    ⟨fun p q => Subtype.ext ((hut k p.val p.property).trans (hut k q.val q.property).symm)⟩
  let _ : Unique (G.ExitArrow (v k)) := ⟨⟨⟨depart k,ht k⟩⟩,fun p => hsub.allEq p _⟩
  exact Fintype.card_unique

include ht hh hut huh in
/-- Count same-path pairs through the tested degree-one vertices using
the Green matrix and the common positive circuit excess. This identity
is valid with coincident tested labels. -/
theorem commonPathCount_ratio (hn : ∀ x, Nonempty (G.ExitArrow x))
    (hbal : ∀ x, (G.outgoing Finset.univ (some x)).card = (G.incoming Finset.univ (some x)).card)
    (R : (FullAcyclic G)) (i j : M) :
    let N : ℝ := Nat.card (FullAcyclic G)
    let L := G.realLaplacian⁻¹
    let K : ℝ := Nat.card {P : G.DirectedAssignment //
      DirectedAssignment.badAt G P (v i) ∧ DirectedAssignment.badAt G P (v j)}
    (commonPathCount G depart i j : ℝ) / N =
      L (v i) (v j) + L (v j) (v i) - (if i = j then 1 else 0) - 2 * K / N := by
  let N : ℝ := Nat.card (FullAcyclic G)
  let L := G.realLaplacian⁻¹
  let _ : Finite G.DirectedAssignment :=
    Finite.of_injective (fun P => P.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  let _ : Nonempty (FullAcyclic G) := ⟨R⟩
  have hN : N ≠ 0 := by
    unfold N
    exact_mod_cast (Nat.card_pos (α := FullAcyclic G)).ne'
  change (commonPathCount G depart i j : ℝ) / N =
    L (v i) (v j) + L (v j) (v i) - (if i = j then 1 else 0) -
      2 * (Nat.card {P : G.DirectedAssignment //
        DirectedAssignment.badAt G P (v i) ∧ DirectedAssignment.badAt G P (v j)} : ℝ) / N
  by_cases he : i = j
  · subst j
    let S : Set V := {v i}
    have hc := DirectedAssignment.split_card_eq_acyclic_add_restored_cyclic G S R.val
      (fun x hx a b ha hb => by
        have hhx : x = v i := Set.mem_singleton_iff.mp hx
        subst x
        exact (hut i a ha).trans (hut i b hb).symm)
    rw [DirectedAssignment.restored_diagonal_excess_card_eq_badAt G R.val (v i)
      (fun a b ha hb => (hut i a ha).trans (hut i b hb).symm)] at hc
    have hg := G.split_diagonal_probability_eq_green (v i) hn hbal
      (unique_exit_card G v depart ht hut i) ⟨R⟩
    dsimp only at hg
    rw [hc,Nat.cast_add] at hg
    have hcount : commonPathCount G depart i i = Nat.card (FullAcyclic G) := by
      unfold commonPathCount
      exact Nat.card_congr ⟨Subtype.val,fun P => ⟨P,rfl⟩,fun _ => rfl,fun _ => rfl⟩
    rw [hcount,if_pos rfl]
    change N / N = _
    change (N + _) / N = L (v i) (v i) at hg
    rw [← hg,add_div,div_self hN]
    have hcast : Nat.card {P : G.DirectedAssignment // DirectedAssignment.badAt G P (v i)} =
        Nat.card {P : G.DirectedAssignment //
          DirectedAssignment.badAt G P (v i) ∧ DirectedAssignment.badAt G P (v i)} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_self_iff.symm))
    rw [hcast]
    ring
  · have hne : v i ≠ v j := fun h => he (v.injective h)
    have hpair (i j : M) (hne : v i ≠ v j) :
        (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G (depart i) (arrive j)} : ℝ) / N +
          (Nat.card {P : G.DirectedAssignment //
            DirectedAssignment.badAt G P (v i) ∧ DirectedAssignment.badAt G P (v j)} : ℝ) / N =
            L (v i) (v j) := by
      have hS (x : V) (hx : x ∈ ({v i,v j} : Set V)) : Fintype.card (G.ExitArrow x) = 1 := by
        rcases (show x = v i ∨ x = v j by simpa using hx) with rfl | rfl
        · exact unique_exit_card G v depart ht hut i
        · exact unique_exit_card G v depart ht hut j
      have huniq (a b : E) (ha : G.tail a = some (v j)) (hb : G.tail b = some (v j)) :=
        (hut j a ha).trans (hut j b hb).symm
      have hc := DirectedAssignment.split_path_card_eq_follows_add_restored_cyclic G R.val
        (ht i) (hh j) (hut i) (huh j) huniq
      dsimp only at hc
      rw [DirectedAssignment.restored_path_excess_card_eq_badAt_pair G R.val
        (ht i) (ht j) (hh j) (hh i) hne (hut i) (hut j) (huh i) (huh j)] at hc
      have hg := G.split_path_probability_eq_green hne (ht i) (hh j) (hut i) (huh j) hn hbal hS ⟨R⟩
      dsimp only at hc hg
      rw [hc,Nat.cast_add,add_div] at hg
      exact hg
    have hxy := hpair i j hne
    have hyx := hpair j i hne.symm
    have hswap : Nat.card {P : G.DirectedAssignment //
      DirectedAssignment.badAt G P (v j) ∧ DirectedAssignment.badAt G P (v i)} =
        Nat.card {P : G.DirectedAssignment //
          DirectedAssignment.badAt G P (v i) ∧ DirectedAssignment.badAt G P (v j)} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))
    rw [hswap] at hyx
    rw [commonPathCount,same_path_count_eq_order_counts G (ht i) (ht j) (hh j) (hh i) hne (hut i) (hut j),
      Nat.cast_add,add_div,if_neg he,sub_zero, ← hxy, ← hyx]
    ring

include ht hh hut huh in
/-- Signed same-path covariance on degree-one labels. The common
circuit term is subtracted as a positive quadratic form, so the bound
keeps the sign of each tested weight. -/
theorem signed_commonPath_quadratic_le_green
    (hn : ∀ x, Nonempty (G.ExitArrow x))
    (hbal : ∀ x, (G.outgoing Finset.univ (some x)).card = (G.incoming Finset.univ (some x)).card)
    (R : FullAcyclic G) (w : M → ℝ) :
    (∑ i, ∑ j, w i * w j * ((commonPathCount G depart i j : ℝ) / Nat.card (FullAcyclic G))) ≤
      2 * (∑ i, ∑ j, w i * w j * G.realLaplacian⁻¹ (v i) (v j)) - ∑ i, (w i)^2 := by
  let N : ℝ := Nat.card (FullAcyclic G)
  let K (i j : M) : ℝ := Nat.card {P : G.DirectedAssignment //
    DirectedAssignment.badAt G P (v i) ∧ DirectedAssignment.badAt G P (v j)}
  let L := G.realLaplacian⁻¹
  let A := ∑ i, ∑ j, w i * w j * L (v i) (v j)
  have hsym : (∑ i, ∑ j, w i * w j * L (v j) (v i)) = A := by
    rw [Finset.sum_comm]
    unfold A
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdiag : (∑ i, ∑ j, w i * w j * (if i = j then 1 else 0)) = ∑ i, (w i)^2 := by
    simp only [mul_ite,mul_zero,mul_one]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq Finset.univ i,ite_eq_left (Finset.mem_univ i),pow_two]
  have hK : (∑ i, ∑ j, w i * w j * (2 * K i j / N)) =
      2 / N * (∑ i, ∑ j, w i * w j * K i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnonneg : 0 ≤ 2 / N * (∑ i, ∑ j, w i * w j * K i j) :=
    mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    (DirectedAssignment.badAt_count_quadratic_nonneg G v w)
  have heq (i j : M) :
      (commonPathCount G depart i j : ℝ) / N =
        L (v i) (v j) + L (v j) (v i) - (if i = j then 1 else 0) - 2 * K i j / N :=
    commonPathCount_ratio G v depart arrive ht hh hut huh hn hbal R i j
  change (∑ i, ∑ j, w i * w j * ((commonPathCount G depart i j : ℝ) / N)) ≤ 2 * A - _
  simp only [heq,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsym,hdiag,hK]
  change A + A - _ - 2 / N * (∑ i, ∑ j, w i * w j * K i j) ≤ 2 * A - _
  linarith only [hnonneg]

include ht hh hut huh in
/-- The bound acts directly on the signed mass of each full terminal
path, averaged over the uniform acyclic assignments. -/
theorem expected_signed_pathMass_sq_le_green [Fintype (FullAcyclic G)]
    (hn : ∀ x, Nonempty (G.ExitArrow x))
    (hbal : ∀ x, (G.outgoing Finset.univ (some x)).card = (G.incoming Finset.univ (some x)).card)
    (R : FullAcyclic G) (w : M → ℝ) :
    (∑ P : FullAcyclic G, ∑ z, (G.terminalPathMass P.val P.property depart w z)^2) /
        (Fintype.card (FullAcyclic G) : ℝ) ≤
      2 * (∑ i, ∑ j, w i * w j * G.realLaplacian⁻¹ (v i) (v j)) - ∑ i, (w i)^2 := by
  apply le_trans (b := ∑ i, ∑ j, w i * w j *
    ((commonPathCount G depart i j : ℝ) / Nat.card (FullAcyclic G))) _
    (signed_commonPath_quadratic_le_green G v depart arrive ht hh hut huh hn hbal R w)
  apply le_of_eq
  simp_rw [G.sum_terminalPathMass_sq]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ P : FullAcyclic G, if G.terminalOf P.val P.property (depart i) =
        G.terminalOf P.val P.property (depart j) then w i * w j else 0) =
      (w i * w j) * (commonPathCount G depart i j : ℝ) := by
    unfold commonPathCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    split <;> simp_all
  rw [he,Nat.card_eq_fintype_card,mul_div_assoc]

end LorentzMirror.Retention.ArrowGraph
