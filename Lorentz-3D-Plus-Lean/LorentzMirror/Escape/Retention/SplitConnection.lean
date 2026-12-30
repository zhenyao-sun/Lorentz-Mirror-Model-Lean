import LorentzMirror.Escape.Retention.OrderedPathBound
import LorentzMirror.Escape.Retention.TerminalConnection
import LorentzMirror.Escape.Retention.TwoVertexGreen

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ArrowGraph V E)

noncomputable abbrev realLaplacian : Matrix V V ℝ :=
  (exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).map (Int.castRingHom ℝ)

private theorem offdiag_unique_out {i : V} {a : E}
    (ha : G.tail a = some i) (hi : ∀ e, G.tail e = some i → e = a) {v : V} (hv : i ≠ v) :
    G.realLaplacian i v = if G.head a = some v then -1 else 0 := by
  let a' : G.ExitArrow i := ⟨a,ha⟩
  have h : (Finset.univ : Finset (G.ExitArrow i)) = {a'} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (hi c.val c.property)
  simp only [realLaplacian, Matrix.map_apply, exitLaplacian, Finset.sum_apply]
  change ((∑ e : G.ExitArrow i, exitRow i (G.head e.val) v : ℤ) : ℝ) = _
  simp only [h, Finset.sum_singleton, exitRow, hv, ite_false, zero_sub, Int.cast_neg]
  change -((if G.head a = some v then (1 : ℤ) else 0 : ℤ) : ℝ) = _
  split <;> norm_num

private theorem offdiag_unique_in {j : V} {b : E}
    (hb : G.head b = some j) (hj : ∀ e, G.head e = some j → e = b) {v : V} (hv : v ≠ j) :
    G.realLaplacian v j = if G.tail b = some v then -1 else 0 := by
  simp only [realLaplacian, Matrix.map_apply, exitLaplacian, Finset.sum_apply]
  change ((∑ e : G.ExitArrow v, exitRow v (G.head e.val) j : ℤ) : ℝ) = _
  simp only [exitRow, hv, ite_false, zero_sub, Finset.sum_neg_distrib, Int.cast_neg]
  by_cases h : G.tail b = some v
  · let b' : G.ExitArrow v := ⟨b,h⟩
    have hpred (z : G.ExitArrow v) : G.head z.val = some j ↔ z = b' :=
      ⟨fun hk => Subtype.ext (hj z.val hk), fun hk => congrArg (fun q : G.ExitArrow v => G.head q.val) hk |>.trans hb⟩
    simp [h,hpred]
  · have hnone (z : G.ExitArrow v) : G.head z.val ≠ some j :=
      fun hz => h ((hj z.val hz) ▸ z.property)
    simp [h,hnone]

/-- Splitting two one-in, one-out vertices makes the new labelled exit
probability the negative off-diagonal entry of the Schur complement.
This includes the direct-arrow case. -/
theorem split_connectionValue_eq_schur {i j : V} {a b : E} (hij : i ≠ j)
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a) (hj : ∀ e, G.head e = some j → e = b) :
    let S : Set V := {i,j}
    let H := G.splitReducedGraph S
    let A : Matrix S S ℝ := G.realLaplacian.submatrix (Subtype.val : S → V) Subtype.val
    let B : Matrix S (KeptVertex S) ℝ := G.realLaplacian.submatrix (Subtype.val : S → V) (Subtype.val : KeptVertex S → V)
    let C : Matrix (KeptVertex S) S ℝ := G.realLaplacian.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : S → V)
    let D : Matrix (KeptVertex S) (KeptVertex S) ℝ := G.realLaplacian.submatrix (Subtype.val : KeptVertex S → V) Subtype.val
    H.connectionValue a b =
      -(A - B * D⁻¹ * C) ⟨i, by simp [S]⟩ ⟨j, by simp [S]⟩ := by
  classical
  let S : Set V := {i,j}
  let H := G.splitReducedGraph S
  let B : Matrix S (KeptVertex S) ℝ := G.realLaplacian.submatrix (Subtype.val : S → V) (Subtype.val : KeptVertex S → V)
  let C : Matrix (KeptVertex S) S ℝ := G.realLaplacian.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : S → V)
  let D : Matrix (KeptVertex S) (KeptVertex S) ℝ := G.realLaplacian.submatrix (Subtype.val : KeptVertex S → V) Subtype.val
  let i' : S := ⟨i, by simp [S]⟩
  let j' : S := ⟨j, by simp [S]⟩
  change H.connectionValue a b = -(G.realLaplacian i j - (B * D⁻¹ * C) i' j')
  have hB (x : KeptVertex S) : B i' x = if H.head a = some x then -1 else 0 := by
    change G.realLaplacian i x.val = _
    rw [G.offdiag_unique_out ha hi (fun h => x.property (show x.val ∈ S from by rw [← h]; simp [S]))]
    have he : H.head a = some x ↔ G.head a = some x.val := keepVertex_some_iff S (G.head a) x
    by_cases h : H.head a = some x
    · simp only [h,he.mp h,ite_true]
    · simp only [h,(not_congr he).mp h,ite_false]
  have hC (y : KeptVertex S) : C y j' = if H.tail b = some y then -1 else 0 := by
    change G.realLaplacian y.val j = _
    rw [G.offdiag_unique_in hb hj (fun h => y.property (show y.val ∈ S from by rw [h]; simp [S]))]
    have he : H.tail b = some y ↔ G.tail b = some y.val := keepVertex_some_iff S (G.tail b) y
    by_cases h : H.tail b = some y
    · simp only [h,he.mp h,ite_true]
    · simp only [h,(not_congr he).mp h,ite_false]
  have hD : H.realLaplacian = D := by
    unfold realLaplacian
    rw [G.splitReduced_laplacian S]
    rfl
  have hEntry : (B * D⁻¹ * C) i' j' =
      match H.head a, H.tail b with
      | some x, some y => D⁻¹ x y
      | _,_ => 0 := by
    simp only [Matrix.mul_apply, hB, hC, ite_mul, zero_mul, mul_ite, mul_zero, neg_one_mul, mul_neg_one]
    cases hh : H.head a <;> cases ht : H.tail b <;> simp [hh,ht]
  rw [hEntry, G.offdiag_unique_out ha hi hij]
  by_cases he : a = b
  · have hh : H.head a = none := by
      cases ho : H.head a with
      | none => rfl
      | some x =>
        have hx := (keepVertex_some_iff S (G.head a) x).mp ho
        rw [he,hb] at hx
        exact (x.property ((Option.some.inj hx) ▸ j'.property)).elim
    have hhb : H.head b = none := he ▸ hh
    simp [connectionValue, he, hb, hhb]
  · have hh : G.head a ≠ some j := fun h => he (hj a h)
    cases hH : H.head a <;> cases hT : H.tail b <;> simp [connectionValue,he,hh,hH,hT]
    change H.realLaplacian⁻¹ _ _ = _
    rw [hD]


set_option maxHeartbeats 1200000 in
/-- Combining the split exit and partition function factors recovers
the ordered-pair entry of the original Green matrix. -/
theorem split_connectionValue_mul_ratio_eq_green {i j : V} {a b : E} (hij : i ≠ j)
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a) (hj : ∀ e, G.head e = some j → e = b)
    (hL : G.realLaplacian.det ≠ 0)
    (hD : (G.realLaplacian.submatrix
      (Subtype.val : KeptVertex ({i,j} : Set V) → V) Subtype.val).det ≠ 0) :
    let S : Set V := {i,j}
    let D : Matrix (KeptVertex S) (KeptVertex S) ℝ := G.realLaplacian.submatrix Subtype.val Subtype.val
    (G.splitReducedGraph S).connectionValue a b * (D.det / G.realLaplacian.det) =
      G.realLaplacian⁻¹ i j := by
  let S : Set V := {i,j}
  let i' : S := ⟨i, by simp [S]⟩
  let j' : S := ⟨j, by simp [S]⟩
  let f : Fin 2 → S := fun k => if k = 0 then i' else j'
  have hne : i' ≠ j' := fun h => hij (congrArg Subtype.val h)
  have h1n : (1 : Fin 2) ≠ 0 := by decide
  have hcases (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  have hf : Function.Bijective f := by
    constructor
    · intro k l h
      rcases hcases k with rfl | rfl <;> rcases hcases l with rfl | rfl
      · rfl
      · exact (hne (by simpa only [f,h1n,ite_true,ite_false] using h)).elim
      · exact (hne (by simpa only [f,h1n,ite_true,ite_false] using h.symm)).elim
      · rfl
    · intro q
      have hq : q.val ∈ ({i,j} : Set V) := q.property
      rcases (Set.mem_insert_iff.mp hq) with hq | hq
      · exact ⟨0, by simp only [f,ite_true]; exact Subtype.ext hq.symm⟩
      · exact ⟨1, by
          have h1 : (1 : Fin 2) ≠ 0 := by decide
          simp only [f,h1,ite_false]
          exact Subtype.ext (Set.mem_singleton_iff.mp hq).symm⟩

  let e : Fin 2 ⊕ KeptVertex S ≃ V :=
    ((Equiv.ofBijective f hf).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ S))
  have h0 : e (Sum.inl 0) = i := rfl
  have h1 : e (Sum.inl 1) = j := by
    change (f 1).val = j
    have hn : (1 : Fin 2) ≠ 0 := by decide
    simp [f,hn,j']
  have hr (x : KeptVertex S) : e (Sum.inr x) = x.val := rfl
  have hfun : (fun x : KeptVertex S => e (Sum.inr x)) = Subtype.val := funext hr
  have hg := twoVertex_split_green_of_equiv G.realLaplacian e hL (by rwa [hfun])
  have hc := G.split_connectionValue_eq_schur hij ha hb hi hj
  dsimp only at hg hc ⊢
  rw [hc, mul_comm]
  rw [hfun] at hg
  simpa only [Matrix.mul_apply, Matrix.sub_apply, Matrix.submatrix_apply, h0,h1] using hg


theorem realLaplacian_det_ne_zero_of_feasible
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hP : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    G.realLaplacian.det ≠ 0 := by
  let Z := {P : G.DirectedAssignment // P.Acyclic G}
  let _ : Finite G.DirectedAssignment := Finite.of_injective (fun P : G.DirectedAssignment => P.pair)
    (fun _ _ h => DirectedAssignment.ext_pair G h)
  let _ : Nonempty Z := hP
  have hp : (0 : ℤ) < Nat.card Z := by exact_mod_cast (Nat.card_pos (α := Z))
  have hc := G.card_acyclicAssignments_general hn (G.balance_boundary hbal)
  intro hz
  have hz' : (exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).det = 0 := by
    have hreal : ((exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).det : ℝ) =
        G.realLaplacian.det := Int.cast_det _
    rw [hz] at hreal
    exact_mod_cast hreal
  rw [hz',zero_mul] at hc
  exact hp.ne' hc

/-- The exact two-vertex split connection count, normalized by the original
assignment count, is the corresponding inverse Laplacian entry. -/
theorem split_path_probability_eq_green {i j : V} {a b : E} (hij : i ≠ j)
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a)
    (hj : ∀ e, G.head e = some j → e = b)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hS : ∀ v ∈ ({i,j} : Set V), Fintype.card (G.ExitArrow v) = 1)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    let J := G.splitVertices ({i,j} : Set V)
    (Nat.card {Q : J.DirectedAssignment // Q.Acyclic J ∧ EndsAt (Q.next J) a b} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} = G.realLaplacian⁻¹ i j := by
  classical
  let S : Set V := {i,j}
  let J := G.splitVertices S
  let H := G.splitReducedGraph S
  have hN : ∀ v, Nonempty (H.ExitArrow v) := by
    intro v
    obtain ⟨z,hz⟩ := hn v.val
    exact ⟨⟨z,(keepVertex_some_iff S (G.tail z) v).mpr hz⟩⟩
  have hB := G.splitReduced_balanced S hbal
  have hBF (v : KeptVertex S) := hB (some v)
  let R := G.splitReducedAcyclicEquiv S
  have hF : Nonempty {Q : H.DirectedAssignment // Q.Acyclic H} := by
    obtain ⟨P,hP⟩ := hfeas
    exact ⟨R ⟨P.split G S,P.split_acyclic G S hP⟩⟩
  have hL := G.realLaplacian_det_ne_zero_of_feasible hn hbal hfeas
  have hD := H.realLaplacian_det_ne_zero_of_feasible hN hBF hF
  have hD' : H.realLaplacian = G.realLaplacian.submatrix
      (Subtype.val : KeptVertex S → V) Subtype.val := by
    unfold realLaplacian
    rw [G.splitReduced_laplacian S]
    rfl
  have hGreen := G.split_connectionValue_mul_ratio_eq_green hij ha hb hi hj hL
    (by rwa [hD'] at hD)
  have hs : H.tail a = none := by
    cases h : H.tail a with
    | none => rfl
    | some v =>
      have hh := (keepVertex_some_iff S (G.tail a) v).mp h
      have hv : v.val = i := Option.some.inj (hh.symm.trans ha)
      exact (v.property (show v.val ∈ S by rw [hv]; simp [S])).elim
  have ht : H.head b = none := by
    cases h : H.head b with
    | none => rfl
    | some v =>
      have hh := (keepVertex_some_iff S (G.head b) v).mp h
      have hv : v.val = j := Option.some.inj (hh.symm.trans hb)
      exact (v.property (show v.val ∈ S by rw [hv]; simp [S])).elim
  have hT := H.terminal_connection_ratio_all hs ht hN hBF hF
  let eJ : {Q : J.DirectedAssignment // Q.Acyclic J ∧ EndsAt (Q.next J) a b} ≃
      {Q : {Q : J.DirectedAssignment // Q.Acyclic J} // EndsAt (Q.val.next J) a b} :=
    ⟨fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,
      fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,fun _ => rfl,fun _ => rfl⟩
  let eH : {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) a b} ≃
      {Q : {Q : H.DirectedAssignment // Q.Acyclic H} // EndsAt (Q.val.next H) a b} :=
    ⟨fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,
      fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,fun _ => rfl,fun _ => rfl⟩
  let e := R.subtypeEquiv
    (p := fun Q : {Q : J.DirectedAssignment // Q.Acyclic J} => EndsAt (Q.val.next J) a b)
    (q := fun Q : {Q : H.DirectedAssignment // Q.Acyclic H} => EndsAt (Q.val.next H) a b)
    fun Q => by
      change EndsAt (Q.val.next J) a b ↔ EndsAt ((G.splitReducedAssignments S) Q.val |>.next H) a b
      rw [G.splitReduced_next S]
  have hconn :
      (Nat.card {Q : J.DirectedAssignment // Q.Acyclic J ∧ EndsAt (Q.next J) a b} : ℝ) /
        Nat.card {Q : J.DirectedAssignment // Q.Acyclic J} = H.connectionValue a b := by
    rw [Nat.card_congr (eJ.trans (e.trans eH.symm)), Nat.card_congr R]
    exact hT
  let M := exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {Q : J.DirectedAssignment // Q.Acyclic J}
  let Z := {Q : J.DirectedAssignment // Q.Acyclic J ∧ EndsAt (Q.next J) a b}
  let _ : Finite J.DirectedAssignment :=
    Finite.of_injective (fun Q => Q.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  have hY : Nonempty Y := by
    obtain ⟨P,hP⟩ := hfeas
    exact ⟨⟨P.split G S,P.split_acyclic G S hP⟩⟩
  have hYn : (Nat.card Y : ℝ) ≠ 0 := by
    let _ : Nonempty Y := hY
    exact_mod_cast (Nat.card_pos (α := Y)).ne'
  have hratio : (Nat.card Y : ℝ) / Nat.card X =
      ((M.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) / (M.det : ℝ) := by
    convert G.split_assignment_count_ratio S hn hbal hS hfeas using 4
  have hcast : ((M.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) =
      (G.realLaplacian.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det := Int.cast_det _
  have hcast' : (M.det : ℝ) = G.realLaplacian.det := Int.cast_det _
  change (Nat.card Z : ℝ) / Nat.card X = _
  calc
    _ = ((Nat.card Z : ℝ) / Nat.card Y) * ((Nat.card Y : ℝ) / Nat.card X) := by
      rw [← mul_div_assoc,div_mul_cancel₀ _ hYn]
    _ = _ := by
      rw [show (Nat.card Z : ℝ) / Nat.card Y = H.connectionValue a b from hconn,hratio,hcast,hcast']
      exact hGreen

/-- On the physical, labelled assignment space, the probability that the
unique departure at `i` precedes the unique arrival at `j` is bounded
by the corresponding inverse outgoing Laplacian entry. -/
theorem ordered_path_probability_le_green {i j : V} {a b : E} (hij : i ≠ j)
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a)
    (hj : ∀ e, G.head e = some j → e = b)
    (hjo : ∀ u v, G.tail u = some j → G.tail v = some j → u = v)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hS : ∀ v ∈ ({i,j} : Set V), Fintype.card (G.ExitArrow v) = 1)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} ≤ G.realLaplacian⁻¹ i j := by
  classical
  let S : Set V := {i,j}
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Z := {Q : (G.splitVertices S).DirectedAssignment //
    Q.Acyclic (G.splitVertices S) ∧ EndsAt (Q.next (G.splitVertices S)) a b}
  let _ : Finite (G.splitVertices S).DirectedAssignment :=
    Finite.of_injective (fun Q => Q.pair) (fun _ _ h => DirectedAssignment.ext_pair _ h)
  have h := Nat.card_le_card_of_injective _ (DirectedAssignment.splitPathEmbedding G ha hb hi hj hjo).injective
  have h' : ((Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b} : ℕ) : ℝ) ≤
      Nat.card Z := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right h' (Nat.cast_nonneg (Nat.card X))).trans_eq
    (G.split_path_probability_eq_green hij ha hb hi hj hn hbal hS hfeas)

/-- Exact single-vertex split count for the diagonal inverse Laplacian. -/
theorem split_diagonal_probability_eq_green (i : V)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hdegree : Fintype.card (G.ExitArrow i) = 1)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    let S : Set V := {i}
    (Nat.card {Q : (G.splitVertices S).DirectedAssignment // Q.Acyclic (G.splitVertices S)} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} = G.realLaplacian⁻¹ i i := by
  classical
  let S : Set V := {i}
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {Q : (G.splitVertices S).DirectedAssignment // Q.Acyclic (G.splitVertices S)}
  let _ : Finite G.DirectedAssignment := Finite.of_injective (fun P : G.DirectedAssignment => P.pair)
    (fun _ _ h => DirectedAssignment.ext_pair G h)
  let _ : Finite (G.splitVertices S).DirectedAssignment := Finite.of_injective
    (fun P : (G.splitVertices S).DirectedAssignment => P.pair)
    (fun _ _ h => DirectedAssignment.ext_pair (G.splitVertices S) h)
  let _ : Nonempty X := hfeas
  have hS (v : V) (hv : v ∈ S) : Fintype.card (G.ExitArrow v) = 1 := by
    have he : v = i := Set.mem_singleton_iff.mp hv
    rwa [he]
  have h := G.split_assignment_count_ratio S hn hbal hS hfeas
  let M := exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)
  have hD : ((M.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) =
    (G.realLaplacian.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det :=
    Int.cast_det _
  have hL : (M.det : ℝ) = G.realLaplacian.det := Int.cast_det _
  have h' : (Nat.card Y : ℝ) / Nat.card X =
      ((M.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) / (M.det : ℝ) := by
    convert h using 4
  rw [hD,hL] at h'
  have hdiag := inverse_diagonal_eq_principalMinor G.realLaplacian i
  exact h'.trans hdiag.symm

/-- A vertex with one outgoing arrow has diagonal Green entry at least one.
Splitting it injects all original acyclic assignments into the split graph. -/
theorem green_diagonal_ge_one (i : V)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hdegree : Fintype.card (G.ExitArrow i) = 1)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    1 ≤ G.realLaplacian⁻¹ i i := by
  classical
  let S : Set V := {i}
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {Q : (G.splitVertices S).DirectedAssignment // Q.Acyclic (G.splitVertices S)}
  let _ : Finite G.DirectedAssignment := Finite.of_injective (fun P : G.DirectedAssignment => P.pair)
    (fun _ _ h => DirectedAssignment.ext_pair G h)
  let _ : Finite (G.splitVertices S).DirectedAssignment := Finite.of_injective
    (fun P : (G.splitVertices S).DirectedAssignment => P.pair)
    (fun _ _ h => DirectedAssignment.ext_pair (G.splitVertices S) h)
  let _ : Nonempty X := hfeas
  have hS (v : V) (hv : v ∈ S) : Fintype.card (G.ExitArrow v) = 1 := by
    have he : v = i := Set.mem_singleton_iff.mp hv
    rwa [he]
  let f : X → Y := fun P => ⟨P.val.split G S,P.val.split_acyclic G S P.property⟩
  have hf : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    apply DirectedAssignment.split_injective G S ?_ (congrArg (fun Y : Y => Y.val) h)
    intro v hv a b ha hb
    have hi : Subsingleton (G.ExitArrow v) := Fintype.card_le_one_iff_subsingleton.mp ((hS v hv).le)
    exact congrArg (fun X : G.ExitArrow v => X.val) (hi.allEq ⟨a,ha⟩ ⟨b,hb⟩)
  have hcount : (Nat.card X : ℝ) ≤ Nat.card Y := by
    exact_mod_cast Nat.card_le_card_of_injective f hf
  have hpos : (0 : ℝ) < Nat.card X := by exact_mod_cast (Nat.card_pos (α := X))
  have hratio : 1 ≤ (Nat.card Y : ℝ) / Nat.card X := (le_div_iff₀ hpos).mpr (by simpa using hcount)
  exact hratio.trans_eq (G.split_diagonal_probability_eq_green i hn hbal hdegree hfeas)


end LorentzMirror.Retention.ArrowGraph
