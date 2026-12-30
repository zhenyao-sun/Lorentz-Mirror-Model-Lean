import LorentzMirror.Escape.Retention.SplitCount

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : ArrowGraph V E)

/-- The ordered-path probability in the full assignment is bounded by
the split-network terminal-connection probability times the exact change
in partition function. All three probabilities use actual finite counts. -/
theorem ordered_path_probability_le {i j : V} {a b : E}
    (ha : G.tail a = some i) (hb : G.head b = some j)
    (hi : ∀ e, G.tail e = some i → e = a)
    (hj : ∀ e, G.head e = some j → e = b)
    (hjo : ∀ u v, G.tail u = some j → G.tail v = some j → u = v)
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hbal : ∀ v, (G.outgoing Finset.univ (some v)).card =
      (G.incoming Finset.univ (some v)).card)
    (hS : ∀ v ∈ ({i,j} : Set V), Fintype.card (G.ExitArrow v) = 1)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    let S : Set V := {i,j}
    let H := G.splitVertices S
    let L := exitLaplacian (fun v (e : G.ExitArrow v) => G.head e.val)
    (Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} ≤
      ((Nat.card {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) a b} : ℝ) /
        Nat.card {Q : H.DirectedAssignment // Q.Acyclic H}) *
      (((L.submatrix (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) / (L.det : ℝ)) := by
  dsimp only
  let S : Set V := {i,j}
  let H := G.splitVertices S
  let m := Nat.card {P : G.DirectedAssignment // P.Acyclic G ∧ P.Follows G a b}
  let n := Nat.card {P : G.DirectedAssignment // P.Acyclic G}
  let m' := Nat.card {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) a b}
  let n' := Nat.card {Q : H.DirectedAssignment // Q.Acyclic H}
  let _ : Finite H.DirectedAssignment := Finite.of_injective (fun P : H.DirectedAssignment => P.pair)
    (fun _ _ h => ArrowGraph.DirectedAssignment.ext_pair H h)
  have hpos : 0 < n' := by
    obtain ⟨P,hP⟩ := hfeas
    let _ : Nonempty {Q : H.DirectedAssignment // Q.Acyclic H} :=
      ⟨⟨P.split G S,P.split_acyclic G S hP⟩⟩
    exact Nat.card_pos
  have hcount : m ≤ m' :=
    Nat.card_le_card_of_injective _ (DirectedAssignment.splitPathEmbedding G ha hb hi hj hjo).injective
  have hh : (m : ℝ) / n ≤ (m' : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
  have hratio := G.split_assignment_count_ratio S hn hbal hS hfeas
  change (m : ℝ) / n ≤ ((m' : ℝ) / n') *
    ((((exitLaplacian fun v (e : G.ExitArrow v) => G.head e.val).submatrix
      (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) / ((exitLaplacian
        (fun v (e : G.ExitArrow v) => G.head e.val)).det : ℝ))
  have hn' : (n' : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    _ ≤ (m' : ℝ) / n := hh
    _ = ((m' : ℝ) / n') * ((n' : ℝ) / n) := by
      calc
        (m' : ℝ) / n = (m' / n * n') / n' := (mul_div_cancel_right₀ _ hn').symm
        _ = _ := by ring
    _ = _ := by
      apply congrArg (((m' : ℝ) / n') * ·)
      convert hratio using 4

end LorentzMirror.Retention.ArrowGraph
