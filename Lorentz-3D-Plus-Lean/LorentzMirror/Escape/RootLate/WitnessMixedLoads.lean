import LorentzMirror.Escape.RootLate.WitnessContactFirstEntry
import LorentzMirror.Escape.RootLate.WitnessPhysicalDual
import LorentzMirror.Escape.RootLate.WitnessOuterFaces

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E I O : Type*} [Fintype E] [Fintype I] [Fintype O]
    (G : ArrowGraph V E) {contacts : Finset E}

/-- Interior and ground ports form a single disjoint physical load family. -/
def mixedContactEmbedding (inside : I ↪ ↥contacts) (outer : O ↪ ↥contacts)
    (hin : ∀ i, G.tail (inside i).val ≠ none ∧ G.head (inside i).val ≠ none)
    (hout : ∀ i, G.tail (outer i).val = none ∨ G.head (outer i).val = none) :
    I ⊕ O ↪ ↥contacts := by
  refine ⟨Sum.elim inside outer, ?_⟩
  rintro (i | a) (j | b) h
  · exact congrArg Sum.inl (inside.injective h)
  · have he : inside i = outer b := h
    rcases hout b with hh | hh
    · exact False.elim ((hin i).1 (he.symm ▸ hh))
    · exact False.elim ((hin i).2 (he.symm ▸ hh))
  · have he : outer a = inside j := h
    rcases hout a with hh | hh
    · exact False.elim ((hin j).1 (he ▸ hh))
    · exact False.elim ((hin j).2 (he ▸ hh))
  · exact congrArg Sum.inr (outer.injective h)

theorem mixedContact_mass (wi : I → ℝ) (wo : O → ℝ) :
    (∑ a, Sum.elim wi wo a) = (∑ i, wi i) + ∑ a, wo a :=
  Fintype.sum_sum_type _

variable [DecidableEq V] [DecidableEq E] {R : G.Reports}
    (hR : Nonempty (G.ReportCompletions R))

/-- The real and artificial contributions share the same report
energy, with the elementary factor two for adding their pairings. -/
theorem mixedContact_dual (inside : I ↪ ↥contacts) (outer : O ↪ ↥contacts)
    (hin : ∀ i, G.tail (inside i).val ≠ none ∧ G.head (inside i).val ≠ none)
    (hout : ∀ i, G.tail (outer i).val = none ∨ G.head (outer i).val = none)
    (wi : I → ℝ) (wo : O → ℝ) (K : ℝ)
    (u : (G.contactCompression R contacts hR).graph.OccupiedSite → ℝ)
    (hi : (∑ a, wi a * u (ContactCompression.site hR (inside a)))^2 ≤ K *
      (G.contactCompression R contacts hR).graph.supportGraph.edgeEnergy u) :
    let label := G.mixedContactEmbedding inside outer hin hout
    (∑ a, Sum.elim wi wo a * u (ContactCompression.site hR (label a)))^2 ≤
      2*(K + ∑ a, (wo a)^2) * (G.contactCompression R contacts hR).graph.supportGraph.edgeEnergy u := by
  intro label
  let x := ∑ a, wi a * u (ContactCompression.site hR (inside a))
  let y := ∑ a, wo a * u (ContactCompression.site hR (outer a))
  let E₀ := (G.contactCompression R contacts hR).graph.supportGraph.edgeEnergy u
  let W := ∑ a, (wo a)^2
  have hy : y^2 ≤ W*E₀ := G.terminalContact_dual hR outer hout wo u
  rw [Fintype.sum_sum_type]
  change (x+y)^2 ≤ 2*(K+W)*E₀
  calc
    _ ≤ 2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
    _ ≤ 2*(K*E₀+W*E₀) := mul_le_mul_of_nonneg_left (add_le_add hi hy) (by norm_num)
    _ = _ := by ring

end LorentzMirror.Retention.ArrowGraph
