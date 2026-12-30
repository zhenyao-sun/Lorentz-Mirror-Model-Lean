import LorentzMirror.Escape.RootLate.ContactPathTail
import LorentzMirror.Escape.RootLate.ContactPotential

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : ArrowGraph V E) {R : G.Reports} {contacts : Finset E}
  (hR : Nonempty (G.ReportCompletions R))

/-- Each selected outer terminal is charged to its own grounded half-bond
in the refined report, for either physical orientation. -/
theorem terminalContact_sq_sum_le {I : Type*} [Fintype I] (label : I ↪ ↥contacts)
    (hout : ∀ i, G.tail (label i).val = none ∨ G.head (label i).val = none)
    (u : (G.contactCompression R contacts hR).graph.OccupiedSite → ℝ) :
    (∑ i, (u (ContactCompression.site hR (label i)))^2) ≤
      (G.contactCompression R contacts hR).graph.supportGraph.edgeEnergy u := by
  let C := G.contactCompression R contacts hR
  let U := C.graph.extendOccupied u
  have he (i : I) : ∃ a : C.Label,
      (C.route a = [.inl (label i).val] ∧ C.graph.tail a = none ∧ C.graph.head a = some (.inr (label i).val)) ∨
      (C.route a = [.inr (label i).val] ∧ C.graph.tail a = some (.inr (label i).val) ∧ C.graph.head a = none) := by
    rcases hout i with h | h
    · obtain ⟨a,ha⟩ := (G.terminal_contact_outer_half R contacts hR (label i)).1 h
      exact ⟨a,Or.inl ha⟩
    · obtain ⟨a,ha⟩ := (G.terminal_contact_outer_half R contacts hR (label i)).2 h
      exact ⟨a,Or.inr ha⟩
  choose edge hedge using he
  have inj : Function.Injective edge := by
    intro i j h
    have hr := congrArg C.route h
    apply label.injective
    apply Subtype.ext
    rcases hedge i with ⟨hi,_,_⟩ | ⟨hi,_,_⟩ <;>
      rcases hedge j with ⟨hj,_,_⟩ | ⟨hj,_,_⟩ <;>
      simpa only [hi,hj,List.cons.injEq,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
        Sum.inr_ne_inl,and_true] using hr
  let drop (a : C.Label) := (grounded U (C.graph.tail a) - grounded U (C.graph.head a))^2
  have hd (i : I) : (u (ContactCompression.site hR (label i)))^2 = drop (edge i) := by
    have hh : U (.inr (label i).val) = u (ContactCompression.site hR (label i)) :=
      C.graph.extendOccupied_eq u (ContactCompression.site hR (label i))
    rcases hedge i with ⟨_,ht,hh'⟩ | ⟨_,ht,hh'⟩ <;>
      simp [drop,ht,hh',grounded,hh]
  let e : I ↪ C.Label := ⟨edge,inj⟩
  calc
    _ = ∑ i, drop (e i) := Finset.sum_congr rfl fun i _ => hd i
    _ = ∑ a ∈ Finset.univ.map e, drop a := (Finset.sum_map ..).symm
    _ ≤ ∑ a, drop a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := C.graph.extendOccupied_energy
      (C.completions (G.contactAssignmentEquiv R contacts (Classical.choice hR))).val u

/-- A mass distribution on actual outer terminals has the squared
Euclidean weight norm as its dual-energy coefficient. -/
theorem terminalContact_dual {I : Type*} [Fintype I] (label : I ↪ ↥contacts)
    (hout : ∀ i, G.tail (label i).val = none ∨ G.head (label i).val = none)
    (w : I → ℝ) (u : (G.contactCompression R contacts hR).graph.OccupiedSite → ℝ) :
    (∑ i, w i * u (ContactCompression.site hR (label i)))^2 ≤
      (∑ i, (w i)^2) * (G.contactCompression R contacts hR).graph.supportGraph.edgeEnergy u :=
  (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => u (ContactCompression.site hR (label i)))).trans
    (mul_le_mul_of_nonneg_left (G.terminalContact_sq_sum_le hR label hout u)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end LorentzMirror.Retention.ArrowGraph
