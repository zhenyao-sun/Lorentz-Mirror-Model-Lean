import LorentzMirror.Homogenization.RareRoot.OriginalSplitCharge
import LorentzMirror.Homogenization.RareRoot.SplitIncidenceExclusion

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

/-- The genuine retained arrows charge all original returns except the
one split interval. Each original ordered port pair is decoded by its
labelled arrow and a direction bit. The exceptional jump is charged
only in the undirected comparison, with at most two orderings. -/
theorem originalAxialEnergyBound_of_split
    {d : ℕ} {V E : Type*} (G : LocallyFiniteArrows V E)
    (ω : Environment d) (K : Set (Site d)) (u : Site d → ℂ) (f : V → ℂ)
    (C energy : ℝ) (hC : ∀ x, ‖u x‖ ≤ C)
    (root : State d × State d) (names : E → State d × State d) (internal : E → Prop)
    (hcover : ∀ (p : State d × State d),
      OriginalActiveReturn ω K p →
      p = root ∨ p = root.swap ∨ ∃ e, internal e ∧ (p = names e ∨ p = (names e).swap))
    (hend : ∀ e, internal e → u (names e).1.1 = f (G.tail e) ∧ u (names e).2.1 = f (G.head e))
    (henergy : ∀ S : Finset E, (∑ e ∈ S, ‖f (G.tail e) - f (G.head e)‖^2) ≤ energy) :
    OriginalAxialEnergyBound ω K u (2*energy + 8*C^2) := by
  classical
  intro S hS
  let rootPairs : Finset (State d × State d) := {root, root.swap}
  let stop := S ∩ rootPairs
  let keep := S \ rootPairs
  let cost (p : State d × State d) := ‖u p.1.1 - u p.2.1‖^2
  let decode (e : E × Bool) : State d × State d :=
    if e.2 then names e.1 else (names e.1).swap
  have hdecode (p : keep) : ∃ e, decode e = p.val ∧ internal e.1 := by
    have hm := Finset.mem_sdiff.mp p.property
    rcases hcover p.val (hS p.val hm.1) with he | he | ⟨e,hi,he | he⟩
    · exact (hm.2 (he ▸ Finset.mem_insert_self _ _)).elim
    · exact (hm.2 (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
    · exact ⟨(e,true), by simp [decode, he], hi⟩
    · exact ⟨(e,false), by simp [decode, he], hi⟩
  let codes : keep ↪ E × Bool := {
    toFun p := (hdecode p).choose
    inj' p q h := Subtype.ext ((hdecode p).choose_spec.1.symm.trans
      (congrArg decode h |>.trans (hdecode q).choose_spec.1))
  }
  have hcode (p : keep) : decode (codes p) = p.val := (hdecode p).choose_spec.1
  let pairs := keep.attach.map codes
  let edges := pairs.image Prod.fst
  let drop (e : E) := ‖f (G.tail e) - f (G.head e)‖^2
  have hdrop (t : E × Bool) (ht : internal t.1) : cost (decode t) = drop t.1 := by
    obtain ⟨e,b⟩ := t
    cases b <;> simp [cost, decode, drop, (hend e ht).1, (hend e ht).2, norm_sub_rev]
  have hsub : pairs ⊆ edges.product (Finset.univ : Finset Bool) := fun t ht =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht, Finset.mem_univ _⟩
  have hkeep : (∑ p ∈ keep, cost p) ≤ 2*energy := by
    calc
      _ = ∑ p ∈ keep.attach, cost p.val := (Finset.sum_attach keep cost).symm
      _ = ∑ t ∈ pairs, drop t.1 := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro p _
        have hp : internal (codes p).1 := (hdecode p).choose_spec.2
        rw [← hdrop (codes p) hp, hcode]
      _ ≤ ∑ t ∈ edges.product (Finset.univ : Finset Bool), drop t.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = 2 * ∑ e ∈ edges, drop e := by
        rw [show (∑ t ∈ edges.product (Finset.univ : Finset Bool), drop t.1) =
          ∑ e ∈ edges, ∑ _ : Bool, drop e from Finset.sum_product .., Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (henergy edges) (by positivity)
  have hstop : (∑ p ∈ stop, cost p) ≤ 8*C^2 := by
    have hc : stop.card ≤ 2 :=
      calc
        _ ≤ rootPairs.card := Finset.card_le_card fun _ hp => (Finset.mem_inter.mp hp).2
        _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    calc
      _ ≤ ∑ _ ∈ stop, (4*C^2) := Finset.sum_le_sum fun p _ =>
        LocallyFiniteArrows.gluedJump_square_le u C hC _ _
      _ ≤ (2:ℝ) * (4*C^2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by ring
  change (∑ p ∈ S, cost p) ≤ _
  have htotal : (∑ p ∈ S, cost p) = (∑ p ∈ keep, cost p) + ∑ p ∈ stop, cost p := by
    have hdis : Disjoint keep stop := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2
    have hu : keep ∪ stop = S := by
      ext p
      simp [keep, stop]
      tauto
    rw [← hu, Finset.sum_union hdis]
  rw [htotal]
  exact add_le_add hkeep hstop

end LorentzMirror.Homogenization
