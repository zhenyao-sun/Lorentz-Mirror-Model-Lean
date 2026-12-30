import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace LorentzMirror.Homogenization

/-- Directed locally finite incidence, keeping arrow labels even when their
two endpoints coincide with those of other arrows. -/
structure LocallyFiniteArrows (V E : Type*) where
  tail : E → V
  head : E → V
  outArrows : V → Finset E
  inArrows : V → Finset E
  mem_outArrows : ∀ (a : E) (v : V), a ∈ outArrows v ↔ tail a = v
  mem_inArrows : ∀ (a : E) (v : V), a ∈ inArrows v ↔ head a = v

namespace LocallyFiniteArrows

variable {V E : Type*} (G : LocallyFiniteArrows V E)

/-- Adjacency for the component argument ignores the arrow direction. -/
def Undirected (v w : V) : Prop :=
  ∃ a, (G.tail a = v ∧ G.head a = w) ∨ (G.tail a = w ∧ G.head a = v)

def source (v : V) : Prop :=
  (G.inArrows v).card < (G.outArrows v).card

/-- Finitely supported boundary counting for the graph after splitting the
root jump into two outward arrows. Nonnegative degree excess and access
to a source rule out finite nonempty outgoing-closed sets. -/
theorem no_finite_outgoing_closed (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s)
    (S : Finset V) (hS : S.Nonempty)
    (hclosed : ∀ a, G.tail a ∈ S → G.head a ∈ S) : False := by
  classical
  let outbound := S.biUnion G.outArrows
  let inbound := S.biUnion G.inArrows
  have hout (a : E) : a ∈ outbound ↔ G.tail a ∈ S := by
    simp [outbound, Finset.mem_biUnion, G.mem_outArrows]
  have hin (a : E) : a ∈ inbound ↔ G.head a ∈ S := by
    simp [inbound, Finset.mem_biUnion, G.mem_inArrows]
  have houtCard : outbound.card = ∑ v ∈ S, (G.outArrows v).card := by
    apply Finset.card_biUnion
    intro v _ w _ hne
    change Disjoint (G.outArrows v) (G.outArrows w)
    rw [Finset.disjoint_left]
    intro a hv hw
    exact hne (((G.mem_outArrows a v).mp hv).symm.trans ((G.mem_outArrows a w).mp hw))
  have hinCard : inbound.card = ∑ v ∈ S, (G.inArrows v).card := by
    apply Finset.card_biUnion
    intro v _ w _ hne
    change Disjoint (G.inArrows v) (G.inArrows w)
    rw [Finset.disjoint_left]
    intro a hv hw
    exact hne (((G.mem_inArrows a v).mp hv).symm.trans ((G.mem_inArrows a w).mp hw))
  have hsubset : outbound ⊆ inbound := fun a ha => (hin a).mpr (hclosed a ((hout a).mp ha))
  have hsame : inbound = outbound := by
    apply (Finset.eq_of_subset_of_card_le hsubset ?_).symm
    rw [hinCard, houtCard]
    exact Finset.sum_le_sum fun v _ => hbalance v
  have hback (a : E) (ha : G.head a ∈ S) : G.tail a ∈ S :=
    (hout a).mp (hsame ▸ (hin a).mpr ha)
  obtain ⟨v, hv⟩ := hS
  obtain ⟨s, hs, hpath⟩ := hreach v
  have hmem : s ∈ S := by
    clear hs
    induction hpath with
    | refl => exact hv
    | tail _ hstep ih =>
      obtain ⟨a, ha | ha⟩ := hstep
      · rw [← ha.2]
        exact hclosed a (ha.1 ▸ ih)
      · rw [← ha.1]
        exact hback a (ha.2 ▸ ih)
  have hlt : (∑ v ∈ S, (G.inArrows v).card) < ∑ v ∈ S, (G.outArrows v).card :=
    Finset.sum_lt_sum (fun v _ => hbalance v) ⟨s, hmem, hs⟩
  rw [← hinCard, ← houtCard, hsame] at hlt
  exact (lt_irrefl _ hlt)

/-- A strict-superlevel component of a function. -/
def highComponent (u : V → ℝ) (r : ℝ) (v : V) : Set V :=
  {w | r < u w ∧ Relation.ReflTransGen
    (fun x y => G.Undirected x y ∧ r < u x ∧ r < u y) v w}

/-- A harmonic function on the split graph has no positive values if each
strict positive superlevel component is finite. The complementary statement
for negative values follows by applying this result to the negative function. -/
theorem nonpos_of_finite_high_components (u : V → ℝ)
    (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s)
    (hharm : ∀ v, ∑ a ∈ G.outArrows v, (u v - u (G.head a)) = 0)
    (hfinite : ∀ r > 0, ∀ v, (G.highComponent u r v).Finite) :
    ∀ v, u v ≤ 0 := by
  classical
  intro v
  by_contra! hv
  let r := u v / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hvr : r < u v := by dsimp [r]; linarith
  let C := (hfinite r hr v).toFinset
  have hC (w : V) : w ∈ C ↔ w ∈ G.highComponent u r v := Set.Finite.mem_toFinset _
  have hvC : v ∈ C := (hC v).mpr ⟨hvr, .refl⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image C u ⟨v, hvC⟩
  let S := C.filter (fun x => u x = u w)
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw, rfl⟩
  apply G.no_finite_outgoing_closed hbalance hreach S ⟨w, hwS⟩
  intro a ha
  let x := G.tail a
  have hx : x ∈ C := (Finset.mem_filter.mp ha).1
  have hxmax : u x = u w := (Finset.mem_filter.mp ha).2
  have hval (b : E) (hb : b ∈ G.outArrows x) : u (G.head b) ≤ u x := by
    by_cases ht : r < u (G.head b)
    · have hc := (hC x).mp hx
      have hn : G.head b ∈ C := (hC _).mpr
        ⟨ht, hc.2.tail ⟨⟨b, Or.inl ⟨(G.mem_outArrows b x).mp hb, rfl⟩⟩, hc.1, ht⟩⟩
      rw [hxmax]
      exact hmax _ hn
    · exact (le_of_not_gt ht).trans ((hC x).mp hx).1.le
  have hax : a ∈ G.outArrows x := (G.mem_outArrows _ _).mpr rfl
  have hdiff : u x - u (G.head a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => sub_nonneg.mpr (hval b hb))).mp
      (hharm x) a hax
  have heq : u (G.head a) = u x := (sub_eq_zero.mp hdiff).symm
  have hc := (hC x).mp hx
  have hhigh : r < u (G.head a) := by rw [heq]; exact hc.1
  refine Finset.mem_filter.mpr ⟨?_, heq.trans hxmax⟩
  exact (hC _).mpr ⟨hhigh, hc.2.tail ⟨⟨a, Or.inl ⟨rfl, rfl⟩⟩, hc.1, hhigh⟩⟩

end LocallyFiniteArrows
end LorentzMirror.Homogenization
