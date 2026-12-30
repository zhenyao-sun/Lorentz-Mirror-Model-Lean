import LorentzMirror.Affine.ErasedDefect

open MeasureTheory Set

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} (V : CutVolume d)

/-- The erased graph is a function of the finite exterior matching report. -/
theorem erasedAlternating_congr (a b : Environment d) (erased : Finset (Site d))
    (hout : ∀ x ∈ V.sites, x ∉ erased → a x = b x) :
    Affine.CutVolume.erasedAlternating V a erased =
      Affine.CutVolume.erasedAlternating V b erased := by
  have ht : V.exposedTurn a erased = V.exposedTurn b erased := by
    classical
    funext z
    cases z with
    | inr t => rfl
    | inl x =>
      by_cases hx : x.1.val ∈ erased
      · simp [CutVolume.exposedTurn, hx]
      · simp [CutVolume.exposedTurn, CutVolume.scatter, hx, hout _ x.1.property hx]
  unfold Affine.CutVolume.erasedAlternating
  congr

/-- Ordered endpoint pairs of actual erased links, restricted to erased
physical site ports. The relation on site labels can select links within
one window or links between distinct windows. -/
noncomputable def exteriorPairs (a : Environment d) (erased : Finset (Site d))
    (allowed : Site d → Site d → Prop) : Finset (V.PortAt × V.PortAt) := by
  classical
  let A := Affine.CutVolume.erasedAlternating V a erased
  exact Finset.univ.filter fun xy =>
    xy.1.1.val ∈ erased ∧ xy.2.1.val ∈ erased ∧ allowed xy.1.1.val xy.2.1.val ∧
      ∃ e : A.Stop, e.val = .inl xy.1 ∧ (A.opposite e).val = .inl xy.2

theorem exteriorPairs_congr (a b : Environment d) (erased : Finset (Site d))
    (allowed : Site d → Site d → Prop)
    (hout : ∀ x ∈ V.sites, x ∉ erased → a x = b x) :
    exteriorPairs V a erased allowed = exteriorPairs V b erased allowed := by
  classical
  unfold exteriorPairs
  rw [erasedAlternating_congr V a b erased hout]

noncomputable def selectPair {A : Type*} (F : Finset A) : Option A := by
  classical
  exact if h : F.Nonempty then some h.choose else none

/-- A fixed selection from the actual finite exterior links, performed
without reading any matchings inside the windows. -/
noncomputable def selectedExterior (a : Environment d) (erased : Finset (Site d))
    (allowed : Site d → Site d → Prop) : Option (V.PortAt × V.PortAt) :=
  selectPair (exteriorPairs V a erased allowed)

theorem selectedExterior_sound (a : Environment d) (erased : Finset (Site d))
    (allowed : Site d → Site d → Prop) {xy : V.PortAt × V.PortAt}
    (h : selectedExterior V a erased allowed = some xy) :
    xy.1.1.val ∈ erased ∧ xy.2.1.val ∈ erased ∧ allowed xy.1.1.val xy.2.1.val ∧
      ∃ e : Affine.CutVolume.ErasedLink V a erased,
        e.val = .inl xy.1 ∧ ((Affine.CutVolume.erasedAlternating V a erased).opposite e).val =
          .inl xy.2 := by
  classical
  unfold selectedExterior selectPair at h
  split at h
  · rename_i hn
    have hc := Option.some.inj h
    have hm : xy ∈ exteriorPairs V a erased allowed := hc ▸ hn.choose_spec
    exact (Finset.mem_filter.mp hm).2
  · contradiction

theorem selectedExterior_none_iff (a : Environment d) (erased : Finset (Site d))
    (allowed : Site d → Site d → Prop) :
    selectedExterior V a erased allowed = none ↔ exteriorPairs V a erased allowed = ∅ := by
  classical
  unfold selectedExterior selectPair
  split
  · rename_i h
    exact iff_of_false (by simp) h.ne_empty
  · rename_i h
    exact iff_of_true rfl (Finset.not_nonempty_iff_eq_empty.mp h)

/-- The witness choice factors through the finite exterior report. As a
result, tests of the selected endpoints are measurable exterior events.
The same construction works for a two-window selection rule. -/
theorem selectedExterior_factors (erased outside : Finset (Site d))
    (hcover : ∀ x ∈ V.sites, x ∉ erased → x ∈ outside)
    (allowed : Site d → Site d → Prop) :
    ∃ pick : (outside → Matching d) → Option (V.PortAt × V.PortAt),
      (∀ z, MeasurableSet (pick ⁻¹' {z})) ∧ ∀ a : Environment d,
        selectedExterior V a erased allowed = pick (outside.restrict a) := by
  classical
  let extend (b : outside → Matching d) : Environment d :=
    fun x => if hx : x ∈ outside then b ⟨x, hx⟩ else Matching.straight d
  let pick (b : outside → Matching d) := selectedExterior V (extend b) erased allowed
  refine ⟨pick, fun z => (pick ⁻¹' {z}).to_countable.measurableSet, fun a => ?_⟩
  have hE := exteriorPairs_congr V a (extend (outside.restrict a)) erased allowed
    (fun x hx hne => by simp [extend, hcover x hx hne])
  exact congrArg selectPair hE

/-- The full exterior matching reports form a finite disjoint measurable
partition of every selected-witness event, including the event that no
witness exists. This partition makes no conditions on erased pairings. -/
theorem selectedExterior_report_partition (erased outside : Finset (Site d))
    (hcover : ∀ x ∈ V.sites, x ∉ erased → x ∈ outside)
    (allowed : Site d → Site d → Prop) (z : Option (V.PortAt × V.PortAt)) :
    ∃ reports : Finset (outside → Matching d),
      (∀ b ∈ reports, MeasurableSet {a : Environment d | outside.restrict a = b}) ∧
      Set.Pairwise (reports : Set (outside → Matching d)) (fun b c =>
        Disjoint {a : Environment d | outside.restrict a = b}
                 {a : Environment d | outside.restrict a = c}) ∧
      {a : Environment d | selectedExterior V a erased allowed = z} =
        ⋃ b ∈ reports, {a : Environment d | outside.restrict a = b} := by
  classical
  obtain ⟨pick, _, hpick⟩ := selectedExterior_factors V erased outside hcover allowed
  let reports := Finset.univ.filter (fun b => pick b = z)
  refine ⟨reports, ?_, ?_, ?_⟩
  · intro b _
    have hrest : Measurable (fun a : Environment d => outside.restrict a) :=
      measurable_pi_iff.mpr (fun x => measurable_pi_apply x.val)
    exact hrest (measurableSet_singleton b)
  · intro b _ c _ hne
    rw [Set.disjoint_left]
    intro a ha hc
    exact hne ((show outside.restrict a = b from ha).symm.trans hc)
  · ext a
    simp [reports, hpick]

end LorentzMirror.Affine.Raw
