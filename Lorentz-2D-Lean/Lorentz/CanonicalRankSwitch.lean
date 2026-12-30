module

public import Lorentz.BackwardMoments.LocalEvents
public import Lorentz.SupportingLoss
public import Lorentz.SupportingCollision
public import Lorentz.CircuitLossEvent
public import Lorentz.SupportProbability

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory Lorentz.Surgery Lorentz.LocalCounts Lorentz.Adaptive
open scoped ENNReal BigOperators


/-- A terminal path containing a physical bond always has a canonical
orientation containing the same bond. -/
theorem canonical_terminal_contains {inside : Finset Vertex} (ω : Config) (tag : Dart)
    (h : ∃ stub : CutStub inside, ∃ d ∈ stub.trace ω, d.bond = tag.bond) :
    ∃ stub ∈ ArmCollisionSums.terminals inside ω, tag.bond ∈ TraceSegment.support (stub.trace ω) := by
  classical
  obtain ⟨a, d, hd, he⟩ := h
  let order := Fintype.equivFin (CutStub inside)
  by_cases ho : order a < order (otherEnd a ω)
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, he⟩)⟩
  · have hne : order (otherEnd a ω) ≠ order a :=
      fun h ↦ otherEnd_ne a ω (order.injective h)
    have ho' : order (otherEnd a ω) < order a := lt_of_le_of_ne (le_of_not_gt ho) hne
    refine ⟨otherEnd a ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [otherEnd_otherEnd] using ho'
    · rw [trace_otherEnd]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d.reverse,
        List.mem_map_of_mem (List.mem_reverse.mpr hd), by simpa only [Dart.bond_reverse] using he⟩)

/-- The canonical loss event implies circuit confinement whenever the
selected rank tag lies inside the outer cut. -/
theorem rankLoss_has_confined_circuit {u v cap : ℕ} {i : Fin cap} {ω : Config} {tag : Dart}
    (h : ω ∈ BackwardMoments.rankLoss u v cap i) (htag : BackwardMoments.rankTag u cap ω i = some tag)
    (ht : tag.tail ∈ BackwardMoments.outerCut v) (hh : tag.head ∈ BackwardMoments.outerCut v) :
    Periodic ω tag ∧
      ∀ d ∈ circuitTrace ω tag, d.head ∈ BackwardMoments.outerCut v ∧ d.tail ∈ BackwardMoments.outerCut v := by
  refine circuit_of_missing_terminal_tag ω tag ht hh ?_
  intro he
  obtain ⟨s, hs, hb⟩ := canonical_terminal_contains ω tag he
  exact h.2 ⟨s, hs, h.1, tag, htag, hb⟩

private theorem canonicalTag_stable (u cap : ℕ) (i : Fin cap) (ω : Config)
    (x : Vertex) (p : Pairing) (hx : x ∉ BackwardMoments.smallCut u) :
    BackwardMoments.rankTag u cap (switch ω x p) i = BackwardMoments.rankTag u cap ω i := by
  apply BackwardMoments.rankTag_congr
  intro y hy
  exact switch_eq_of_ne _ _ _ _ (fun he ↦ hx (he ▸ hy))

private theorem restrict_extend_agree (sites : Finset Vertex) (ω : Config) :
    ∀ x ∈ sites, extendFilling sites (fun y : sites ↦ ω y.val) x = ω x := by
  intro x hx
  exact extendFilling_apply (fun y : sites ↦ ω y.val) ⟨x,hx⟩

/-- The canonical one-rank loss event has the finite-energy bound on the
part where a supporting return family is available. -/
theorem canonical_rankLoss_good_weight {Line : Type*} [Fintype Line] [Nonempty Line]
    (u v cap : ℕ) (i : Fin cap) (sites : Finset Vertex)
    (hSites : BackwardMoments.eventSites u v ⊆ sites)
    (cut : Line → Finset Vertex) (hcut : ∀ L, cut L ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1)
    (good : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (hgeometry : ∀ f ∈ good, extendFilling sites f ∈ BackwardMoments.rankLoss u v cap i →
      ∃ L : Line, ∃ tag : Dart, BackwardMoments.rankTag u cap (extendFilling sites f) i = some tag ∧
      ∃ supply : SupportingCircuitSupply (cut L) (BackwardMoments.smallCut u) (extendFilling sites f) tag,
        minimumContacts ≤ supply.returns.card) :
    (minimumContacts : ℝ≥0∞) *
      iidLaw q hq (BackwardMoments.rankLoss u v cap i ∩
        ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (good : Set (sites → Pairing)))) ≤
      4 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let E := good.filter fun f ↦ extendFilling sites f ∈ BackwardMoments.rankLoss u v cap i
  have hE : (fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (E : Set (sites → Pairing)) =
      BackwardMoments.rankLoss u v cap i ∩ ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (good : Set (sites → Pairing))) := by
    ext ω
    have hs (x : Vertex) (hx : x ∈ BackwardMoments.smallCut u) : x ∈ sites :=
      hSites (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx))))
    have hm (x : Vertex) (hx : x ∈ BackwardMoments.middleCut u) : x ∈ sites :=
      hSites (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx))))
    let Ω := extendFilling sites (fun x : sites ↦ ω x.val)
    have hagree := restrict_extend_agree sites ω
    have hp : Ω ∈ BackwardMoments.rankLoss u v cap i ↔ ω ∈ BackwardMoments.rankLoss u v cap i := by
      change (BackwardMoments.selected u cap Ω i ∧ ¬BackwardMoments.rankSurvives u v cap Ω i) ↔ _
      rw [BackwardMoments.selected_congr i (fun x hx ↦ hagree x (hs x hx)) (fun x hx ↦ hagree x (hm x hx)),
        BackwardMoments.rankSurvives_congr i (fun x hx ↦ hagree x (hSites hx))]
      rfl
    simp only [Set.mem_preimage, Finset.mem_coe, E, Finset.mem_filter, Set.mem_inter_iff]
    change (_ ∧ Ω ∈ _) ↔ _
    rw [hp, and_comm]
  rw [← hE]
  exact circuit_loss_of_supporting_returns_of_tagReader sites (BackwardMoments.smallCut u) cut hcut
    (fun ω ↦ BackwardMoments.rankTag u cap ω i) (canonicalTag_stable u cap i) q hq E minimumContacts (fun f ↦ by
      obtain ⟨hg, he⟩ := Finset.mem_filter.mp f.property
      exact hgeometry f.val hg he)

/-- The canonical distinct-rank collision event uses the same finite-energy
bound, with two stable readers and the certified marked-arc return family. -/
theorem canonical_rankCollision_good_weight {Line : Type*} [Fintype Line] [Nonempty Line]
    (u v cap : ℕ) (i j : Fin cap) (sites : Finset Vertex)
    (hSites : BackwardMoments.eventSites u v ⊆ sites)
    (cut : Line → Finset Vertex) (hcut : ∀ L, cut L ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1)
    (good : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (hgeometry : ∀ f ∈ good, extendFilling sites f ∈ BackwardMoments.rankCollision u v cap i j →
      ∃ L : Line, ∃ tagFirst tagSecond a b : Dart,
      BackwardMoments.rankTag u cap (extendFilling sites f) i = some tagFirst ∧
      BackwardMoments.rankTag u cap (extendFilling sites f) j = some tagSecond ∧
      ((a.bond = tagFirst.bond ∧ b.bond = tagSecond.bond) ∨
        (a.bond = tagSecond.bond ∧ b.bond = tagFirst.bond)) ∧
      ∃ supply : TaggedArcLineSupply (cut L) (BackwardMoments.smallCut u) (extendFilling sites f) a b,
        minimumContacts ≤ supply.returns.card) :
    (minimumContacts : ℝ≥0∞) *
      iidLaw q hq (BackwardMoments.rankCollision u v cap i j ∩
        ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (good : Set (sites → Pairing)))) ≤
      16 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let E := good.filter fun f ↦ extendFilling sites f ∈ BackwardMoments.rankCollision u v cap i j
  have hE : (fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (E : Set (sites → Pairing)) =
      BackwardMoments.rankCollision u v cap i j ∩ ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (good : Set (sites → Pairing))) := by
    ext ω
    let Ω := extendFilling sites (fun x : sites ↦ ω x.val)
    have hagree (x : Vertex) (hx : x ∈ BackwardMoments.eventSites u v) : Ω x = ω x :=
      restrict_extend_agree sites ω x (hSites hx)
    have hp : Ω ∈ BackwardMoments.rankCollision u v cap i j ↔ ω ∈ BackwardMoments.rankCollision u v cap i j := by
      change (∃ a, BackwardMoments.belongs u v cap Ω i a ∧ BackwardMoments.belongs u v cap Ω j a) ↔
        ∃ a, BackwardMoments.belongs u v cap ω i a ∧ BackwardMoments.belongs u v cap ω j a
      simp only [BackwardMoments.belongs_congr i _ hagree, BackwardMoments.belongs_congr j _ hagree]
    simp only [Set.mem_preimage, Finset.mem_coe, E, Finset.mem_filter, Set.mem_inter_iff]
    change (_ ∧ Ω ∈ _) ↔ _
    rw [hp, and_comm]
  rw [← hE]
  exact arc_collision_of_supporting_returns_of_tagReaders sites (BackwardMoments.smallCut u) cut hcut
    (fun ω ↦ BackwardMoments.rankTag u cap ω i) (fun ω ↦ BackwardMoments.rankTag u cap ω j)
    (canonicalTag_stable u cap i) (canonicalTag_stable u cap j) q hq E minimumContacts (fun f ↦ by
      obtain ⟨hg, he⟩ := Finset.mem_filter.mp f.property
      exact hgeometry f.val hg he)

end Lorentz.Geometry
