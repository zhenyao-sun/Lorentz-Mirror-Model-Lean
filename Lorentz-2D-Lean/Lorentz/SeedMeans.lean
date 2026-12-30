module

public import Lorentz.SeedLattice
public import Lorentz.LocalCounts.WindowCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory
open scoped BigOperators

/-- A followed list with a long projected displacement and bounded
transverse spread in normalized coordinates. -/
def LatticeSeedWitness (δ : ℝ) (W : Finset Vertex) (origin : Point) (mesh : ℝ)
    (ω : Config) (l : List Dart) : Prop :=
  ∃ (e : Dart) (b : seedDomain δ),
    l.head? = some e ∧ TraceSegment.follows ω l ∧
    (∀ i ≤ l.length, let v := ((successor ω)^[i] e).tail
      let p := seedLatticePoint origin mesh v
      v ∈ W ∧ |p.1| ≤ 8 ∧ |p.2| ≤ 8 ∧
      b.val.2.2.1 ≤ seedShort b.val p ∧ seedShort b.val p ≤ b.val.2.2.2) ∧
    seedLong b.val (seedLatticePoint origin mesh e.tail) = b.val.2.1.1 ∧
    seedLong b.val (seedLatticePoint origin mesh ((successor ω)^[l.length] e).tail) =
      b.val.2.1.2

/-- The actual selected terminal stubs in a tile of the finite seed family. -/
noncomputable def seedCrossings (W : Finset Vertex) (origin : Point) (mesh ε : ℝ)
    (a : SeedData) (ω : Config) : Finset (CutStub (seedCut W origin mesh ε a)) := by
  classical
  exact Finset.univ.filter fun s ↦ SeedGateCrossing origin mesh ε a (s.trace ω)

theorem integrable_seedCrossings (W : Finset Vertex) (origin : Point) (mesh ε : ℝ)
    (a : SeedData) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ ((seedCrossings W origin mesh ε a ω).card : ℝ)) μ := by
  let inside := seedCut W origin mesh ε a
  have hsubset : inside ⊆ W := fun _ hv ↦ (Finset.mem_filter.mp hv).1
  exact LocalCounts.integrable_windowCount_comp (sites := W)
    (fun _ : CutStub inside ↦ ()) (fun _ ↦ inside) id
    (fun _ ↦ SeedGateCrossing origin mesh ε a) (fun _ ↦ hsubset) μ Nat.cast

/-- Each followed input with the seed geometry supplies a distinct terminal
crossing in the disjoint union indexed by template, provided the inputs
were bond-disjoint. -/
theorem seed_crossings_cover (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      (∀ a ∈ T,
        (1 + δ / 2) * (seedHeight a.val + 4 * (δ / 128)) ≤
          seedWidth a.val - 4 * (δ / 128)) ∧
      ∀ (W : Finset Vertex) (origin : Point) (mesh : ℝ), 0 < mesh → mesh ≤ 1 / 4 →
      ∀ (ω : Config) (P : Finset (List Dart)),
        (∀ l ∈ P, LatticeSeedWitness δ W origin mesh ω l) →
        (∀ l ∈ P, ∀ m ∈ P, l ≠ m → Disjoint (TraceSegment.support l) (TraceSegment.support m)) →
        P.card ≤ ∑ a ∈ T, (seedCrossings W origin mesh (δ / 128) a.val ω).card := by
  classical
  obtain ⟨T, hshape, hT⟩ := finite_seed_captures_lattice_path δ hδ hδ'
  refine ⟨T, hshape, ?_⟩
  intro W origin mesh hmesh hmesh' ω P hw hd
  let ε := δ / 128
  let Cross (a : seedDomain δ) := CutStub (seedCut W origin mesh ε a.val)
  let traces (p : Sigma Cross) := p.2.trace ω
  let S (a : seedDomain δ) := seedCrossings W origin mesh ε a.val ω
  have hex (l : P) : ∃ p : Sigma Cross, p ∈ T.sigma S ∧ (traces p).Sublist l.val := by
    obtain ⟨e, b, hhead, hf, hlocal, hleft, hright⟩ := hw l.val l.property
    obtain ⟨a, ha, s, hsub, hcross⟩ := hT W origin mesh hmesh hmesh' ω e l.val b
      hhead hf hlocal hleft hright
    exact ⟨⟨a,s⟩, Finset.mem_sigma.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross⟩⟩,
      hsub⟩
  choose select hsel hsub using hex
  have hinj : Function.Injective select := by
    intro l m he
    by_contra hne
    have hdj := hd l.val l.property m.val m.property (fun hh ↦ hne (Subtype.ext hh))
    obtain ⟨s, _, hs, _⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp (hsel l)).2).2
    have hs' : s ∈ traces (select l) := by
      change (traces (select l)).head? = some s at hs
      rcases hh : traces (select l) with _ | ⟨d, t⟩
      · simp [hh] at hs
      · simp [hh] at hs
        simp [hs]
    have hl : s.bond ∈ TraceSegment.support l.val :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ((hsub l).subset hs'))
    have hm : s.bond ∈ TraceSegment.support m.val :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ((hsub m).subset (he ▸ hs')))
    exact Finset.disjoint_left.mp hdj hl hm
  have hcard := Finset.card_le_card_of_injOn select
    (s := (Finset.univ : Finset P)) (t := T.sigma S) (fun l _ ↦ hsel l) hinj.injOn
  simpa only [Finset.card_univ, Fintype.card_coe, Finset.card_sigma, S, ε] using hcard

/-- A positive expected supply of elongated bond-disjoint intervals yields
one template with at least that mean divided by the size of the fixed family. -/
theorem exists_seed_crossing_mean (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      ∀ (W : Finset Vertex) (origin : Point) (mesh : ℝ), 0 < mesh → mesh ≤ 1 / 4 →
      ∀ (μ : Measure Config) [IsFiniteMeasure μ] (P : Config → Finset (List Dart))
        (K : ℝ), 0 < K →
        Integrable (fun ω ↦ ((P ω).card : ℝ)) μ →
        K ≤ (∫ ω, ((P ω).card : ℝ) ∂μ) →
        (∀ ω l, l ∈ P ω → LatticeSeedWitness δ W origin mesh ω l) →
        (∀ ω l, l ∈ P ω → ∀ m, m ∈ P ω →
          l ≠ m → Disjoint (TraceSegment.support l) (TraceSegment.support m)) →
        ∃ a ∈ T,
          (1 + δ / 2) * (seedHeight a.val + 4 * (δ / 128)) ≤
            seedWidth a.val - 4 * (δ / 128) ∧
          K / T.card ≤ ∫ ω, ((seedCrossings W origin mesh (δ / 128) a.val ω).card : ℝ) ∂μ := by
  classical
  obtain ⟨T, hshape, hcover⟩ := seed_crossings_cover δ hδ hδ'
  refine ⟨T, ?_⟩
  intro W origin mesh hmesh hmesh' μ _ P K hK hint hmean hseed hdisj
  let C (a : seedDomain δ) (ω : Config) : ℝ :=
    (seedCrossings W origin mesh (δ / 128) a.val ω).card
  have hC (a : seedDomain δ) : Integrable (C a) μ :=
    integrable_seedCrossings _ _ _ _ _ μ
  have hpoint (ω : Config) : ((P ω).card : ℝ) ≤ ∑ a ∈ T, C a ω := by
    have h := hcover W origin mesh hmesh hmesh' ω (P ω) (hseed ω) (hdisj ω)
    simpa only [Nat.cast_sum, C] using (Nat.cast_le.mpr h :
      ((P ω).card : ℝ) ≤ ↑(∑ a ∈ T, (seedCrossings W origin mesh (δ / 128) a.val ω).card))
  have hsum : K ≤ ∑ a ∈ T, ∫ ω, C a ω ∂μ := by
    rw [← integral_finsetSum T (fun a _ ↦ hC a)]
    exact hmean.trans (integral_mono hint (integrable_finsetSum T (fun a _ ↦ hC a)) hpoint)
  have hT : T.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hsum
    linarith
  obtain ⟨a, ha, hmax⟩ := T.exists_max_image (fun a ↦ ∫ ω, C a ω ∂μ) hT
  refine ⟨a, ha, hshape a ha, (div_le_iff₀ (Nat.cast_pos.mpr hT.card_pos)).mpr ?_⟩
  simpa only [nsmul_eq_mul, mul_comm] using
    hsum.trans (Finset.sum_le_card_nsmul T _ _ hmax)


/-- Enlarging the ambient cut window preserves the original witness path. -/
theorem LatticeSeedWitness.mono_window {δ : ℝ} {W V : Finset Vertex} (hWV : W ⊆ V)
    {origin : Point} {mesh : ℝ} {ω : Config} {l : List Dart}
    (h : LatticeSeedWitness δ W origin mesh ω l) :
    LatticeSeedWitness δ V origin mesh ω l := by
  obtain ⟨e, b, hhead, hf, hloc, hleft, hright⟩ := h
  exact ⟨e, b, hhead, hf, fun i hi ↦ ⟨hWV (hloc i hi).1, (hloc i hi).2⟩, hleft, hright⟩

end Lorentz.Geometry
