module

public import Lorentz.RegularSeed

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory

private theorem translatedDart_head (c : Vertex) (d : Dart) :
    (d.translate c).head = d.head + c := by
  simp [Dart.translate, Dart.head, add_right_comm]

private theorem seedLatticePoint_translate (c v : Vertex) (origin : Point) (mesh : ℝ) :
    seedLatticePoint (origin + Vertex.toPoint c) mesh (v+c) = seedLatticePoint origin mesh v := by
  apply Prod.ext <;> simp [seedLatticePoint, Vertex.toPoint]

private theorem mem_seedCut_translate (c v : Vertex) (r : ℕ) (mesh ε : ℝ) (a : SeedData) :
    v + c ∈ seedCut (square c r) (Vertex.toPoint c) mesh ε a ↔
      v ∈ seedCut (square 0 r) (Vertex.toPoint 0) mesh ε a := by
  have h : v+c ∈ square c r ↔ v ∈ square 0 r := by
    simp only [mem_square, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    omega
  have hp : seedLatticePoint (Vertex.toPoint c) mesh (v+c) =
      seedLatticePoint (Vertex.toPoint 0) mesh v := by
    simpa [Vertex.toPoint] using seedLatticePoint_translate c v (Vertex.toPoint 0) mesh
  simp only [seedCut, Finset.mem_filter, h, hp]

private def translateSeedStub (c : Vertex) (r : ℕ) (mesh ε : ℝ) (a : SeedData) :
    CutStub (seedCut (square 0 r) (Vertex.toPoint 0) mesh ε a) ≃
      CutStub (seedCut (square c r) (Vertex.toPoint c) mesh ε a) where
  toFun s := ⟨s.dart.translate c, by
      rw [translatedDart_head, mem_seedCut_translate]
      exact s.head_inside,
    by
      change s.dart.tail + c ∉ _
      rw [mem_seedCut_translate]
      exact s.tail_outside⟩
  invFun s := ⟨s.dart.translate (-c), by
      rw [translatedDart_head, ← mem_seedCut_translate c]
      simpa using s.head_inside,
    by
      change s.dart.tail + -c ∉ _
      rw [← mem_seedCut_translate c]
      simpa using s.tail_outside⟩
  left_inv s := LocalCounts.stub_eq_of_dart_eq (by simp [Dart.translate])
  right_inv s := LocalCounts.stub_eq_of_dart_eq (by simp [Dart.translate])

private theorem translateSeedStub_trace (c : Vertex) (r : ℕ) (mesh ε : ℝ) (a : SeedData)
    (s : CutStub (seedCut (square 0 r) (Vertex.toPoint 0) mesh ε a)) (ω : Config) :
    ((translateSeedStub c r mesh ε a) s).trace ω =
      (s.trace (translateConfig c ω)).map (Dart.translate c) := by
  let t := (translateSeedStub c r mesh ε a) s
  have hind (n : ℕ) :
      ((successor ω)^[n] t.dart).head ∈ seedCut (square c r) (Vertex.toPoint c) mesh ε a ↔
      ((successor (translateConfig c ω))^[n] s.dart).head ∈
        seedCut (square 0 r) (Vertex.toPoint 0) mesh ε a := by
    change ((successor ω)^[n] (s.dart.translate c)).head ∈ _ ↔ _
    rw [← (translate_successor c ω).iterate_right n s.dart, translatedDart_head, mem_seedCut_translate]
  have hidx : t.exitIndex ω = s.exitIndex (translateConfig c ω) := by
    apply le_antisymm
    · exact Nat.find_min' _ (fun hh ↦ s.head_exitIndex _ ((hind _).mp hh))
    · exact Nat.find_min' _ (fun hh ↦ t.head_exitIndex _ ((hind _).mpr hh))
  change t.trace ω = _
  apply List.ext_getElem
  · simp [hidx]
  · intro i hi hj
    rw [CutStub.trace_getElem, List.getElem_map, CutStub.trace_getElem]
    exact ((translate_successor c ω).iterate_right i s.dart).symm

private theorem SeedGateCrossing_translate (c : Vertex) (mesh ε : ℝ) (a : SeedData) (l : List Dart) :
    SeedGateCrossing (Vertex.toPoint c) mesh ε a (l.map (Dart.translate c)) ↔
      SeedGateCrossing (Vertex.toPoint 0) mesh ε a l := by
  have hx (v : Vertex) : seedLatticePoint (Vertex.toPoint c) mesh (v+c) =
      seedLatticePoint (Vertex.toPoint 0) mesh v := by
    simpa [Vertex.toPoint] using seedLatticePoint_translate c v (Vertex.toPoint 0) mesh
  rw [SeedGateCrossing, SeedGateCrossing]
  simp only [List.head?_map, List.getLast?_map]
  constructor
  · rintro ⟨first, last, hf, hl, h₁, h₂⟩
    obtain ⟨f, hf₀, he⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨g, hg₀, he'⟩ := Option.map_eq_some_iff.mp hl
    rw [← he] at h₁
    rw [← he'] at h₂
    exact ⟨f, g, hf₀, hg₀, by simpa only [Dart.translate, hx] using h₁,
      by simpa only [translatedDart_head, hx] using h₂⟩
  · rintro ⟨f, g, hf, hg, h₁, h₂⟩
    exact ⟨f.translate c, g.translate c, by simp only [hf, Option.map_some],
      by simp only [hg, Option.map_some],
      by simpa only [Dart.translate, hx] using h₁, by simpa only [translatedDart_head, hx] using h₂⟩

/-- Integer translation reindexes the crossings of the same oriented seed. -/
theorem seedCrossings_card_translate (c : Vertex) (r : ℕ) (mesh ε : ℝ) (a : SeedData) (ω : Config) :
    (seedCrossings (square c r) (Vertex.toPoint c) mesh ε a ω).card =
      (seedCrossings (square 0 r) (Vertex.toPoint 0) mesh ε a (translateConfig c ω)).card := by
  classical
  symm
  apply Finset.card_bij (fun s _ ↦ translateSeedStub c r mesh ε a s)
  · intro s hs
    simpa only [seedCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
      translateSeedStub_trace, SeedGateCrossing_translate] using hs
  · intro s _ t _ he
    exact (translateSeedStub c r mesh ε a).injective he
  · intro t ht
    let s := (translateSeedStub c r mesh ε a).symm t
    have he : translateSeedStub c r mesh ε a s = t := (translateSeedStub c r mesh ε a).apply_symm_apply t
    refine ⟨s, ?_, he⟩
    rw [← he] at ht
    simpa only [seedCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
      translateSeedStub_trace, SeedGateCrossing_translate] using ht

/-- Under the stationary iid law the mean of a fixed seed is translation invariant. -/
theorem mean_seedCrossings_translate (c : Vertex) (r : ℕ) (mesh ε : ℝ) (a : SeedData)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((seedCrossings (square c r) (Vertex.toPoint c) mesh ε a ω).card : ℝ) ∂iidLaw q hq) =
      ∫ ω, ((seedCrossings (square 0 r) (Vertex.toPoint 0) mesh ε a ω).card : ℝ) ∂iidLaw q hq := by
  simp only [seedCrossings_card_translate c r mesh ε a]
  let f (ω : Config) : ℝ := (seedCrossings (square 0 r) (Vertex.toPoint 0) mesh ε a ω).card
  have hm : Measurable (translateConfig c) := .of_eval fun v ↦ measurable_pi_apply (v+c)
  have hf : AEStronglyMeasurable f ((iidLaw q hq).map (translateConfig c)) := by
    rw [iidLaw_translate]
    exact (integrable_seedCrossings _ _ _ _ _ _).aestronglyMeasurable
  change (∫ ω, f (translateConfig c ω) ∂iidLaw q hq) = ∫ ω, f ω ∂iidLaw q hq
  rw [← integral_map hm.aemeasurable hf, iidLaw_translate]

/-- One fixed seed chosen at a regular scale works at every lattice translate. -/
theorem exists_regular_seed_crossing_mean_uniform_translate :
    ∃ T : Finset (seedDomain regularSeedDelta),
      ∀ (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ), 5 ≤ u →
        1 / (2 : ℝ)^u ≤ regularSeedDelta → RegularOne (κ q hq) u → 4 ≤ κ q hq u →
        ∃ a ∈ T,
          (1 + regularSeedDelta/2) * (seedHeight a.val + 4 * (regularSeedDelta/128)) ≤
            seedWidth a.val - 4 * (regularSeedDelta/128) ∧
          ∀ c : Vertex, (κ q hq u / 2) / T.card ≤
            ∫ ω, ((seedCrossings (square c (64 * 2^u)) (Vertex.toPoint c)
              (regularSeedMesh u) (regularSeedDelta/128) a.val ω).card : ℝ) ∂iidLaw q hq := by
  obtain ⟨T, hT⟩ := exists_regular_seed_crossing_mean
  refine ⟨T, ?_⟩
  intro q hq u hu hmesh hreg hk
  obtain ⟨a, ha, hshape, hmean⟩ := hT q hq u hu hmesh hreg hk
  exact ⟨a, ha, hshape, fun c ↦ (mean_seedCrossings_translate c _ _ _ _ _ _).symm ▸ hmean⟩

end Lorentz.Geometry
