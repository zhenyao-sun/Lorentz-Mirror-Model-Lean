module

public import Lorentz.SeedTranslation

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory

/-- Quarter-turn both the seed direction and its coordinate frame. The projected
intervals, margins and dimensions are unchanged. -/
def rotateSeed (a : SeedData) : SeedData := ((-a.1.2, a.1.1), a.2)

def rotatePoint (p : Point) : Point := (-p.2,p.1)

def rotatedWindow (W : Finset Vertex) : Finset Vertex := W.map rotateVertex.toEmbedding

private theorem rotatedDart_head (d : Dart) : d.rotate.head = rotateVertex d.head := by
  rcases d with ⟨⟨x,y⟩, a⟩
  cases a <;> simp [Dart.rotate, Dart.head, rotateVertex, Direction.quarterTurn, Direction.step, add_comm]

private def dartQuarterTurn : Dart ≃ Dart where
  toFun := Dart.rotate
  invFun d := d.rotate.rotate.rotate
  left_inv d := by
    rcases d with ⟨⟨x,y⟩, a⟩
    cases a <;> simp [Dart.rotate, rotateVertex, Direction.quarterTurn]
  right_inv d := by
    rcases d with ⟨⟨x,y⟩, a⟩
    cases a <;> simp [Dart.rotate, rotateVertex, Direction.quarterTurn]

private theorem seedLatticePoint_rotate (v : Vertex) (origin : Point) (mesh : ℝ) :
    seedLatticePoint (rotatePoint origin) mesh (rotateVertex v) =
      rotatePoint (seedLatticePoint origin mesh v) := by
  apply Prod.ext
  · simp [seedLatticePoint, rotateVertex, rotatePoint]
    ring
  · rfl

@[simp] theorem seedLong_rotate (a : SeedData) (p : Point) :
    seedLong (rotateSeed a) (rotatePoint p) = seedLong a p := by
  simp [seedLong, rotateSeed, rotatePoint, add_comm]

@[simp] theorem seedShort_rotate (a : SeedData) (p : Point) :
    seedShort (rotateSeed a) (rotatePoint p) = seedShort a p := by
  simp [seedShort, rotateSeed, rotatePoint, add_comm]

private theorem mem_seedCut_rotate (W : Finset Vertex) (v : Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData) :
    rotateVertex v ∈ seedCut (rotatedWindow W) (rotatePoint o) mesh ε (rotateSeed a) ↔
      v ∈ seedCut W o mesh ε a := by
  simp only [seedCut, Finset.mem_filter, rotatedWindow, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    seedLatticePoint_rotate, seedLong_rotate, seedShort_rotate]
  rfl

private def rotateSeedStub (W : Finset Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData) :
    CutStub (seedCut W o mesh ε a) ≃
      CutStub (seedCut (rotatedWindow W) (rotatePoint o) mesh ε (rotateSeed a)) where
  toFun stub := ⟨stub.dart.rotate, by
      rw [rotatedDart_head, mem_seedCut_rotate]
      exact stub.head_inside,
    fun h ↦ stub.tail_outside ((mem_seedCut_rotate W stub.dart.tail o mesh ε a).mp h)⟩
  invFun stub :=
    let d := dartQuarterTurn.symm stub.dart
    have hd : d.rotate = stub.dart := dartQuarterTurn.apply_symm_apply stub.dart
    ⟨d, (mem_seedCut_rotate W d.head o mesh ε a).mp (rotatedDart_head d ▸ hd.symm ▸ stub.head_inside),
      fun h ↦ stub.tail_outside (hd ▸ (mem_seedCut_rotate W d.tail o mesh ε a).mpr h)⟩
  left_inv stub := LocalCounts.stub_eq_of_dart_eq (dartQuarterTurn.symm_apply_apply stub.dart)
  right_inv stub := LocalCounts.stub_eq_of_dart_eq (dartQuarterTurn.apply_symm_apply stub.dart)

private theorem rotateSeedStub_trace (W : Finset Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData)
    (s : CutStub (seedCut W o mesh ε a)) (ω : Config) :
    ((rotateSeedStub W o mesh ε a) s).trace (rotateConfig ω) = (s.trace ω).map Dart.rotate := by
  let t := (rotateSeedStub W o mesh ε a) s
  have hind (n : ℕ) :
      ((successor (rotateConfig ω))^[n] t.dart).head ∈ seedCut (rotatedWindow W) (rotatePoint o) mesh ε (rotateSeed a) ↔
      ((successor ω)^[n] s.dart).head ∈ seedCut W o mesh ε a := by
    change ((successor (rotateConfig ω))^[n] s.dart.rotate).head ∈ _ ↔ _
    rw [← (rotate_successor ω).iterate_right n s.dart, rotatedDart_head, mem_seedCut_rotate]
  have hidx : t.exitIndex (rotateConfig ω) = s.exitIndex ω := by
    apply le_antisymm
    · exact Nat.find_min' _ (fun hh ↦ s.head_exitIndex _ ((hind _).mp hh))
    · exact Nat.find_min' _ (fun hh ↦ t.head_exitIndex _ ((hind _).mpr hh))
  change t.trace (rotateConfig ω) = _
  apply List.ext_getElem
  · simp [hidx]
  · intro i hi hj
    rw [CutStub.trace_getElem, List.getElem_map, CutStub.trace_getElem]
    exact ((rotate_successor ω).iterate_right i s.dart).symm

private theorem seedGateCrossing_rotate (o : Point) (mesh ε : ℝ) (a : SeedData) (l : List Dart) :
    SeedGateCrossing (rotatePoint o) mesh ε (rotateSeed a) (l.map Dart.rotate) ↔
      SeedGateCrossing o mesh ε a l := by
  have htail (d : Dart) : seedLong (rotateSeed a) (seedLatticePoint (rotatePoint o) mesh d.rotate.tail) =
      seedLong a (seedLatticePoint o mesh d.tail) := by
    change seedLong (rotateSeed a) (seedLatticePoint (rotatePoint o) mesh (rotateVertex d.tail)) = _
    rw [seedLatticePoint_rotate, seedLong_rotate]
  have hhead (d : Dart) : seedLong (rotateSeed a) (seedLatticePoint (rotatePoint o) mesh d.rotate.head) =
      seedLong a (seedLatticePoint o mesh d.head) := by
    rw [rotatedDart_head, seedLatticePoint_rotate, seedLong_rotate]
  rw [SeedGateCrossing, SeedGateCrossing]
  simp only [List.head?_map, List.getLast?_map]
  constructor
  · rintro ⟨first, last, hf, hl, h₁, h₂⟩
    obtain ⟨f, hf₀, he⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨g, hg₀, he'⟩ := Option.map_eq_some_iff.mp hl
    rw [← he, htail] at h₁
    rw [← he', hhead] at h₂
    exact ⟨f, g, hf₀, hg₀, h₁, h₂⟩
  · rintro ⟨f, g, hf, hg, h₁, h₂⟩
    exact ⟨f.rotate, g.rotate, by simp only [hf, Option.map_some],
      by simp only [hg, Option.map_some], by rwa [htail], by rwa [hhead]⟩

/-- Exact quarter-turn reindexing of the terminal count of any seed window. -/
theorem seedCrossings_card_rotate (W : Finset Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData) (ω : Config) :
    (seedCrossings (rotatedWindow W) (rotatePoint o) mesh ε (rotateSeed a) (rotateConfig ω)).card =
      (seedCrossings W o mesh ε a ω).card := by
  classical
  symm
  apply Finset.card_bij (fun s _ ↦ rotateSeedStub W o mesh ε a s)
  · intro s hs
    simpa only [seedCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
      rotateSeedStub_trace, seedGateCrossing_rotate] using hs
  · intro s _ t _ he
    exact (rotateSeedStub W o mesh ε a).injective he
  · intro t ht
    let s := (rotateSeedStub W o mesh ε a).symm t
    have he : rotateSeedStub W o mesh ε a s = t := (rotateSeedStub W o mesh ε a).apply_symm_apply t
    refine ⟨s, ?_, he⟩
    rw [← he] at ht
    simpa only [seedCrossings, Finset.mem_filter, Finset.mem_univ, true_and,
      rotateSeedStub_trace, seedGateCrossing_rotate] using ht

/-- The same seed crossing mean is available in the perpendicular direction. -/
theorem mean_seedCrossings_rotate (W : Finset Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData)
    (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((seedCrossings (rotatedWindow W) (rotatePoint o) mesh ε (rotateSeed a) ω).card : ℝ) ∂iidLaw q hq) =
      ∫ ω, ((seedCrossings W o mesh ε a ω).card : ℝ) ∂iidLaw q hq := by
  let f (ω : Config) : ℝ := (seedCrossings (rotatedWindow W) (rotatePoint o) mesh ε (rotateSeed a) ω).card
  have hm : Measurable rotateConfig := .of_eval fun v ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm v))
  have hf : AEStronglyMeasurable f ((iidLaw q hq).map rotateConfig) := by
    rw [iidLaw_rotate]
    exact (integrable_seedCrossings _ _ _ _ _ _).aestronglyMeasurable
  calc
    _ = ∫ ω, f ω ∂(iidLaw q hq).map rotateConfig := by rw [iidLaw_rotate]
    _ = ∫ ω, f (rotateConfig ω) ∂iidLaw q hq := integral_map hm.aemeasurable hf
    _ = _ := by simp only [f, seedCrossings_card_rotate]

end Lorentz.Geometry
