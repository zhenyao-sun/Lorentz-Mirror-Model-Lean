module

public import Lorentz.SeedRotation
public import Lorentz.AxialSeed.Symmetry

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory Lorentz.AxialSeed

/-- Reflection reverses the transverse coordinate and reflects the long
unit direction. Its four effective gate lines are the reflected lines. -/
def reflectSeed (a : SeedData) : SeedData :=
  ((-a.1.1,a.1.2),a.2.1,(-a.2.2.2,-a.2.2.1))

def reflectPoint (p : Point) : Point := (-p.1,p.2)

def reflectedSeedWindow (W : Finset Vertex) : Finset Vertex := W.map reflectVertex.toEmbedding

@[simp] theorem seedLong_reflect (a : SeedData) (p : Point) :
    seedLong (reflectSeed a) (reflectPoint p) = seedLong a p := by
  simp [seedLong,reflectSeed,reflectPoint]

@[simp] theorem seedShort_reflect (a : SeedData) (p : Point) :
    seedShort (reflectSeed a) (reflectPoint p) = -seedShort a p := by
  simp [seedShort,reflectSeed,reflectPoint]
  ring

private theorem seedLatticePoint_reflect (v : Vertex) (o : Point) (mesh : ℝ) :
    seedLatticePoint (reflectPoint o) mesh (reflectVertex v) =
      reflectPoint (seedLatticePoint o mesh v) := by
  apply Prod.ext
  · simp [reflectPoint,reflectVertex,seedLatticePoint]
    ring
  · rfl

private theorem mem_seedCut_reflect (W : Finset Vertex) (v : Vertex) (o : Point)
    (mesh ε : ℝ) (a : SeedData) :
    reflectVertex v ∈ seedCut (reflectedSeedWindow W) (reflectPoint o) mesh ε (reflectSeed a) ↔
      v ∈ seedCut W o mesh ε a := by
  have hW : reflectVertex v ∈ reflectedSeedWindow W ↔ v ∈ W := by
    unfold reflectedSeedWindow
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  dsimp only [seedCut]
  rw [Finset.mem_filter,Finset.mem_filter,hW,seedLatticePoint_reflect,
    seedLong_reflect,seedShort_reflect]
  change (_ ∧ _ ∧ _ ∧ -a.2.2.2-2*ε < _ ∧ _ < -a.2.2.1+2*ε) ↔ _
  constructor
  · rintro ⟨hV,hL,hR,hB,hT⟩
    exact ⟨hV,hL,hR,by linarith,by linarith⟩
  · rintro ⟨hV,hL,hR,hB,hT⟩
    exact ⟨hV,hL,hR,by linarith,by linarith⟩

private theorem reflectDart_reflectDart (d : Dart) : reflectDart (reflectDart d) = d := by
  rcases d with ⟨⟨x,y⟩,k⟩
  cases k <;> simp [reflectDart,reflectDirection,reflectVertex]

private def reflectDartEquiv : Dart ≃ Dart :=
  ⟨reflectDart,reflectDart,reflectDart_reflectDart,reflectDart_reflectDart⟩

private def reflectSeedStub (W : Finset Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData) :
    CutStub (seedCut W o mesh ε a) ≃
      CutStub (seedCut (reflectedSeedWindow W) (reflectPoint o) mesh ε (reflectSeed a)) where
  toFun s := ⟨reflectDart s.dart,by rw [reflect_head,mem_seedCut_reflect]; exact s.head_inside,
    by change reflectVertex s.dart.tail ∉ _; rw [mem_seedCut_reflect]; exact s.tail_outside⟩
  invFun s :=
    let d := reflectDartEquiv.symm s.dart
    have hd : reflectDart d = s.dart := reflectDartEquiv.apply_symm_apply _
    ⟨d,(mem_seedCut_reflect W d.head o mesh ε a).mp
      (reflect_head d ▸ hd.symm ▸ s.head_inside),
      fun h ↦ s.tail_outside (hd ▸ (mem_seedCut_reflect W d.tail o mesh ε a).mpr h)⟩
  left_inv s := LocalCounts.stub_eq_of_dart_eq (reflectDartEquiv.symm_apply_apply s.dart)
  right_inv s := LocalCounts.stub_eq_of_dart_eq (reflectDartEquiv.apply_symm_apply s.dart)

private theorem reflectSeedStub_trace (W : Finset Vertex) (o : Point) (mesh ε : ℝ) (a : SeedData)
    (s : CutStub (seedCut W o mesh ε a)) (ω : Config) :
    ((reflectSeedStub W o mesh ε a) s).trace (reflectConfig ω) = (s.trace ω).map reflectDart := by
  let t := (reflectSeedStub W o mesh ε a) s
  have hind (n : ℕ) :
      ((successor (reflectConfig ω))^[n] t.dart).head ∈
        seedCut (reflectedSeedWindow W) (reflectPoint o) mesh ε (reflectSeed a) ↔
      ((successor ω)^[n] s.dart).head ∈ seedCut W o mesh ε a := by
    change ((successor (reflectConfig ω))^[n] (reflectDart s.dart)).head ∈ _ ↔ _
    rw [← (reflect_successor ω).iterate_right n s.dart,reflect_head,mem_seedCut_reflect]
  have hidx : t.exitIndex (reflectConfig ω) = s.exitIndex ω := by
    apply le_antisymm
    · exact Nat.find_min' _ (fun h ↦ s.head_exitIndex _ ((hind _).mp h))
    · exact Nat.find_min' _ (fun h ↦ t.head_exitIndex _ ((hind _).mpr h))
  change t.trace (reflectConfig ω) = _
  apply List.ext_getElem
  · simp [hidx]
  · intro i hi hj
    rw [CutStub.trace_getElem,List.getElem_map,CutStub.trace_getElem]
    exact ((reflect_successor ω).iterate_right i s.dart).symm

private theorem seedGateCrossing_reflect (o : Point) (mesh ε : ℝ) (a : SeedData) (l : List Dart) :
    SeedGateCrossing (reflectPoint o) mesh ε (reflectSeed a) (l.map reflectDart) ↔
      SeedGateCrossing o mesh ε a l := by
  have ht (d : Dart) : seedLong (reflectSeed a) (seedLatticePoint (reflectPoint o) mesh
      (reflectDart d).tail) = seedLong a (seedLatticePoint o mesh d.tail) := by
    change seedLong (reflectSeed a) (seedLatticePoint (reflectPoint o) mesh
      (reflectVertex d.tail)) = _
    rw [seedLatticePoint_reflect,seedLong_reflect]
  have hh (d : Dart) : seedLong (reflectSeed a) (seedLatticePoint (reflectPoint o) mesh
      (reflectDart d).head) = seedLong a (seedLatticePoint o mesh d.head) := by
    rw [reflect_head,seedLatticePoint_reflect,seedLong_reflect]
  rw [SeedGateCrossing,SeedGateCrossing]
  simp only [List.head?_map,List.getLast?_map]
  constructor
  · rintro ⟨first,last,hf,hl,hlo,hhi⟩
    obtain ⟨f,hf',rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨g,hg',rfl⟩ := Option.map_eq_some_iff.mp hl
    rw [ht] at hlo
    rw [hh] at hhi
    exact ⟨f,g,hf',hg',hlo,hhi⟩
  · rintro ⟨f,g,hf,hg,hlo,hhi⟩
    exact ⟨reflectDart f,reflectDart g,by simp only [hf,Option.map_some],
      by simp only [hg,Option.map_some],by simpa only [ht],by simpa only [hh]⟩

theorem seedCrossings_card_reflect (W : Finset Vertex) (o : Point) (mesh ε : ℝ)
    (a : SeedData) (ω : Config) :
    (seedCrossings (reflectedSeedWindow W) (reflectPoint o) mesh ε (reflectSeed a) (reflectConfig ω)).card =
      (seedCrossings W o mesh ε a ω).card := by
  classical
  symm
  apply Finset.card_bij (fun s _ ↦ reflectSeedStub W o mesh ε a s)
  · intro s hs
    simpa only [seedCrossings,Finset.mem_filter,Finset.mem_univ,true_and,
      reflectSeedStub_trace,seedGateCrossing_reflect] using hs
  · intro s _ t _ h
    exact (reflectSeedStub W o mesh ε a).injective h
  · intro t ht
    let s := (reflectSeedStub W o mesh ε a).symm t
    have he : reflectSeedStub W o mesh ε a s = t := (reflectSeedStub W o mesh ε a).apply_symm_apply t
    refine ⟨s,?_,he⟩
    rw [← he] at ht
    simpa only [seedCrossings,Finset.mem_filter,Finset.mem_univ,true_and,
      reflectSeedStub_trace,seedGateCrossing_reflect] using ht

/-- Reflection preserves the true iid mean of an elongated seed. -/
theorem mean_seedCrossings_reflect (W : Finset Vertex) (o : Point) (mesh ε : ℝ)
    (a : SeedData) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (∫ ω, ((seedCrossings (reflectedSeedWindow W) (reflectPoint o) mesh ε (reflectSeed a) ω).card : ℝ)
      ∂iidLaw q hq) = ∫ ω, ((seedCrossings W o mesh ε a ω).card : ℝ) ∂iidLaw q hq := by
  let f (ω : Config) : ℝ := (seedCrossings (reflectedSeedWindow W) (reflectPoint o) mesh ε (reflectSeed a) ω).card
  have hm : Measurable reflectConfig := .of_eval fun v ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (reflectVertex.symm v))
  have hf : AEStronglyMeasurable f ((iidLaw q hq).map reflectConfig) := by
    rw [iidLaw_reflect]
    exact (integrable_seedCrossings _ _ _ _ _ _).aestronglyMeasurable
  calc
    _ = ∫ ω, f ω ∂(iidLaw q hq).map reflectConfig := by rw [iidLaw_reflect]
    _ = ∫ ω, f (reflectConfig ω) ∂iidLaw q hq := integral_map hm.aemeasurable hf
    _ = _ := by simp only [f,seedCrossings_card_reflect]

end Lorentz.Geometry
