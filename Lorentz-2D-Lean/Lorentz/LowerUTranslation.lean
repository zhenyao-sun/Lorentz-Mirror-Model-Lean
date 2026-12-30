module

public import Lorentz.LowerUAxialTemplates

@[expose] public section

namespace Lorentz.Geometry

open Function MeasureTheory Lorentz.Surgery Lorentz.LocalCounts Lorentz.Adaptive

private theorem latticeBox_translate_iff (z v : Vertex) (a b c d : ℤ) :
    v+z ∈ latticeBox (a+z.1) (b+z.1) (c+z.2) (d+z.2) ↔ v ∈ latticeBox a b c d := by
  simp only [mem_latticeBox,Prod.fst_add,Prod.snd_add,add_le_add_iff_right]

private theorem dart_translate_head (z : Vertex) (e : Dart) :
    (e.translate z).head = e.head+z := by simp [Dart.translate,Dart.head,add_right_comm]

private def translateBoxStub (z : Vertex) (a b c d : ℤ) :
    CutStub (latticeBox a b c d) ≃ CutStub (latticeBox (a+z.1) (b+z.1) (c+z.2) (d+z.2)) where
  toFun s := ⟨s.dart.translate z,by rw [dart_translate_head,latticeBox_translate_iff]; exact s.head_inside,
    by change s.dart.tail+z ∉ _; rw [latticeBox_translate_iff]; exact s.tail_outside⟩
  invFun s := ⟨s.dart.translate (-z),by
    rw [dart_translate_head,← latticeBox_translate_iff z]
    simpa using s.head_inside,by
    change s.dart.tail + -z ∉ _
    rw [← latticeBox_translate_iff z]
    simpa using s.tail_outside⟩
  left_inv s := stub_eq_of_dart_eq (by simp [Dart.translate])
  right_inv s := stub_eq_of_dart_eq (by simp [Dart.translate])

private theorem translateBoxStub_trace (z : Vertex) (a b c d : ℤ)
    (s : CutStub (latticeBox a b c d)) (ω : Config) :
    ((translateBoxStub z a b c d) s).trace ω =
      (s.trace (translateConfig z ω)).map (Dart.translate z) := by
  let t := (translateBoxStub z a b c d) s
  have hind (n : ℕ) : ((successor ω)^[n] t.dart).head ∈ latticeBox (a+z.1) (b+z.1) (c+z.2) (d+z.2) ↔
      ((successor (translateConfig z ω))^[n] s.dart).head ∈ latticeBox a b c d := by
    change ((successor ω)^[n] (s.dart.translate z)).head ∈ _ ↔ _
    rw [← (translate_successor z ω).iterate_right n s.dart,dart_translate_head,latticeBox_translate_iff]
  have hidx : t.exitIndex ω = s.exitIndex (translateConfig z ω) := by
    apply le_antisymm
    · exact Nat.find_min' _ (fun h ↦ s.head_exitIndex _ ((hind _).mp h))
    · exact Nat.find_min' _ (fun h ↦ t.head_exitIndex _ ((hind _).mpr h))
  change t.trace ω = _
  apply List.ext_getElem
  · simp [hidx]
  · intro i hi hj
    rw [CutStub.trace_getElem,List.getElem_map,CutStub.trace_getElem]
    exact ((translate_successor z ω).iterate_right i s.dart).symm

private theorem axialBoxGate_translate (dir : Direction) (z : Vertex) (a b c d : ℤ)
    (l : List Dart) :
    axialBoxGateTest dir (a+z.1) (b+z.1) (c+z.2) (d+z.2) (l.map (Dart.translate z)) ↔
      axialBoxGateTest dir a b c d l := by
  have hBounds :
      (axialBoxLimits dir (a+z.1) (b+z.1) (c+z.2) (d+z.2)).1.1 =
        (axialBoxLimits dir a b c d).1.1 + (axialCoordinates dir z).1 ∧
      (axialBoxLimits dir (a+z.1) (b+z.1) (c+z.2) (d+z.2)).1.2 =
        (axialBoxLimits dir a b c d).1.2 + (axialCoordinates dir z).1 := by
    cases dir <;> simp [axialBoxLimits,axialCoordinates,add_comm]
  have hVert (v : Vertex) : (axialCoordinates dir (v+z)).1 =
      (axialCoordinates dir v).1 + (axialCoordinates dir z).1 := by
    cases dir <;> simp [axialCoordinates,add_comm]
  unfold axialBoxGateTest
  simp only [List.head?_map,List.getLast?_map]
  constructor
  · rintro ⟨f,g,hf,hg,hl,hr⟩
    obtain ⟨f',hf',hfEq⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨g',hg',hgEq⟩ := Option.map_eq_some_iff.mp hg
    rw [← hfEq,show (f'.translate z).tail = f'.tail+z from rfl,hVert,hBounds.1,
      add_lt_add_iff_right] at hl
    rw [← hgEq,dart_translate_head,hVert,hBounds.2,add_lt_add_iff_right] at hr
    exact ⟨f',g',hf',hg',hl,hr⟩
  · rintro ⟨f,g,hf,hg,hl,hr⟩
    refine ⟨f.translate z,g.translate z,by simp [hf],by simp [hg],?_,?_⟩
    · rw [show (f.translate z).tail = f.tail+z from rfl,hVert,hBounds.1,add_lt_add_iff_right]
      exact hl
    · rw [dart_translate_head,hVert,hBounds.2,add_lt_add_iff_right]
      exact hr

theorem orientedBoxCount_translate (dir : Direction) (z : Vertex) (a b c d : ℤ) (ω : Config) :
    orientedWindowCount (latticeBox (a+z.1) (b+z.1) (c+z.2) (d+z.2))
      (axialBoxGateTest dir (a+z.1) (b+z.1) (c+z.2) (d+z.2)) ω =
        orientedWindowCount (latticeBox a b c d) (axialBoxGateTest dir a b c d) (translateConfig z ω) := by
  classical
  unfold orientedWindowCount windowCount terminalCount
  symm
  apply Finset.card_bij (fun a _ ↦ translateBoxStub z _ _ _ _ a)
  · intro a ha
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,id_eq,translateBoxStub_trace,axialBoxGate_translate] using ha
  · intro a _ b _ he
    exact (translateBoxStub z _ _ _ _).injective he
  · intro b hb
    let a := (translateBoxStub z _ _ _ _).symm b
    have he : translateBoxStub z _ _ _ _ a = b := (translateBoxStub z _ _ _ _).apply_symm_apply b
    refine ⟨a,?_,he⟩
    rw [← he] at hb
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,id_eq,translateBoxStub_trace,axialBoxGate_translate] using hb

theorem mean_orientedBoxCount_translate (q : ℝ) (hq : 0 < q ∧ q < 1)
    (dir : Direction) (z : Vertex) (a b c d : ℤ) :
    (∫ ω, (orientedWindowCount (latticeBox (a+z.1) (b+z.1) (c+z.2) (d+z.2))
      (axialBoxGateTest dir (a+z.1) (b+z.1) (c+z.2) (d+z.2)) ω : ℝ) ∂iidLaw q hq) =
    ∫ ω, (orientedWindowCount (latticeBox a b c d) (axialBoxGateTest dir a b c d) ω : ℝ) ∂iidLaw q hq := by
  simp_rw [orientedBoxCount_translate dir z a b c d]
  have hm : Measurable (translateConfig z) := .of_eval fun v ↦ measurable_pi_apply (v+z)
  let f (ω : Config) : ℝ := orientedWindowCount (latticeBox a b c d) (axialBoxGateTest dir a b c d) ω
  have hf : AEStronglyMeasurable f ((iidLaw q hq).map (translateConfig z)) := by
    rw [iidLaw_translate]
    exact (LocalCounts.integrable_windowCount_comp (sites := latticeBox a b c d)
      (fun _ : CutStub (latticeBox a b c d) ↦ ()) (fun _ ↦ latticeBox a b c d) id
      (fun _ ↦ axialBoxGateTest dir a b c d) (fun _ ↦ Finset.Subset.rfl) (iidLaw q hq)
      Nat.cast).aestronglyMeasurable
  change (∫ ω, f (translateConfig z ω) ∂iidLaw q hq) = _
  rw [← integral_map hm.aemeasurable hf,iidLaw_translate]

/-- Stationarity reduces the three axial means from all rounded U centers
to the mean at one fixed center. -/
theorem lowerUMeans_translate (q : ℝ) (hq : 0 < q ∧ q < 1) (x y m : ℤ) :
    ((∫ ω, (orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω : ℝ) ∂iidLaw q hq) =
      ∫ ω, (orientedWindowCount (lowerULeft 0 0 m) (lowerULeftTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ∧
    ((∫ ω, (orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω : ℝ) ∂iidLaw q hq) =
      ∫ ω, (orientedWindowCount (lowerUCenter 0 0 m) (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ∧
    ((∫ ω, (orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω : ℝ) ∂iidLaw q hq) =
      ∫ ω, (orientedWindowCount (lowerURight 0 0 m) (lowerURightTest 0 0 m) ω : ℝ) ∂iidLaw q hq) := by
  simp_rw [lowerULeft_count_eq_axialGate,lowerUCenter_count_eq_axialGate,lowerURight_count_eq_axialGate]
  simp only [lowerULeft,lowerUCenter,lowerURight,zero_add,zero_sub]
  refine ⟨?_,?_,?_⟩
  · have h := mean_orientedBoxCount_translate q hq .north (x,y) (-89*m) (-87*m) 1 (90*m)
    simpa [sub_eq_add_neg,neg_mul,add_comm] using h
  · have h := mean_orientedBoxCount_translate q hq .east (x,y) (-90*m) (90*m) (87*m) (89*m)
    simpa [sub_eq_add_neg,neg_mul,add_comm] using h
  · have h := mean_orientedBoxCount_translate q hq .south (x,y) (87*m) (89*m) 1 (91*m)
    simpa [sub_eq_add_neg,neg_mul,add_comm] using h

theorem axialURectangleMeansAbove_of_centred_means (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c threshold : ℝ)
    (hMean : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u →
      let m : ℕ := 2^(u-15)
      (c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerULeft 0 0 m)
        (lowerULeftTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq u ≤ ∫ ω, (orientedWindowCount (lowerURight 0 0 m)
        (lowerURightTest 0 0 m) ω : ℝ) ∂iidLaw q hq)) :
    AxialURectangleMeansAbove q hq c threshold := by
  intro u hu hreg hlarge x y
  let m : ℕ := 2^(u-15)
  obtain ⟨hL,hC,hR⟩ := lowerUMeans_translate q hq x y (m : ℤ)
  dsimp only
  rw [hL,hC,hR]
  exact hMean u hu hreg hlarge

end Lorentz.Geometry
