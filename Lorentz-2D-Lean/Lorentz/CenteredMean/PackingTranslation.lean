module

public import Lorentz.FiniteTrace
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.CenteredMean

open Function MeasureTheory

private theorem translate_dart_inj (d : Vertex) : Injective (Dart.translate d) := by
  intro a b h
  have ht := add_right_cancel (congrArg Dart.tail h)
  have hd := congrArg Dart.direction h
  exact Dart.ext ht hd

private theorem translate_dart_head (d : Vertex) (e : Dart) :
    (e.translate d).head = e.head + d := by
  simp [Dart.translate, Dart.head, add_right_comm]

private theorem translate_point (d : Vertex) (e : Dart) (t : ℝ) :
    (e.translate d).point t = e.point t + Vertex.toPoint d := by
  unfold Dart.point
  rw [translate_dart_head]
  simp only [Dart.translate]
  apply Prod.ext <;> simp [Vertex.toPoint] <;> ring

private theorem translate_reverse (d : Vertex) (e : Dart) :
    (e.translate d).reverse = e.reverse.translate d :=
  Dart.ext (translate_dart_head d e) rfl

private def translateBond (d : Vertex) (B : Finset Dart) : Finset Dart :=
  B.image (Dart.translate d)

private theorem bond_translate (d : Vertex) (e : Dart) :
    (e.translate d).bond = translateBond d e.bond := by
  simp [translateBond, Dart.bond, translate_reverse]

private theorem translateBond_inj (d : Vertex) : Injective (translateBond d) :=
  Finset.image_injective (translate_dart_inj d)

private def translateSupport (d : Vertex) (S : Finset (Finset Dart)) : Finset (Finset Dart) :=
  S.image (translateBond d)

private theorem translateSupport_inj (d : Vertex) : Injective (translateSupport d) :=
  Finset.image_injective (translateBond_inj d)

private theorem support_translate (d : Vertex) (l : List Dart) :
    TraceSegment.support (l.map (Dart.translate d)) = translateSupport d (TraceSegment.support l) := by
  unfold TraceSegment.support translateSupport
  ext B
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e.bond, ⟨e, he, rfl⟩, (bond_translate d e).symm⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e.translate d, ⟨e, he, rfl⟩, by rw [bond_translate]⟩

private theorem square_mem_add (d c v : Vertex) (r : ℕ) :
    v + d ∈ square (c + d) r ↔ v ∈ square c r := by
  simp only [mem_square, Prod.fst_add, Prod.snd_add]
  omega

private theorem window_mem_translate (d c : Vertex) (r : ℕ) (e : Dart) :
    e.translate d ∈ windowDarts (square (c + d) r) ↔ e ∈ windowDarts (square c r) := by
  simp only [mem_windowDarts, translate_dart_head]
  change e.tail + d ∈ square (c + d) r ∧ e.head + d ∈ square (c + d) r ↔ _
  simp only [square_mem_add]

private theorem squarePoints_mem_add (d c : Vertex) (p : Point) (r : ℕ) :
    p + Vertex.toPoint d ∈ squarePoints (c + d) r ↔ p ∈ squarePoints c r := by
  unfold squarePoints
  simp only [Set.mem_ofPred_eq, Vertex.toPoint, Prod.fst_add, Prod.snd_add,
    Int.cast_add]
  constructor <;> rintro ⟨hx₀, hx₁, hy₀, hy₁⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem distance_translate (d : Vertex) (p q : Point) :
    euclideanDistance (p + Vertex.toPoint d) (q + Vertex.toPoint d) =
      euclideanDistance p q := by
  simp [euclideanDistance]

private theorem trimmedPoints_translate (d : Vertex) (l : List Dart) (a b : ℝ) :
    TraceSegment.trimmedPoints (l.map (Dart.translate d)) a b =
      (fun p => p + Vertex.toPoint d) '' TraceSegment.trimmedPoints l a b := by
  ext p
  constructor
  · rintro ⟨i, t, ht, hpt⟩
    let j : Fin l.length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
    refine ⟨(l.get j).point t, ⟨j, t, ?_, rfl⟩, ?_⟩
    · simpa only [List.length_map, j] using ht
    · simpa only [List.get_eq_getElem, List.getElem_map, translate_point, j] using hpt
  · rintro ⟨p, ⟨i, t, ht, hp⟩, rfl⟩
    let j : Fin (l.map (Dart.translate d)).length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
    refine ⟨j, t, ?_, ?_⟩
    · simpa only [List.length_map, j] using ht
    · simpa only [List.get_eq_getElem, List.getElem_map, translate_point, j] using
        congrArg (fun p => p + Vertex.toPoint d) hp

private theorem admissible_translate (d c : Vertex) (ω : Config) (r : ℕ) (span : ℝ)
    (l : List Dart)
    (h : TraceSegment.admissible (translateConfig d ω) (squarePoints c r) span l) :
    TraceSegment.admissible ω (squarePoints (c + d) r) span (l.map (Dart.translate d)) := by
  obtain ⟨hne, hnd, hchain, a, b, ha, hb, hclip, hregion, p, hp, q, hq, hdist⟩ := h
  refine ⟨by simpa using hne, ?_, ?_, a, b, ha, hb, ?_, ?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def, bond_translate] using hnd.map (translateBond_inj d)
  · unfold TraceSegment.follows at hchain ⊢
    rw [List.isChain_map]
    exact hchain.imp fun a b hab =>
      ((translate_successor d ω a).symm).trans (congrArg (Dart.translate d) hab)
  · intro i
    simpa only [List.length_map] using hclip ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  · rw [trimmedPoints_translate]
    rintro _ ⟨p, hp, rfl⟩
    exact (squarePoints_mem_add d c p r).mpr (hregion hp)
  · refine ⟨p + Vertex.toPoint d, ?_, q + Vertex.toPoint d, ?_, ?_⟩
    · rw [trimmedPoints_translate]; exact ⟨p, hp, rfl⟩
    · rw [trimmedPoints_translate]; exact ⟨q, hq, rfl⟩
    · rw [distance_translate]; exact hdist

private theorem packingNumber_translate_le (d c : Vertex) (ω : Config) (r : ℕ) (span : ℝ) :
    packingNumber (translateConfig d ω) (square c (r + 1)) (squarePoints c r) span ≤
      packingNumber ω (square (c + d) (r + 1)) (squarePoints (c + d) r) span := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_packingFamily_card (translateConfig d ω) (square c (r + 1))
    (squarePoints c r) span
  let T := S.image (translateSupport d)
  have hT : PackingFamily ω (square (c + d) (r + 1)) (squarePoints (c + d) r) span T := by
    constructor
    · intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.disjoint_image (translateBond_inj d)).mpr
        (hS.1 ha hb fun h => hne (congrArg (translateSupport d) h))
    · intro s hs
      obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨l, hwindow, hl, hsupport⟩ := hS.2 s₀ hs₀
      refine ⟨l.map (Dart.translate d), ?_, admissible_translate d c ω r span l hl, ?_⟩
      · intro e he
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
        exact (window_mem_translate d c (r + 1) b).mpr (hwindow b hb)
      · rw [support_translate, hsupport]
  have hcard : T.card = S.card := Finset.card_image_of_injective _ (translateSupport_inj d)
  rw [← hmax, ← hcard]
  exact hT.card_le_packingNumber

/-- Translating a square and its configuration reindexes the exact clipped packings. -/
theorem packingNumber_translate_square (d c : Vertex) (ω : Config) (r : ℕ) (span : ℝ) :
    packingNumber ω (square (c + d) (r + 1)) (squarePoints (c + d) r) span =
      packingNumber (translateConfig d ω) (square c (r + 1)) (squarePoints c r) span := by
  apply le_antisymm _ (packingNumber_translate_le d c ω r span)
  have h := packingNumber_translate_le (-d) (c + d) (translateConfig d ω) r span
  have hw : translateConfig (-d) (translateConfig d ω) = ω := by
    funext v
    simp [translateConfig]
  simpa only [hw, add_neg_cancel_right] using h

/-- Packings in a fixed finite square are integrable under any finite law. -/
theorem integrable_squarePacking (μ : Measure Config) [IsFiniteMeasure μ]
    (c : Vertex) (r : ℕ) (span : ℝ) :
    Integrable (fun ω => (packingNumber ω (square c (r + 1)) (squarePoints c r) span : ℝ)) μ := by
  let vertices := square c (r + 1)
  let candidates := ((windowDarts vertices).image Dart.bond).powerset.powerset
  have hm : Measurable (fun ω => (packingNumber ω vertices (squarePoints c r) span : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_packingNumber _ _ _)
  refine Integrable.of_bound hm.aestronglyMeasurable (↑(candidates.sup Finset.card : ℕ))
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (packingNumber_le_candidates ω vertices (squarePoints c r) span)

/-- The exact translation law for the iid mean of the clipped square packing. -/
theorem mean_squarePacking_translate (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : Vertex) (r : ℕ) (span : ℝ) :
    (∫ ω, (packingNumber ω (square c (r + 1)) (squarePoints c r) span : ℝ) ∂iidLaw q hq) =
      ∫ ω, (packingNumber ω (square 0 (r + 1)) (squarePoints 0 r) span : ℝ) ∂iidLaw q hq := by
  let f (ω : Config) : ℝ := packingNumber ω (square 0 (r + 1)) (squarePoints 0 r) span
  have hf (ω : Config) :
      (packingNumber ω (square c (r + 1)) (squarePoints c r) span : ℝ) =
        f (translateConfig c ω) := by
    simpa only [zero_add, f] using
      congrArg (fun n : ℕ => (n : ℝ)) (packingNumber_translate_square c 0 ω r span)
  simp only [hf]
  have hm : Measurable (translateConfig c) := .of_eval fun v => measurable_pi_apply (v + c)
  have hfm : AEStronglyMeasurable f ((iidLaw q hq).map (translateConfig c)) := by
    rw [iidLaw_translate]
    exact (integrable_squarePacking _ _ _ _).aestronglyMeasurable
  rw [← integral_map hm.aemeasurable hfm, iidLaw_translate]

end Lorentz.CenteredMean
