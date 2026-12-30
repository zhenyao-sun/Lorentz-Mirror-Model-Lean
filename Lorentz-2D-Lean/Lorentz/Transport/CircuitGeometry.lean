module

public import Lorentz.Transport.CircuitCost
public import Lorentz.Transport.ContactRoute
public import Lorentz.ExtremalWalk
public import Lorentz.TraceDiameter

@[expose] public section

namespace Lorentz.Transport

open Geometry

def latticeCoordinate : Axis → Vertex → ℤ
  | .horizontal, x => x.1
  | .vertical, x => x.2

theorem coord_at_vertex (a : Axis) (x : Vertex) :
    a.coord x.toPoint = (latticeCoordinate a x : ℝ) := by
  cases a <;> rfl

theorem circuit_axis_extrema {ω : Config} {tag : Dart} (h : Periodic ω tag) (a : Axis) :
    ∃ near far : Vertex,
      near ∈ walkVertices tag.tail (circuitTrace ω tag) ∧
      far ∈ walkVertices tag.tail (circuitTrace ω tag) ∧
      (∀ x ∈ walkVertices tag.tail (circuitTrace ω tag),
        latticeCoordinate a near ≤ latticeCoordinate a x ∧ latticeCoordinate a x ≤ latticeCoordinate a far) ∧
      ∀ p ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1,
        a.coord near.toPoint ≤ a.coord p ∧ a.coord p ≤ a.coord far.toPoint := by
  let V := (walkVertices tag.tail (circuitTrace ω tag)).toFinset
  have hV : V.Nonempty := ⟨tag.tail, List.mem_toFinset.mpr (by simp [walkVertices])⟩
  obtain ⟨near,hn,hmin⟩ := V.exists_min_image (latticeCoordinate a) hV
  obtain ⟨far,hf,hmax⟩ := V.exists_max_image (latticeCoordinate a) hV
  refine ⟨near,far,List.mem_toFinset.mp hn,List.mem_toFinset.mp hf,
    fun x hx ↦ ⟨hmin _ (List.mem_toFinset.mpr hx),hmax _ (List.mem_toFinset.mpr hx)⟩,?_⟩
  rintro p ⟨i,t,ht,rfl⟩
  let d := (circuitTrace ω tag).get i
  obtain ⟨htail,hhead⟩ := (circuitTrace_walk h).dart_endpoints_mem_walkVertices
    (show d ∈ circuitTrace ω tag from List.get_mem _ _)
  have bounds (x : Vertex) (hx : x ∈ walkVertices tag.tail (circuitTrace ω tag)) :
      a.coord near.toPoint ≤ a.coord x.toPoint ∧ a.coord x.toPoint ≤ a.coord far.toPoint := by
    simp only [coord_at_vertex]
    exact ⟨by exact_mod_cast hmin x (List.mem_toFinset.mpr hx),
      by exact_mod_cast hmax x (List.mem_toFinset.mpr hx)⟩
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [TraceSegment.lower, TraceSegment.upper] using ht
  change _ ≤ a.coord (d.point t) ∧ a.coord (d.point t) ≤ _
  rw [Axis.coord_dart_point]
  obtain ⟨hl,hL⟩ := bounds d.tail htail
  obtain ⟨hr,hR⟩ := bounds d.head hhead
  have hz := ht'.1
  have hu := sub_nonneg.mpr ht'.2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hl hu, mul_le_mul_of_nonneg_left hr hz]
  · nlinarith only [mul_le_mul_of_nonneg_left hL hu, mul_le_mul_of_nonneg_left hR hz]

private theorem euclideanDistance_le_sum_abs (p q : Point) :
    euclideanDistance p q ≤ |p.1-q.1| + |p.2-q.2| := by
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  simp only [← pow_two]
  rw [euclideanDistance_sq]
  rw [← sq_abs (p.1-q.1), ← sq_abs (p.2-q.2)]
  nlinarith only [mul_nonneg (abs_nonneg (p.1-q.1)) (abs_nonneg (p.2-q.2))]

/-- Every actual dyadic circuit has a supporting coordinate and an old
followed extremal walk with span at least half the bin's diameter.
Both extrema are actual endpoint vertices, including when the diameter
test is applied to points in the interiors of physical bonds. -/
theorem transportCircuit_supporting_walk {ω : Config} {tag : Dart} (h : Periodic ω tag)
    {v : ℕ} (hb : circuitInBin (circuitTrace ω tag) v) :
    ∃ (a : Axis) (near far : Vertex) (walk : List Dart),
      EdgeWalk near walk far ∧ (∀ d ∈ walk, d ∈ circuitTrace ω tag) ∧
      a.coord near.toPoint + (2 : ℝ)^v/2 ≤ a.coord far.toPoint ∧
      (∀ p ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1,
        a.coord near.toPoint ≤ a.coord p ∧ a.coord p ≤ a.coord far.toPoint) ∧
      ∀ d ∈ walk, a.coord near.toPoint ≤ a.coord d.tail.toPoint ∧
        a.coord near.toPoint ≤ a.coord d.head.toPoint := by
  obtain ⟨p,hp,q,hq,hdiam⟩ := hb.1
  have hspan : ∃ a : Axis, (2 : ℝ)^v/2 ≤ |a.coord p-a.coord q| := by
    by_contra! hn
    have hH : |p.1-q.1| < (2 : ℝ)^v/2 := hn .horizontal
    have hV : |p.2-q.2| < (2 : ℝ)^v/2 := hn .vertical
    exact (not_lt_of_ge (hdiam.trans (euclideanDistance_le_sum_abs p q)))
      (by linarith only [hH,hV])
  obtain ⟨a,hA⟩ := hspan
  obtain ⟨near,far,hn,hf,hExt,hPoints⟩ := circuit_axis_extrema h a
  have hdist : |a.coord p-a.coord q| ≤ a.coord far.toPoint-a.coord near.toPoint :=
    abs_le.mpr ⟨by linarith only [(hPoints p hp).1,(hPoints q hq).2],
      by linarith only [(hPoints p hp).2,(hPoints q hq).1]⟩
  obtain ⟨walk,hw,hsub,hinside⟩ := (circuitTrace_walk h).closed_supporting_arc
    (latticeCoordinate a) near far hn hf (fun x hx ↦ (hExt x hx).1)
  refine ⟨a,near,far,walk,hw,hsub,by linarith only [hA.trans hdist],hPoints,?_⟩
  intro d hd
  obtain ⟨hTail,hHead⟩ := hinside d hd
  simp only [coord_at_vertex]
  exact ⟨by exact_mod_cast hTail,by exact_mod_cast hHead⟩

theorem transportCircuit_unit_le_span (v : ℕ) (hv : 530 ≤ v) (j : Fin 256) :
    16 * (transportRouteUnit v j : ℝ) ≤ (2 : ℝ)^v/2 := by
  have hpow : (2 : ℝ) ^ (v - 14) * 32 ≤ (2 : ℝ)^v := by
    rw [show (32 : ℝ) = (2 : ℝ)^5 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : (transportRouteUnit v j : ℝ) ≤ (2 : ℝ)^(v-14) := by
    rw [transportRouteUnit_eq v j hv]
    push_cast
    have hj := j.isLt
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [hpow,hsmall]

/-- A circuit confined to the energy window remains wholly above each
rounded supporting row. Its two endpoints on every bond lie in the
actual finite template cut used by the inverse. -/
theorem transportCircuit_confined_support_cut {ω : Config} {tag : Dart}
    {r s : ℕ} (hs : 0 < s) (near : Vertex)
    (hR : ∀ d ∈ circuitTrace ω tag, d.head ∈ square 0 r ∧ d.tail ∈ square 0 r)
    (hmin : ∀ d ∈ circuitTrace ω tag, near.2 ≤ d.head.2 ∧ near.2 ≤ d.tail.2) :
    ∀ d ∈ circuitTrace ω tag,
      d.head ∈ transportSupportCut r near s ∧ d.tail ∈ transportSupportCut r near s := by
  intro d hd
  have hm := (lowerSupportRow_margin near.2 s hs).1
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have hsub := square_mono (0 : Vertex) (Nat.le_add_right r (7*s))
  exact ⟨Finset.mem_filter.mpr ⟨hsub (hR d hd).1,by linarith only [hm,hs',(hmin d hd).1]⟩,
    Finset.mem_filter.mpr ⟨hsub (hR d hd).2,by linarith only [hm,hs',(hmin d hd).2]⟩⟩

end Lorentz.Transport
