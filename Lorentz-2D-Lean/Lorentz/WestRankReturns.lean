module

public import Lorentz.CanonicalRankSupport
public import Lorentz.LowerUTemplate
public import Lorentz.SeedRotation

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.BackwardMoments MeasureTheory

@[simp] theorem rotated_dart_head (d : Dart) : d.rotate.head = rotateVertex d.head := by
  rcases d with ⟨⟨x,y⟩, k⟩
  cases k <;> simp [Dart.rotate, Dart.head, rotateVertex, Direction.quarterTurn, Direction.step, add_comm]

theorem rotateDart_injective : Function.Injective Dart.rotate := by
  intro ⟨v,k⟩ ⟨w,l⟩ he
  have hv : v = w := rotateVertex.injective (congrArg Dart.tail he)
  subst w
  have hk : k.quarterTurn = l.quarterTurn := congrArg Dart.direction he
  cases k <;> cases l <;> simp_all [Direction.quarterTurn]

theorem EdgeWalk.rotate {a b : Vertex} {l : List Dart} (h : EdgeWalk a l b) :
    EdgeWalk (rotateVertex a) (l.map Dart.rotate) (rotateVertex b) := by
  induction h with
  | nil _ => exact .nil _
  | @cons d l _ _ ih =>
    exact EdgeWalk.cons (d := d.rotate) ((rotated_dart_head d).symm ▸ ih)

theorem periodic_rotateDart {ω : Config} {tag : Dart} (hp : Periodic ω tag) :
    Periodic (rotateConfig ω) tag.rotate := by
  obtain ⟨n,hn,he⟩ := hp
  exact ⟨n,hn,((rotate_successor ω).iterate_right n tag).symm.trans (congrArg Dart.rotate he)⟩

theorem mem_rotated_circuit {ω : Config} {tag : Dart} (hp : Periodic ω tag) (d : Dart) :
    d ∈ circuitTrace (rotateConfig ω) tag.rotate ↔ ∃ e ∈ circuitTrace ω tag, d = e.rotate := by
  rw [mem_circuitTrace_iff (periodic_rotateDart hp)]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨(successor ω)^[n] tag,(mem_circuitTrace_iff hp).mpr ⟨n,rfl⟩,
      hn.symm.trans ((rotate_successor ω).iterate_right n tag).symm⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨n,rfl⟩ := (mem_circuitTrace_iff hp).mp he
    exact ⟨n,((rotate_successor ω).iterate_right n tag).symm⟩

theorem rotateVertex_mem_centered_square (v : Vertex) (r : ℕ) :
    rotateVertex v ∈ square 0 r ↔ v ∈ square 0 r := by
  simp only [mem_square, rotateVertex, Equiv.coe_fn_mk, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
  omega

/-- The finite cut on the inner side of a horizontal supporting line. -/
def rankSupportCut (v : ℕ) (row : ℤ) : Finset Vertex :=
  (square 0 (4 * 2 ^ v)).filter fun z ↦ row < z.2

theorem mem_rankSupportCut (v : ℕ) (row : ℤ) (z : Vertex) :
    z ∈ rankSupportCut v row ↔ z ∈ square 0 (4 * 2 ^ v) ∧ row < z.2 := by
  simp [rankSupportCut]

private theorem outerCut_subset_rank_support_square (v : ℕ) : outerCut v ⊆ square 0 (4 * 2 ^ v) := by
  intro z hz
  have h : ((2 * 2 ^ v : ℕ) : ℤ) ≤ ((4 * 2 ^ v : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right (2^v) (by norm_num : 2 ≤ 4))
  simp only [outerCut, mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hz ⊢
  omega

theorem backwardScale_eq_mesh_mul (u : ℕ) (hu : 11 ≤ u) : (2 : ℕ)^u = 2048 * backwardSupportMesh u := by
  unfold backwardSupportMesh
  rw [show u = 11+(u-11) by omega, pow_add]
  rw [Nat.add_sub_cancel_left]
  rfl

/-- Every lost rank supplies the west supporting switch family in the
quarter-turned field. The number of eligible switches is exactly the count
of the fixed rounded U-return template on the selected line. -/
theorem rankLoss_west_returns_supply {u v cap : ℕ} {ω : Config} {i : Fin cap}
    (hu : 15 ≤ u) (huv : u ≤ v) (hloss : ω ∈ rankLoss u v cap i) :
    ∃ (mark : Dart) (near : Vertex), rankTag u cap ω i = some mark ∧ near ∈ outerCut v ∧
      let s := backwardSupportMesh u
      let cut := rankSupportCut v (lowerSupportRow near.2 s)
      ∃ supply : SupportingCircuitSupply cut (smallCut u) (rotateConfig ω) mark.rotate,
        supply.returns.card = (lowerReturnStarts cut near s (rotateConfig ω)).card := by
  let s := backwardSupportMesh u
  have hs : 0 < s := by dsimp [s,backwardSupportMesh]; positivity
  have hscale : (2 : ℕ)^u = 2048 * s := backwardScale_eq_mesh_mul u (by omega)
  have hrad : 2^u/8 = 256*s := by omega
  have hradPos : 1 ≤ (2^u/8 : ℕ) := by omega
  obtain ⟨tag,htag,hsmall,hp,hconf,near,far,hNear,_,hn,hf,hMin,walk,hwalk,hsub,hinner⟩ :=
    rankLoss_west_support hradPos huv hloss
  let near' := rotateVertex near
  let far' := rotateVertex far
  let cut := rankSupportCut v (lowerSupportRow near'.2 s)
  let R := lowerReturnSupply cut near' s (rotateConfig ω)
  have hnear : near'.2 = near.1 := rfl
  have hfar : far'.2 = far.1 := rfl
  have hscaleZ : ((2^u : ℕ) : ℤ) = 2048*(s : ℤ) := by exact_mod_cast hscale
  have hspan : near'.2 + 8*(s : ℤ) ≤ far'.2 := by rw [hnear,hfar]; omega
  have hradR : ((2^u/8 : ℕ) : ℝ) = 256*(s : ℝ) := by exact_mod_cast hrad
  have hmesh : 12*(s:ℝ)+1/2 < (2^u/8 : ℕ) := by
    rw [hradR]
    linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs]
  have hx : ((near'.2 : ℤ) : ℝ) ≤ -((2^u : ℕ) : ℝ)-1 := by exact_mod_cast (hnear ▸ hn)
  have hsize : 2*((2^u/8 : ℕ) : ℝ) ≤ pointRadius 0 near'.toPoint := by
    change _ ≤ max |(near'.1 : ℝ) - 0| |(near'.2 : ℝ) - 0|
    have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hsc : ((2^u : ℕ) : ℝ) = 2048*(s : ℝ) := by exact_mod_cast hscale
    exact (show 2*((2^u/8 : ℕ) : ℝ) ≤ |(near'.2 : ℝ) - 0| by
      rw [hradR]; linarith [neg_le_abs ((near'.2 : ℝ) - 0)]).trans (le_max_right _ _)
  have hConf : ∀ d ∈ circuitTrace (rotateConfig ω) tag.rotate, d.head ∈ cut ∧ d.tail ∈ cut := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := (mem_rotated_circuit hp d).mp hd
    obtain ⟨hh,ht⟩ := hconf e he
    obtain ⟨hminT,hminH⟩ := hMin e he
    have hrow := (lowerSupportRow_margin near'.2 s hs).1
    rw [rotated_dart_head]
    change rotateVertex e.head ∈ cut ∧ rotateVertex e.tail ∈ cut
    simp only [cut, mem_rankSupportCut, rotateVertex_mem_centered_square]
    exact ⟨⟨outerCut_subset_rank_support_square v hh,by change _ < e.head.1; omega⟩,
      outerCut_subset_rank_support_square v ht, by change _ < e.tail.1; omega⟩
  have hTag : tag.rotate.head ∈ square 0 (2^u/8) := by
    rw [rotated_dart_head, rotateVertex_mem_centered_square]
    exact hsmall
  have hwalkInside (d : Dart) (hd : d ∈ walk.map Dart.rotate) :
      d ∈ circuitTrace (rotateConfig ω) tag.rotate := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    exact (mem_rotated_circuit hp _).mpr ⟨e,hsub e he,rfl⟩
  have hwalkMin (d : Dart) (hd : d ∈ walk.map Dart.rotate) : near'.2 ≤ d.tail.2 ∧ near'.2 ≤ d.head.2 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rw [rotated_dart_head]
    exact hinner e he
  let supply := R.circuitSupply hs hspan hsize hmesh (periodic_rotateDart hp) hConf hTag
    (walk.map Dart.rotate) hwalk.rotate hwalkInside hwalkMin
  exact ⟨tag,near',htag,(rotateVertex_mem_centered_square _ _).mpr hNear,supply,rfl⟩

/-- The fixed lower U-template at the backward grid mesh lies entirely
inside the enlarged supporting-line cut for any rounded outer vertex. -/
theorem lowerUCut_subset_rankSupportCut (u v : ℕ) (hu : 15 ≤ u) (huv : u ≤ v)
    (near : Vertex) (hNear : near ∈ outerCut v) :
    let m : ℕ := 2^(u-15)
    let s := 16*m
    let x : ℤ := supportingTangentIndex near.1 s * (s : ℤ)
    let y := lowerSupportRow near.2 s
    lowerUCut x y m ⊆ rankSupportCut v y := by
  let m : ℕ := 2^(u-15)
  let s := 16*m
  let x : ℤ := supportingTangentIndex near.1 s * (s : ℤ)
  let y := lowerSupportRow near.2 s
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hmul : (2 : ℕ)^u = 32768*m := by
    unfold m
    conv_lhs => rw [show u = 15+(u-15) by omega, pow_add]
    rfl
  have hM : 32768*(m : ℤ) ≤ (2 ^ v : ℕ) := by
    exact_mod_cast (show 32768*m ≤ (2 : ℕ)^v by rw [← hmul]; exact Nat.pow_le_pow_right (by norm_num) huv)
  have hS : (s : ℤ) = 16*(m : ℤ) := by simp [s]
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hx := supportingTangentIndex_margin near.1 s hs
  have hy := lowerSupportRow_margin near.2 s hs
  change 0 ≤ near.1 - x ∧ near.1 - x < (s : ℤ) at hx
  change (s : ℤ) < near.2-y ∧ near.2-y ≤ 2*(s : ℤ) at hy
  have hNear' := (mem_square 0 near (2*2^v)).mp hNear
  change lowerUCut x y m ⊆ rankSupportCut v y
  intro z hz
  have hz' := lowerUCut_subset_lowerUWindow hmZ hz
  have hzBox := (mem_latticeBox z _ _ _ _).mp hz'
  apply (mem_rankSupportCut v y z).mpr
  simp only [mem_square, Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, Nat.cast_mul, Nat.cast_ofNat] at hNear' ⊢
  omega

end Lorentz.Geometry
