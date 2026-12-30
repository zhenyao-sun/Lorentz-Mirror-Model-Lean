module

public import Lorentz.CollisionSupport

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.BackwardMoments Lorentz.Surgery

/-- Every rotated extremal rank-collision arc has the exact certified
return supply of its chosen line. If the marked segment belongs to a circuit
in the supporting cut, the same returns are counted by the circuit inverse. -/
theorem LowerCollisionSupport.returnSupplies {u v cap : ℕ} {ω : Config} {i j : Fin cap}
    (A : LowerCollisionSupport u v cap ω i j) (hu : 15 ≤ u) (huv : u ≤ v) :
    let s := backwardSupportMesh u
    let Ω := (rotateConfig^[A.turn.val]) ω
    let first := (Dart.rotate^[A.turn.val]) A.arc.first
    let last := (Dart.rotate^[A.turn.val]) A.arc.last
    let cut := rankSupportCut v (lowerSupportRow A.near.2 s)
    let count := (lowerReturnStarts cut A.near s Ω).card
    (∃ S : TaggedArcLineSupply cut (smallCut u) Ω first last, S.returns.card = count) ∨
    (∃ S : SupportingCircuitSupply cut (smallCut u) Ω first, S.returns.card = count) := by
  let s := backwardSupportMesh u
  let n := A.turn.val
  let Ω := (rotateConfig^[n]) ω
  let E := Dart.rotate^[n]
  let first := E A.arc.first
  let last := E A.arc.last
  let middle := A.arc.middle.map E
  let l := first :: middle ++ [last]
  let cut := rankSupportCut v (lowerSupportRow A.near.2 s)
  let R := lowerReturnSupply cut A.near s Ω
  have hcL : l = (A.arc.first :: A.arc.middle ++ [A.arc.last]).map E := by simp [l,middle,first,last]
  have hs : 0 < s := by dsimp [s,backwardSupportMesh]; positivity
  have hpow : (2 : ℕ)^u ≤ 2^v := Nat.pow_le_pow_right (by norm_num) huv
  have hscale : (2 : ℕ)^u = 2048 * s := backwardScale_eq_mesh_mul u (by omega)
  have hscaleZ : ((2^u : ℕ) : ℤ) = 2048*(s : ℤ) := by exact_mod_cast hscale
  have hrad : 2^u/8 = 256*s := by omega
  have hradR : ((2^u/8 : ℕ) : ℝ) = 256*(s : ℝ) := by exact_mod_cast hrad
  have hmesh : 12*(s:ℝ)+1/2 < (2^u/8 : ℕ) := by
    rw [hradR]
    linarith [show (1 : ℝ) ≤ s by exact_mod_cast hs]
  have hSpan : A.near.2 + 8*(s : ℤ) ≤ last.tail.2 := by
    have hfar := (mem_square 0 last.tail (2^u/8)).mp A.farSmall
    have hn := A.nearLow
    simp only [Prod.snd_zero, zero_sub] at hfar
    omega
  have hnR : (A.near.2 : ℝ) ≤ -((2^u : ℕ) : ℝ) := by exact_mod_cast A.nearLow.le
  have hsize : 2*((2^u/8 : ℕ) : ℝ) ≤ pointRadius 0 A.near.toPoint := by
    change _ ≤ max |(A.near.1 : ℝ) - 0| |(A.near.2 : ℝ) - 0|
    have hsc : ((2^u : ℕ) : ℝ) = 2048*(s : ℝ) := by exact_mod_cast hscale
    have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    exact (show 2*((2^u/8 : ℕ) : ℝ) ≤ |(A.near.2 : ℝ) - 0| by
      rw [hradR]; linarith [neg_le_abs ((A.near.2 : ℝ) - 0)]).trans (le_max_right _ _)
  have hFollow : TraceSegment.follows Ω l := hcL ▸ iterated_rotate_follows ω _ A.arc.follows n
  have hcut (d : Dart) (hd : d ∈ l) : d.tail ∈ cut ∧ d.head ∈ cut := by
    rw [hcL] at hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    obtain ⟨ht,hh⟩ := A.arc.confined e he
    obtain ⟨ht',hh'⟩ := A.arcInner _ hd
    have hrow := (lowerSupportRow_margin A.near.2 s hs).1
    have hW : outerCut v ⊆ square 0 (4*2^v) := square_mono _ (Nat.mul_le_mul_right (2^v) (by decide))
    simp only [cut, mem_rankSupportCut, E, iterated_rotatedDart_head, iterated_rotatedDart_tail,
      iterated_rotateVertex_mem_centered_square]
    simp only [E, iterated_rotatedDart_head, iterated_rotatedDart_tail] at ht' hh'
    exact ⟨⟨hW ht, by omega⟩,hW hh,by omega⟩
  have hFst : first.tail ∈ smallCut u ∧ first.head ∈ smallCut u := by
    simp only [first,E,iterated_rotatedDart_head,iterated_rotatedDart_tail,smallCut,iterated_rotateVertex_mem_centered_square]
    exact A.arc.firstSmall
  have hEnd : last.tail ∈ smallCut u := A.farSmall
  have hWalk (d : Dart) (hd : d ∈ A.walk) : d ∈ first :: middle := by
    simpa [first,middle,E] using A.walkOnArc d hd
  have hDepth (d : Dart) (hd : d ∈ A.walk) : A.near.2 ≤ d.tail.2 ∧ A.near.2 ≤ d.head.2 := by
    apply A.arcInner
    rw [← hcL]
    exact List.mem_append_left _ (hWalk d hd)
  rcases confined_interval_terminal_or_circuit Ω l first rfl hFollow hcut with
    ⟨b,lead,tail,hb⟩ | ⟨hp,hconf,hcirc⟩
  · have hSplit : b.trace Ω = lead ++ (first :: middle) ++ last :: tail := by
      rw [← hb]
      simp [l,List.append_assoc]
    let S := R.arcSupply hs hSpan hsize hmesh b lead middle tail hSplit hFst hEnd
      A.walk A.walkFollows hWalk hDepth
    exact Or.inl ⟨S,rfl⟩
  · have hWalkCirc (d : Dart) (hd : d ∈ A.walk) : d ∈ circuitTrace Ω first :=
      hcirc d (List.mem_append_left _ (hWalk d hd))
    let S := R.circuitSupply hs hSpan hsize hmesh hp hconf hFst.2
      A.walk A.walkFollows hWalkCirc hDepth
    exact Or.inr ⟨S,rfl⟩

end Lorentz.Geometry
