module

public import Lorentz.RectangleElongation.Clipping
public import Lorentz.SeedLattice
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.Surgery unitInterval

/-- A rectangle in the unscaled orthonormal coordinates of a seed.
The lattice step still has length one in the physical plane. -/
structure ProjectedBox where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ

noncomputable def boxCut (W : Finset Vertex) (axis : SeedData) (R : ProjectedBox) :
    Finset Vertex :=
  W.filter fun v ↦
    R.left < seedLong axis v.toPoint ∧ seedLong axis v.toPoint < R.right ∧
    R.bottom < seedShort axis v.toPoint ∧ seedShort axis v.toPoint < R.top

def boxTemplate (axis : SeedData) (R : ProjectedBox) : SeedData :=
  (axis.1,(R.left,R.right),(R.bottom,R.top))

theorem boxCut_eq_seedCut (W : Finset Vertex) (axis : SeedData) (R : ProjectedBox) :
    boxCut W axis R = seedCut W (0,0) 1 0 (boxTemplate axis R) := by
  ext v
  simp [boxCut,seedCut,boxTemplate,seedLong,seedShort,seedLatticePoint,Vertex.toPoint]

theorem mem_boxCut {W : Finset Vertex} {axis : SeedData} {R : ProjectedBox} {v : Vertex} :
    v ∈ boxCut W axis R ↔ v ∈ W ∧
      (R.left < seedLong axis v.toPoint ∧ seedLong axis v.toPoint < R.right ∧
      R.bottom < seedShort axis v.toPoint ∧ seedShort axis v.toPoint < R.top) :=
  Finset.mem_filter

theorem boxCut_mono (W : Finset Vertex) (axis : SeedData) {A B : ProjectedBox}
    (hL : B.left ≤ A.left) (hR : A.right ≤ B.right)
    (hB : B.bottom ≤ A.bottom) (hT : A.top ≤ B.top) :
    boxCut W axis A ⊆ boxCut W axis B := by
  intro v hv
  obtain ⟨hW,hl,hr,hb,ht⟩ := mem_boxCut.mp hv
  exact mem_boxCut.mpr ⟨hW,hL.trans_lt hl,hr.trans_le hR,hB.trans_lt hb,ht.trans_le hT⟩

def LeftGate (axis : SeedData) (R : ProjectedBox) : Set Vertex :=
  {v | seedLong axis v.toPoint ≤ R.left}

def RightGate (axis : SeedData) (R : ProjectedBox) : Set Vertex :=
  {v | R.right ≤ seedLong axis v.toPoint}

def BottomGate (axis : SeedData) (R : ProjectedBox) : Set Vertex :=
  {v | seedShort axis v.toPoint ≤ R.bottom}

def TopGate (axis : SeedData) (R : ProjectedBox) : Set Vertex :=
  {v | R.top ≤ seedShort axis v.toPoint}

/-- Gate testing agrees with the actual seed template. -/
theorem leftRight_iff_seed {inside : Finset Vertex} (axis : SeedData)
    (R : ProjectedBox) (a : CutStub inside) (ω : Config) :
    FullCrossing (LeftGate axis R) (RightGate axis R) a ω ↔
      SeedGateCrossing (0,0) 1 0 (boxTemplate axis R) (a.trace ω) := by
  rw [FullCrossing,SeedGateCrossing,terminal_head?_eq,AxialSeed.terminal_last]
  simp [LeftGate,RightGate,boxTemplate,seedLatticePoint,seedLong,AxialSeed.terminalExit,Vertex.toPoint]

private theorem long_step (axis : SeedData) (hunit : axis.1.1^2 + axis.1.2^2 = 1) (d : Dart) :
    seedLong axis d.head.toPoint ≤ seedLong axis d.tail.toPoint + 1 := by
  simpa [seedLatticePoint,Vertex.toPoint] using
    seedLong_step axis hunit (0,0) 1 (by norm_num) d

private theorem short_step (axis : SeedData) (hunit : axis.1.1^2 + axis.1.2^2 = 1) (d : Dart) :
    seedShort axis d.head.toPoint ≤ seedShort axis d.tail.toPoint + 1 := by
  let a : SeedData := ((-axis.1.2,axis.1.1),axis.2)
  have hu : a.1.1^2 + a.1.2^2 = 1 := by dsimp [a]; linarith [hunit]
  exact long_step a hu d

private theorem point_between (g : Point → ℝ) (d : Dart) (t : I)
    (hline : g (d.point t) = (1-(t:ℝ))*g d.tail.toPoint + (t:ℝ)*g d.head.toPoint)
    {lo hi : ℝ} (hl₀ : lo ≤ g d.tail.toPoint) (hl₁ : lo ≤ g d.head.toPoint)
    (hh₀ : g d.tail.toPoint ≤ hi) (hh₁ : g d.head.toPoint ≤ hi) :
    lo ≤ g (d.point t) ∧ g (d.point t) ≤ hi := by
  have ht := t.property
  have ht' : 0 ≤ 1-(t:ℝ) := by linarith [ht.2]
  rw [hline]
  exact ⟨by nlinarith only [mul_nonneg ht' (sub_nonneg.mpr hl₀),
    mul_nonneg ht.1 (sub_nonneg.mpr hl₁)],
    by nlinarith only [mul_nonneg ht' (sub_nonneg.mpr hh₀),mul_nonneg ht.1 (sub_nonneg.mpr hh₁)]⟩

/-- Any point of a terminal trace stays within one physical mesh unit of
the four nominal lines. The excess is only needed on the two end bonds. -/
theorem boxTrace_halo {W : Finset Vertex} {axis : SeedData} {R : ProjectedBox}
    (hunit : axis.1.1^2 + axis.1.2^2 = 1)
    (a : CutStub (boxCut W axis R)) (ω : Config) (e : Dart) (he : e ∈ a.trace ω) (t : I) :
    R.left-1 ≤ seedLong axis (e.point t) ∧ seedLong axis (e.point t) ≤ R.right+1 ∧
    R.bottom-1 ≤ seedShort axis (e.point t) ∧ seedShort axis (e.point t) ≤ R.top+1 := by
  have hI (v : Vertex) (h : v ∈ boxCut W axis R) :
      R.left < seedLong axis v.toPoint ∧ seedLong axis v.toPoint < R.right ∧
        R.bottom < seedShort axis v.toPoint ∧ seedShort axis v.toPoint < R.top :=
    (mem_boxCut.mp h).2
  have hlrev (d : Dart) : seedLong axis d.tail.toPoint ≤ seedLong axis d.head.toPoint + 1 := by
    simpa only [Dart.head_reverse,show d.reverse.tail = d.head from rfl] using long_step axis hunit d.reverse
  have hsrev (d : Dart) : seedShort axis d.tail.toPoint ≤ seedShort axis d.head.toPoint + 1 := by
    simpa only [Dart.head_reverse,show d.reverse.tail = d.head from rfl] using short_step axis hunit d.reverse
  have hTail : R.left-1 ≤ seedLong axis e.tail.toPoint ∧
      seedLong axis e.tail.toPoint ≤ R.right+1 ∧ R.bottom-1 ≤ seedShort axis e.tail.toPoint ∧
      seedShort axis e.tail.toPoint ≤ R.top+1 := by
    rcases AxialSeed.terminal_tail_mem_or_first a ω he with rfl | h
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hI _ a.head_inside
      exact ⟨by linarith [long_step axis hunit a.dart],by linarith [hlrev a.dart],
        by linarith [short_step axis hunit a.dart], by linarith [hsrev a.dart]⟩
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hI _ h
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hHead : R.left-1 ≤ seedLong axis e.head.toPoint ∧
      seedLong axis e.head.toPoint ≤ R.right+1 ∧ R.bottom-1 ≤ seedShort axis e.head.toPoint ∧
      seedShort axis e.head.toPoint ≤ R.top+1 := by
    let d := (successor ω)^[a.exitIndex ω] a.dart
    have hd := AxialSeed.terminal_last a ω
    rw [← List.dropLast_append_getLast? d (show d ∈ (a.trace ω).getLast? from hd),
      List.mem_append] at he
    rcases he with he | he
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hI _ (terminal_dropLast_head_inside a ω he)
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · have he' : e = d := List.mem_singleton.mp he
      subst e
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hI _ (CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl)
      exact ⟨by linarith [hlrev d],by linarith [long_step axis hunit d],
        by linarith [hsrev d],by linarith [short_step axis hunit d]⟩
  have hLong := point_between (seedLong axis) e t
    (by simp [seedLong,Dart.point,Vertex.toPoint]; ring)
    hTail.1 hHead.1 hTail.2.1 hHead.2.1
  have hShort := point_between (seedShort axis) e t
    (by simp [seedShort,Dart.point,Vertex.toPoint]; ring)
    hTail.2.2.1 hHead.2.2.1 hTail.2.2.2 hHead.2.2.2
  exact ⟨hLong.1,hLong.2,hShort.1,hShort.2⟩

end Lorentz.RectangleElongation
