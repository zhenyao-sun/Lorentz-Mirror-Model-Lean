module

public import Lorentz.BackwardUReturnLaw
public import Lorentz.SeedTranslation

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.Surgery Lorentz.LocalCounts Lorentz.Adaptive

/-- Integer coordinates in an axial crossing frame. -/
def axialCoordinates (d : Direction) (p : Vertex) : Vertex :=
  match d with
  | .east => (p.1,p.2)
  | .north => (p.2,-p.1)
  | .west => (-p.1,-p.2)
  | .south => (-p.2,p.1)

/-- The closed integer gate bounds in the oriented coordinate frame. -/
def axialBoxLimits (d : Direction) (xmin xmax ymin ymax : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match d with
  | .east => ((xmin,xmax),(ymin,ymax))
  | .north => ((ymin,ymax),(-xmax,-xmin))
  | .west => ((-xmax,-xmin),(-ymax,-ymin))
  | .south => ((-ymax,-ymin),(xmin,xmax))

/-- A seed template whose effective lines lie exactly halfway between the
boundary lattice rows or columns. -/
noncomputable def axialBoxTemplate (d : Direction) (xmin xmax ymin ymax : ℤ) (mesh ε : ℝ) : SeedData :=
  let B := axialBoxLimits d xmin xmax ymin ymax
  (((d.step.1 : ℝ), (d.step.2 : ℝ)),
    (mesh*((B.1.1:ℝ)-1/2)-2*ε,mesh*((B.1.2:ℝ)+1/2)+2*ε),
    (mesh*((B.2.1:ℝ)-1/2)+2*ε,mesh*((B.2.2:ℝ)+1/2)-2*ε))

private theorem axialBoxTemplate_long (d : Direction) (a b c e : ℤ) (mesh ε : ℝ) (v : Vertex) :
    seedLong (axialBoxTemplate d a b c e mesh ε) (seedLatticePoint 0 mesh v) =
      mesh * ((axialCoordinates d v).1 : ℝ) := by
  cases d <;> simp [axialBoxTemplate,Direction.step,seedLong,seedLatticePoint,axialCoordinates]

private theorem axialBoxTemplate_short (d : Direction) (a b c e : ℤ) (mesh ε : ℝ) (v : Vertex) :
    seedShort (axialBoxTemplate d a b c e mesh ε) (seedLatticePoint 0 mesh v) =
      mesh * ((axialCoordinates d v).2 : ℝ) := by
  cases d <;> simp [axialBoxTemplate,Direction.step,seedShort,seedLatticePoint,axialCoordinates]

theorem axialBoxTemplate_cut (d : Direction) (a b c e : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) :
    seedCut (latticeBox a b c e) 0 mesh ε (axialBoxTemplate d a b c e mesh ε) = latticeBox a b c e := by
  apply Finset.filter_eq_self.mpr
  intro v hv
  have hv' := (mem_latticeBox v a b c e).mp hv
  let B := axialBoxLimits d a b c e
  have hBounds : B.1.1 ≤ (axialCoordinates d v).1 ∧ (axialCoordinates d v).1 ≤ B.1.2 ∧
      B.2.1 ≤ (axialCoordinates d v).2 ∧ (axialCoordinates d v).2 ≤ B.2.2 := by
    cases d <;> simp [B,axialBoxLimits,axialCoordinates] <;> omega
  have hLong := axialBoxTemplate_long d a b c e mesh ε v
  have hShort := axialBoxTemplate_short d a b c e mesh ε v
  dsimp only
  rw [hLong,hShort]
  change mesh*((B.1.1:ℝ)-1/2)-2*ε+2*ε < _ ∧
      _ < mesh*((B.1.2:ℝ)+1/2)+2*ε-2*ε ∧
      mesh*((B.2.1:ℝ)-1/2)+2*ε-2*ε < _ ∧
      _ < mesh*((B.2.2:ℝ)+1/2)-2*ε+2*ε
  simp only [sub_add_cancel,add_sub_cancel_right,mul_lt_mul_iff_right₀ hm]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hBounds
  have h₁R : (B.1.1 : ℝ) ≤ (axialCoordinates d v).1 := by exact_mod_cast h₁
  have h₂R : ((axialCoordinates d v).1 : ℝ) ≤ B.1.2 := by exact_mod_cast h₂
  have h₃R : (B.2.1 : ℝ) ≤ (axialCoordinates d v).2 := by exact_mod_cast h₃
  have h₄R : ((axialCoordinates d v).2 : ℝ) ≤ B.2.2 := by exact_mod_cast h₄
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The ambient set may be enlarged without altering a physical axial
cut, as long as it contains the whole lattice box. -/
theorem axialBoxTemplate_cut_of_contains (W : Finset Vertex)
    (d : Direction) (a b c e : ℤ) {mesh ε : ℝ} (hm : 0 < mesh)
    (hW : latticeBox a b c e ⊆ W) :
    seedCut W 0 mesh ε (axialBoxTemplate d a b c e mesh ε) = latticeBox a b c e := by
  have hLow (a b : ℤ) : (a : ℝ)-1/2 < (b : ℝ) ↔ a ≤ b := by
    constructor
    · intro h
      by_contra! hn
      have hh : (b : ℝ) ≤ (a : ℝ)-1 := by exact_mod_cast (show b ≤ a-1 by omega)
      linarith
    · intro h
      have hh : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      linarith
  have hHi (a b : ℤ) : (a : ℝ) < (b : ℝ)+1/2 ↔ a ≤ b := by
    constructor
    · intro h
      by_contra! hn
      have hh : (b : ℝ)+1 ≤ (a : ℝ) := by exact_mod_cast (show b+1 ≤ a by omega)
      linarith
    · intro h
      have hh : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      linarith
  ext v
  constructor
  · intro h
    have hh := (Finset.mem_filter.mp h).2
    dsimp only at hh
    rw [axialBoxTemplate_long,axialBoxTemplate_short] at hh
    let B := axialBoxLimits d a b c e
    change mesh*((B.1.1:ℝ)-1/2)-2*ε+2*ε < _ ∧
      _ < mesh*((B.1.2:ℝ)+1/2)+2*ε-2*ε ∧
      mesh*((B.2.1:ℝ)-1/2)+2*ε-2*ε < _ ∧
      _ < mesh*((B.2.2:ℝ)+1/2)-2*ε+2*ε at hh
    simp only [sub_add_cancel,add_sub_cancel_right,mul_lt_mul_iff_right₀ hm,hLow,hHi] at hh
    rw [mem_latticeBox]
    cases d <;> simp [B,axialCoordinates,axialBoxLimits] at hh <;> omega
  · intro h
    have hf := (Finset.mem_filter.mp ((axialBoxTemplate_cut d a b c e (ε := ε) hm).symm ▸ h)).2
    exact Finset.mem_filter.mpr ⟨hW h,hf⟩

/-- The directional crossing test in integer gate coordinates. -/
def axialBoxGateTest (d : Direction) (a b c e : ℤ) (l : List Dart) : Prop :=
  let B := axialBoxLimits d a b c e
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    (axialCoordinates d first.tail).1 < B.1.1 ∧ B.1.2 < (axialCoordinates d last.head).1

private theorem int_le_lower_half (a b : ℤ) : (a : ℝ) ≤ (b : ℝ)-1/2 ↔ a < b := by
  constructor
  · intro h
    by_contra! hn
    have hh : (b : ℝ) ≤ a := by exact_mod_cast hn
    linarith
  · intro h
    have hh : (a : ℝ) ≤ (b : ℝ)-1 := by exact_mod_cast (show a ≤ b-1 by omega)
    linarith

private theorem upper_half_le_int (a b : ℤ) : (a : ℝ)+1/2 ≤ (b : ℝ) ↔ a < b := by
  constructor
  · intro h
    by_contra! hn
    have hh : (b : ℝ) ≤ a := by exact_mod_cast hn
    linarith
  · intro h
    have hh : (a : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith

theorem axialBoxTemplate_gate (d : Direction) (a b c e : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (l : List Dart) :
    SeedGateCrossing 0 mesh ε (axialBoxTemplate d a b c e mesh ε) l ↔ axialBoxGateTest d a b c e l := by
  unfold SeedGateCrossing axialBoxGateTest
  apply exists_congr
  intro first
  apply exists_congr
  intro last
  rw [axialBoxTemplate_long,axialBoxTemplate_long]
  let B := axialBoxLimits d a b c e
  change (_ ∧ _ ∧ _ ≤ mesh*((B.1.1:ℝ)-1/2)-2*ε+2*ε ∧
      mesh*((B.1.2:ℝ)+1/2)+2*ε-2*ε ≤ _) ↔ _
  simp only [sub_add_cancel,add_sub_cancel_right,mul_le_mul_iff_right₀ hm,int_le_lower_half,upper_half_le_int,B]

theorem axialBoxTemplate_card (d : Direction) (a b c e : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (latticeBox a b c e) 0 mesh ε (axialBoxTemplate d a b c e mesh ε) ω).card =
      orientedWindowCount (latticeBox a b c e) (axialBoxGateTest d a b c e) ω := by
  classical
  unfold seedCrossings orientedWindowCount windowCount terminalCount
  generalize axialBoxTemplate_cut d a b c e (ε := ε) hm = he
  generalize seedCut (latticeBox a b c e) 0 mesh ε (axialBoxTemplate d a b c e mesh ε) = W at he ⊢
  subst W
  congr 1
  exact Finset.filter_congr fun a _ ↦ axialBoxTemplate_gate d _ _ _ _ hm (a.trace ω)

theorem axialBoxTemplate_card_of_contains (W : Finset Vertex)
    (d : Direction) (a b c e : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config)
    (hW : latticeBox a b c e ⊆ W) :
    (seedCrossings W 0 mesh ε (axialBoxTemplate d a b c e mesh ε) ω).card =
      orientedWindowCount (latticeBox a b c e) (axialBoxGateTest d a b c e) ω := by
  classical
  unfold seedCrossings orientedWindowCount windowCount terminalCount
  generalize axialBoxTemplate_cut_of_contains W d a b c e (ε := ε) hm hW = he
  generalize seedCut W 0 mesh ε (axialBoxTemplate d a b c e mesh ε) = V at he ⊢
  subst V
  congr 1
  exact Finset.filter_congr fun a _ ↦ axialBoxTemplate_gate d _ _ _ _ hm (a.trace ω)

private theorem axialBoxGate_of_terminal {d : Direction} {a b c e : ℤ}
    (stub : CutStub (latticeBox a b c e)) (ω : Config) (last : Dart)
    (hEnd : (stub.trace ω).getLast? = some last)
    (hGate : axialBoxGateTest d a b c e (stub.trace ω)) :
    let B := axialBoxLimits d a b c e
    (axialCoordinates d stub.dart.tail).1 = B.1.1-1 ∧
    (axialCoordinates d last.head).1 = B.1.2+1 ∧
    B.2.1 ≤ (axialCoordinates d stub.dart.tail).2 ∧ (axialCoordinates d stub.dart.tail).2 ≤ B.2.2 ∧
    B.2.1 ≤ (axialCoordinates d last.head).2 ∧ (axialCoordinates d last.head).2 ≤ B.2.2 := by
  obtain ⟨first,last',hHead,hLast,hlo,hhi⟩ := hGate
  have he := Option.some.inj (hHead.symm.trans (terminal_head?_eq stub ω))
  subst first
  have hl := Option.some.inj (hLast.symm.trans hEnd)
  subst last'
  have hIn := (mem_latticeBox _ _ _ _ _).mp stub.head_inside
  have hOut : last.tail ∈ latticeBox a b c e := by
    have hIdx : stub.exitIndex ω < (stub.trace ω).length := by simp
    have hLastD : last = ((successor ω)^[stub.exitIndex ω] stub.dart) := by
      rw [List.getLast?_eq_getElem?,stub.trace_length,Nat.add_sub_cancel,
        List.getElem?_eq_getElem hIdx,stub.trace_getElem] at hEnd
      exact (Option.some.inj hEnd).symm
    rw [hLastD]
    exact CutStub.iterate_tail_inside stub ω _ (stub.exitIndex_pos ω) le_rfl
  have hOut' := (mem_latticeBox _ _ _ _ _).mp hOut
  generalize stub.dart = first at hlo hIn ⊢
  rcases first with ⟨⟨px,py⟩,k⟩
  rcases last with ⟨⟨qx,qy⟩,t⟩
  cases d <;> cases k <;> cases t <;>
    simp [axialBoxLimits,axialCoordinates,Dart.head,Direction.step] at hlo hhi hIn hOut' ⊢
  all_goals omega

/-- The actual three seed templates used as destinations of axial extension. -/
noncomputable def lowerULeftTemplate (x y m : ℤ) (mesh ε : ℝ) : SeedData :=
  axialBoxTemplate .north (x-89*m) (x-87*m) (y+1) (y+90*m) mesh ε

noncomputable def lowerUCenterTemplate (x y m : ℤ) (mesh ε : ℝ) : SeedData :=
  axialBoxTemplate .east (x-90*m) (x+90*m) (y+87*m) (y+89*m) mesh ε

noncomputable def lowerURightTemplate (x y m : ℤ) (mesh ε : ℝ) : SeedData :=
  axialBoxTemplate .south (x+87*m) (x+89*m) (y+1) (y+91*m) mesh ε

private theorem lowerULeft_gate_iff (x y m : ℤ) (ω : Config) (a : CutStub (lowerULeft x y m)) :
    axialBoxGateTest .north (x-89*m) (x-87*m) (y+1) (y+90*m) (a.trace ω) ↔
      lowerULeftTest x y m (a.trace ω) := by
  constructor
  · intro h
    obtain ⟨last,hLast,_⟩ := terminal_last_head_outside a ω
    have he := axialBoxGate_of_terminal a ω last hLast h
    simp only [axialBoxLimits,axialCoordinates] at he
    refine ⟨a.dart,last,terminal_head?_eq a ω,hLast,?_,?_⟩
    · obtain ⟨h₁,_,h₃,h₄,_,_⟩ := he
      omega
    · obtain ⟨_,h₂,_,_,h₅,h₆⟩ := he
      omega
  · rintro ⟨first,last,hFirst,hLast,hlo,hhi⟩
    exact ⟨first,last,hFirst,hLast,by change first.tail.2 < y+1; omega,
      by change y+90*m < last.head.2; omega⟩

private theorem lowerUCenter_gate_iff (x y m : ℤ) (ω : Config) (a : CutStub (lowerUCenter x y m)) :
    axialBoxGateTest .east (x-90*m) (x+90*m) (y+87*m) (y+89*m) (a.trace ω) ↔
      lowerUCenterTest x y m (a.trace ω) := by
  constructor
  · intro h
    obtain ⟨last,hLast,_⟩ := terminal_last_head_outside a ω
    have he := axialBoxGate_of_terminal a ω last hLast h
    exact ⟨a.dart,last,terminal_head?_eq a ω,hLast,⟨he.1,he.2.2.1,he.2.2.2.1⟩,
      ⟨he.2.1,he.2.2.2.2.1,he.2.2.2.2.2⟩⟩
  · rintro ⟨first,last,hFirst,hLast,hlo,hhi⟩
    exact ⟨first,last,hFirst,hLast,by change first.tail.1 < x-90*m; omega,
      by change x+90*m < last.head.1; omega⟩

private theorem lowerURight_gate_iff (x y m : ℤ) (ω : Config) (a : CutStub (lowerURight x y m)) :
    axialBoxGateTest .south (x+87*m) (x+89*m) (y+1) (y+91*m) (a.trace ω) ↔
      lowerURightTest x y m (a.trace ω) := by
  constructor
  · intro h
    obtain ⟨last,hLast,_⟩ := terminal_last_head_outside a ω
    have he := axialBoxGate_of_terminal a ω last hLast h
    simp only [axialBoxLimits,axialCoordinates] at he
    refine ⟨a.dart,last,terminal_head?_eq a ω,hLast,?_,?_⟩
    · obtain ⟨h₁,_,h₃,h₄,_,_⟩ := he
      omega
    · obtain ⟨_,h₂,_,_,h₅,h₆⟩ := he
      omega
  · rintro ⟨first,last,hFirst,hLast,hlo,hhi⟩
    exact ⟨first,last,hFirst,hLast,by change -first.tail.2 < -(y+91*m); omega,
      by change -(y+1) < -last.head.2; omega⟩

private theorem orientedWindowCount_congr_test {inside : Finset Vertex}
    (ω : Config) {P Q : List Dart → Prop}
    (h : ∀ a : CutStub inside, P (a.trace ω) ↔ Q (a.trace ω)) :
    orientedWindowCount inside P ω = orientedWindowCount inside Q ω := by
  classical
  unfold orientedWindowCount windowCount terminalCount
  exact congrArg Finset.card (Finset.filter_congr fun a _ ↦ h a)

theorem lowerULeft_count_eq_axialGate (x y m : ℤ) (ω : Config) :
    orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω =
      orientedWindowCount (lowerULeft x y m)
        (axialBoxGateTest .north (x-89*m) (x-87*m) (y+1) (y+90*m)) ω :=
  (orientedWindowCount_congr_test ω (lowerULeft_gate_iff x y m ω)).symm

theorem lowerUCenter_count_eq_axialGate (x y m : ℤ) (ω : Config) :
    orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω =
      orientedWindowCount (lowerUCenter x y m)
        (axialBoxGateTest .east (x-90*m) (x+90*m) (y+87*m) (y+89*m)) ω :=
  (orientedWindowCount_congr_test ω (lowerUCenter_gate_iff x y m ω)).symm

theorem lowerURight_count_eq_axialGate (x y m : ℤ) (ω : Config) :
    orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω =
      orientedWindowCount (lowerURight x y m)
        (axialBoxGateTest .south (x+87*m) (x+89*m) (y+1) (y+91*m)) ω :=
  (orientedWindowCount_congr_test ω (lowerURight_gate_iff x y m ω)).symm

theorem lowerULeftTemplate_card (x y m : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (lowerULeft x y m) 0 mesh ε (lowerULeftTemplate x y m mesh ε) ω).card =
      orientedWindowCount (lowerULeft x y m) (lowerULeftTest x y m) ω :=
  (axialBoxTemplate_card .north _ _ _ _ hm ω).trans
    (orientedWindowCount_congr_test ω (lowerULeft_gate_iff x y m ω))

theorem lowerUCenterTemplate_card (x y m : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (lowerUCenter x y m) 0 mesh ε (lowerUCenterTemplate x y m mesh ε) ω).card =
      orientedWindowCount (lowerUCenter x y m) (lowerUCenterTest x y m) ω :=
  (axialBoxTemplate_card .east _ _ _ _ hm ω).trans
    (orientedWindowCount_congr_test ω (lowerUCenter_gate_iff x y m ω))

theorem lowerURightTemplate_card (x y m : ℤ) {mesh ε : ℝ} (hm : 0 < mesh) (ω : Config) :
    (seedCrossings (lowerURight x y m) 0 mesh ε (lowerURightTemplate x y m mesh ε) ω).card =
      orientedWindowCount (lowerURight x y m) (lowerURightTest x y m) ω :=
  (axialBoxTemplate_card .south _ _ _ _ hm ω).trans
    (orientedWindowCount_congr_test ω (lowerURight_gate_iff x y m ω))

/-- The three axial template means imply exactly the input of the
canonical U-return tail, with no change of scale or endpoint convention. -/
theorem axialURectangleMeansAbove_of_template_means (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c threshold : ℝ) (mesh ε : ℕ → ℝ) (hm : ∀ u, 0 < mesh u)
    (h : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → threshold ≤ κ q hq u → ∀ x y : ℤ,
      let m : ℕ := 2^(u-15)
      (c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerULeft x y m) 0 (mesh u) (ε u)
        (lowerULeftTemplate x y m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerUCenter x y m) 0 (mesh u) (ε u)
        (lowerUCenterTemplate x y m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerURight x y m) 0 (mesh u) (ε u)
        (lowerURightTemplate x y m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq)) :
    AxialURectangleMeansAbove q hq c threshold := by
  intro u hu hreg hlarge x y
  simpa only [lowerULeftTemplate_card _ _ _ (hm u),lowerUCenterTemplate_card _ _ _ (hm u),
    lowerURightTemplate_card _ _ _ (hm u)] using h u hu hreg hlarge x y

theorem axialURectangleMeans_of_template_means (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ) (mesh ε : ℕ → ℝ) (hm : ∀ u, 0 < mesh u)
    (h : ∀ u : ℕ, 17 ≤ u → RegularOne (κ q hq) u → ∀ x y : ℤ,
      let m : ℕ := 2^(u-15)
      (c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerULeft x y m) 0 (mesh u) (ε u)
        (lowerULeftTemplate x y m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerUCenter x y m) 0 (mesh u) (ε u)
        (lowerUCenterTemplate x y m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq) ∧
      (c * κ q hq u ≤ ∫ ω, ((seedCrossings (lowerURight x y m) 0 (mesh u) (ε u)
        (lowerURightTemplate x y m (mesh u) (ε u)) ω).card : ℝ) ∂iidLaw q hq)) :
    AxialURectangleMeans q hq c :=
  fun u hu hreg ↦ axialURectangleMeansAbove_of_template_means q hq c 0 mesh ε hm
    (fun u hu hreg _ ↦ h u hu hreg) u hu hreg (zero_le_one.trans (one_le_κ q hq u))

end Lorentz.Geometry
