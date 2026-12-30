module

public import Lorentz.Transport.CircuitOrientation
public import Lorentz.Transport.ContactClearing
public import Lorentz.SeedRotation
public import Lorentz.CollisionRankProbability

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Function Surgery
open scoped Classical

/-- Quarter-turns preserve both the sup-metric clock windows and the
Euclidean bound used by the local blank-return test. -/
theorem rotatePoint_dist (p z : Point) : dist (rotatePoint p) (rotatePoint z) = dist p z := by
  rw [Prod.dist_eq,Prod.dist_eq]
  simp only [rotatePoint,Real.dist_eq,neg_sub_neg,abs_sub_comm,max_comm]

theorem rotatePoint_euclideanDistance (p z : Point) :
    euclideanDistance (rotatePoint p) (rotatePoint z) = euclideanDistance p z := by
  unfold euclideanDistance rotatePoint
  congr 1
  ring

@[simp] theorem rotateVertex_toPoint (p : Vertex) :
    (rotateVertex p).toPoint = rotatePoint p.toPoint := by
  simp [rotateVertex,rotatePoint,Vertex.toPoint]

@[simp] theorem rotateDart_point (e : Dart) (t : ℝ) : e.rotate.point t = rotatePoint (e.point t) := by
  rw [Dart.point,Dart.point,rotated_dart_head]
  apply Prod.ext
  · simp [rotatePoint,rotateVertex,Vertex.toPoint,Dart.rotate]; ring
  · simp [rotatePoint,rotateVertex,Vertex.toPoint,Dart.rotate]

theorem rotatedDart_reverse (e : Dart) : e.reverse.rotate = e.rotate.reverse := by
  apply Dart.ext
  · exact (rotated_dart_head e).symm
  · change (e.direction.opposite).quarterTurn = (e.direction.quarterTurn).opposite
    cases e.direction <;> rfl

private theorem dartPrefix_rotate (ω : Config) (e : Dart) (n : ℕ) :
    dartPrefix (rotateConfig ω) e.rotate n = (dartPrefix ω e n).map Dart.rotate := by
  unfold dartPrefix
  rw [List.map_ofFn]
  congr 1
  funext i
  exact ((rotate_successor ω).iterate_right i.val e).symm

private theorem diameterAtMost_rotate_iff (L : List Dart) (r : ℝ) :
    diameterAtMost r (L.map Dart.rotate) ↔ diameterAtMost r L := by
  constructor
  · intro h e he f hf u hu z hz
    have heq := h e.rotate (List.mem_map_of_mem he) f.rotate (List.mem_map_of_mem hf) u hu z hz
    simpa only [rotateDart_point,rotatePoint_euclideanDistance] using heq
  · intro h e he f hf u hu z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    simpa only [rotateDart_point,rotatePoint_euclideanDistance] using h a ha b hb u hu z hz

private theorem quarterTurn_surjective : Surjective Direction.quarterTurn := by
  intro d
  cases d <;> first | exact ⟨.north,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩

theorem returnWithin_rotate_iff (ω : Config) (p : Vertex) (inside : Set Vertex) (r : ℝ) :
    ReturnWithin (rotateConfig ω) (rotateVertex p) (rotateVertex.symm ⁻¹' inside) (diameterAtMost r) ↔
    ReturnWithin ω p inside (diameterAtMost r) := by
  have hstep (e : Dart) (k : ℕ) : ((successor (rotateConfig ω))^[k] e.rotate).head =
      rotateVertex (((successor ω)^[k] e).head) := by
    rw [← (rotate_successor ω).iterate_right k e,rotated_dart_head]
  have hhead (d : Direction) (k : ℕ) := hstep ⟨p,d⟩ k
  constructor
  · rintro ⟨dir,k,hend,hl,hdiam⟩
    obtain ⟨d,rfl⟩ := quarterTurn_surjective dir
    let e : Dart := ⟨p,d⟩
    change ((successor (rotateConfig ω))^[k] e.rotate).head = rotateVertex p at hend
    refine ⟨d,k,rotateVertex.injective ((hhead d k).symm.trans hend),?_,?_⟩
    · intro i hi
      have h := hl i hi
      change ((successor (rotateConfig ω))^[i] e.rotate).head ∈ rotateVertex.symm ⁻¹' inside ∧
        ((successor (rotateConfig ω))^[i] e.rotate).head ≠ rotateVertex p at h
      rw [hstep] at h
      exact ⟨by simpa only [Set.mem_preimage,Equiv.symm_apply_apply] using h.1,
        fun he ↦ h.2 (congrArg rotateVertex he)⟩
    · change diameterAtMost r (dartPrefix (rotateConfig ω) e.rotate k) at hdiam
      rw [dartPrefix_rotate,diameterAtMost_rotate_iff] at hdiam
      exact hdiam
  · rintro ⟨d,k,hend,hl,hdiam⟩
    let e : Dart := ⟨p,d⟩
    refine ⟨d.quarterTurn,k,?_,?_,?_⟩
    · exact (hstep e k).trans (congrArg rotateVertex hend)
    · intro i hi
      change ((successor (rotateConfig ω))^[i] e.rotate).head ∈ rotateVertex.symm ⁻¹' inside ∧
        ((successor (rotateConfig ω))^[i] e.rotate).head ≠ rotateVertex p
      rw [hstep]
      exact ⟨by simpa only [Set.mem_preimage,Equiv.symm_apply_apply] using (hl i hi).1,
        fun he ↦ (hl i hi).2 (rotateVertex.injective he)⟩
    · change diameterAtMost r (dartPrefix (rotateConfig ω) e.rotate k)
      rw [dartPrefix_rotate,diameterAtMost_rotate_iff]
      exact hdiam

/-- The active test is unchanged after rotating its actual field,
finite domain and nomination locations. The same physical clocks are
used on both sides. -/
def rotateContactClockTest {ι : Type*} (T : ClockTest ι) : ClockTest ι :=
  ⟨T.distance,T.threshold,T.start,T.time,T.alpha,(fun i ↦ (T.nomination i).map rotateVertex),
    rotateConfig T.field,rotateVertex.symm ⁻¹' T.inside⟩

theorem rotateContactClockTest_active {ι : Type*} (T : ClockTest ι)
    (lifetime mark : ι → ℝ) (i : ι) :
    (rotateContactClockTest T).active lifetime mark i ↔ T.active lifetime mark i := by
  unfold ClockTest.active SampledActive rotateContactClockTest
  simp only []
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hx,hN,h⟩
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hN
    exact ⟨y,by simpa only [Set.mem_preimage,Equiv.symm_apply_apply] using hx,hy,
      fun hr ↦ h ((returnWithin_rotate_iff _ _ _ _).mpr hr)⟩
  · rintro ⟨x,hx,hN,h⟩
    exact ⟨rotateVertex x,by simpa only [Set.mem_preimage,Equiv.symm_apply_apply] using hx,
      by rw [hN,Option.map_some], fun hr ↦ h ((returnWithin_rotate_iff _ _ _ _).mp hr)⟩

theorem rotateVertex_dist_iterate (turn : ℕ) (x y : Vertex) :
    dist ((rotateVertex^[turn]) x).toPoint ((rotateVertex^[turn]) y).toPoint =
      dist x.toPoint y.toPoint := by
  induction turn with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',rotateVertex_toPoint,rotateVertex_toPoint,rotatePoint_dist,ih]

theorem rotateConfig_apply_iterate (turn : ℕ) (ω : Config) (x : Vertex) :
    (rotateConfig^[turn]) ω ((rotateVertex^[turn]) x) = (Pairing.swapTurns^[turn]) (ω x) := by
  induction turn with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply']
    change Pairing.swapTurns ((rotateConfig^[k]) ω (rotateVertex.symm (rotateVertex ((rotateVertex^[k]) x)))) = _
    rw [Equiv.symm_apply_apply,ih]

theorem rotateConfig_switch_iterate (turn : ℕ) (ω : Config) (x : Vertex) (p : Pairing) :
    (rotateConfig^[turn]) (switch ω x p) =
      switch ((rotateConfig^[turn]) ω) ((rotateVertex^[turn]) x) ((Pairing.swapTurns^[turn]) p) := by
  have hV : Function.LeftInverse (rotateVertex.symm^[turn]) (rotateVertex^[turn]) :=
    Function.LeftInverse.iterate (Equiv.symm_apply_apply rotateVertex) turn
  have hR : Function.RightInverse (rotateVertex.symm^[turn]) (rotateVertex^[turn]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) turn
  funext y
  obtain ⟨y,rfl⟩ := hR.surjective y
  change (rotateConfig^[turn]) (switch ω x p) ((rotateVertex^[turn]) y) =
    switch ((rotateConfig^[turn]) ω) ((rotateVertex^[turn]) x) ((Pairing.swapTurns^[turn]) p)
      ((rotateVertex^[turn]) y)
  rw [rotateConfig_apply_iterate]
  by_cases he : y = x
  · subst y
    simp
  · rw [switch_eq_of_ne _ _ _ _ he, switch_eq_of_ne _ _ _ _ (fun hh ↦ he (hV.injective hh)),
      rotateConfig_apply_iterate]

/-- Rotate a real nomination tile, including its physical choice test.
The center index and the two independent clock coordinates stay fixed. -/
noncomputable def rotateContactTile (T : NominationTile) : NominationTile where
  sites := T.sites.map rotateVertex.toEmbedding
  choices := fun ω ↦ (T.choices (unrotateConfig ω)).map rotateVertex.toEmbedding
  choices_subset := fun _ ↦ Finset.map_subset_map.mpr (T.choices_subset _)
  choices_congr := by
    intro ω η h
    congr 1
    apply T.choices_congr
    intro y hy
    unfold unrotateConfig
    exact congrArg Pairing.swapTurns (h (rotateVertex y) (Finset.mem_map.mpr ⟨y,hy,rfl⟩))
  choice_update := by
    intro ω x hx p
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_map.mpr
    refine ⟨y,?_,rfl⟩
    have he : unrotateConfig (Function.update ω (rotateVertex y) p) =
        Function.update (unrotateConfig ω) y (Pairing.swapTurns p) := by
      have h := rotateConfig_switch_iterate 1 (unrotateConfig ω) y (Pairing.swapTurns p)
      simp only [iterate_one,rotate_unrotate_config] at h
      have hp : Pairing.swapTurns (Pairing.swapTurns p) = p := by cases p <;> rfl
      rw [hp] at h
      exact (congrArg unrotateConfig h).symm.trans (unrotate_rotate_config _)
    change y ∈ T.choices (unrotateConfig (Function.update ω (rotateVertex y) p))
    rw [he]
    exact T.choice_update hy _

theorem mem_iteratedRotateContactTile_sites (turn : ℕ) (T : NominationTile) (y : Vertex) :
    (rotateVertex^[turn]) y ∈ ((rotateContactTile^[turn]) T).sites ↔ y ∈ T.sites := by
  induction turn with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    change rotateVertex ((rotateVertex^[k]) y) ∈
      (((rotateContactTile^[k]) T).sites.map rotateVertex.toEmbedding) ↔ _
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,ih]

theorem iteratedRotateContactTile_disjoint {ι : Type*} (turn : ℕ) (tile : ι → NominationTile)
    (h : Pairwise fun i k ↦ Disjoint (tile i).sites (tile k).sites) :
    Pairwise fun i k ↦ Disjoint ((rotateContactTile^[turn]) (tile i)).sites
      ((rotateContactTile^[turn]) (tile k)).sites := by
  have hs : Function.Surjective (rotateVertex^[turn]) := (Equiv.surjective rotateVertex).iterate turn
  intro i k hne
  apply Finset.disjoint_left.mpr
  intro z hi hk
  obtain ⟨y,rfl⟩ := hs z
  exact Finset.disjoint_left.mp (h hne) ((mem_iteratedRotateContactTile_sites _ _ _).mp hi)
    ((mem_iteratedRotateContactTile_sites _ _ _).mp hk)

theorem iteratedRotateContactTile_radius {ι : Type*} (turn : ℕ) (tile : ι → NominationTile)
    (center : ι → Vertex) {radius : ℝ}
    (h : ∀ i y, y ∈ (tile i).sites → dist (center i).toPoint y.toPoint ≤ radius) :
    ∀ i z, z ∈ ((rotateContactTile^[turn]) (tile i)).sites →
      dist ((rotateVertex^[turn]) (center i)).toPoint z.toPoint ≤ radius := by
  have hs : Function.Surjective (rotateVertex^[turn]) := (Equiv.surjective rotateVertex).iterate turn
  intro i z hz
  obtain ⟨y,rfl⟩ := hs z
  rw [rotateVertex_dist_iterate]
  exact h i y ((mem_iteratedRotateContactTile_sites _ _ _).mp hz)

theorem rotate_successor_iterate (turn k : ℕ) (ω : Config) (d : Dart) :
    (successor ((rotateConfig^[turn]) ω))^[k] ((Dart.rotate^[turn]) d) =
      (Dart.rotate^[turn]) ((successor ω)^[k] d) := by
  induction turn with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',
      ← (rotate_successor ((rotateConfig^[n]) ω)).iterate_right k ((Dart.rotate^[n]) d),ih]

theorem rotateDart_surjective : Function.Surjective Dart.rotate := by
  intro d
  refine ⟨d.rotate.rotate.rotate,?_⟩
  rcases d with ⟨⟨x,y⟩,a⟩
  cases a <;> simp [Dart.rotate,rotateVertex,Direction.quarterTurn]

noncomputable def turnDartEquiv (turn : ℕ) : Dart ≃ Dart :=
  Equiv.ofBijective (Dart.rotate^[turn]) ⟨rotateDart_injective.iterate turn,rotateDart_surjective.iterate turn⟩

@[simp] theorem turnDartEquiv_apply (turn : ℕ) (d : Dart) :
    turnDartEquiv turn d = (Dart.rotate^[turn]) d := rfl

/-- Pull a fixed inward stub and its complete terminal trace back to
the original physical field, without taking a new trace through any
newly exposed variable. -/
theorem pullbackCutStub_trace (turn : ℕ) {cut physical : Finset Vertex}
    (hcut : ∀ x, x ∈ physical ↔ (rotateVertex^[turn]) x ∈ cut)
    (stub : CutStub cut) (ω : Config) :
    ∃ a : CutStub physical, (Dart.rotate^[turn]) a.dart = stub.dart ∧
      stub.trace ((rotateConfig^[turn]) ω) = (a.trace ω).map (Dart.rotate^[turn]) := by
  obtain ⟨d,hd⟩ := (rotateDart_surjective.iterate turn) stub.dart
  have hh : d.head ∈ physical := (hcut _).mpr (by rw [← iterated_rotatedDart_head,hd]; exact stub.head_inside)
  have ht : d.tail ∉ physical := fun h ↦ stub.tail_outside (by
    rw [← hd,iterated_rotatedDart_tail]
    exact (hcut _).mp h)
  let a : CutStub physical := ⟨d,hh,ht⟩
  have hstep (k : ℕ) : ((successor ((rotateConfig^[turn]) ω))^[k] stub.dart).head ∈ cut ↔
      ((successor ω)^[k] a.dart).head ∈ physical := by
    rw [← hd,rotate_successor_iterate,iterated_rotatedDart_head,← hcut]
  have hidx : stub.exitIndex ((rotateConfig^[turn]) ω) = a.exitIndex ω := by
    apply le_antisymm
    · exact Nat.find_min' _ (fun h ↦ a.head_exitIndex ω ((hstep _).mp h))
    · exact Nat.find_min' _ (fun h ↦ stub.head_exitIndex _ ((hstep _).mpr h))
  refine ⟨a,hd,?_⟩
  apply List.ext_getElem
  · simp only [CutStub.trace_length,List.length_map,hidx]
  · intro i hi hj
    rw [CutStub.trace_getElem,List.getElem_map,CutStub.trace_getElem]
    exact hd ▸ rotate_successor_iterate turn i ω d

end Lorentz.Transport
