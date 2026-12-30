module

public import Lorentz.SeedCrossing
public import Lorentz.RectangleCapture

@[expose] public section

namespace Lorentz.Geometry

open Function
open Lorentz.Surgery

/-- Capture a terminal trace between two projection gates of a finite cut.
The spacing assumption ensures an edge cannot jump both gates. -/
theorem capture_projected_terminal
    (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (inside : Finset Vertex) (f : ℕ → ℝ) (left right step : ℝ)
    (hstep : ∀ i, f (i + 1) ≤ f i + step) (hwidth : left + step < right) (hsep : left < right)
    (hstart : f 0 ≤ left) (hfinish : right ≤ f l.length)
    (hinside : ∀ i ≤ l.length,
      ((successor ω)^[i] e).tail ∈ inside ↔ left < f i ∧ f i < right) :
    ∃ a : CutStub inside, ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧
      a.trace ω = dartInterval l i j ∧ a.dart = (successor ω)^[i] e ∧
      left < f (i + 1) ∧ f i ≤ left ∧ f (j - 1) < right ∧ right ≤ f j := by
  classical
  let E := (Finset.range (l.length + 1)).filter (fun i ↦ right ≤ f i)
  have hn : E.Nonempty := ⟨l.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfinish⟩⟩
  let j := E.min' hn
  obtain ⟨hjr, hRight⟩ := Finset.mem_filter.mp (Finset.min'_mem E hn)
  change right ≤ f j at hRight
  have hj : j ≤ l.length := Nat.le_of_lt_succ (Finset.mem_range.mp hjr)
  have hbefore (n : ℕ) (hn : n < j) : f n < right := by
    by_contra! hh
    exact (not_lt_of_ge (Finset.min'_le E n (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hh⟩))) hn
  have hjpos : 0 < j := by
    by_contra! he
    have hj0 : j = 0 := by omega
    rw [hj0] at hRight
    exact (hstart.trans_lt hsep).not_ge hRight
  let P := (Finset.range j).filter (fun i ↦ f i ≤ left)
  have hP : P.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjpos, hstart⟩⟩
  let i := P.max' hP
  obtain ⟨hir, hLeft⟩ := Finset.mem_filter.mp (Finset.max'_mem P hP)
  have hij : i < j := Finset.mem_range.mp hir
  change f i ≤ left at hLeft
  have hgap : i + 1 < j := by
    by_contra! hle
    have he : i + 1 = j := by omega
    have ht := hstep i
    rw [he] at ht
    linarith
  have hm (n : ℕ) (hin : i < n) (hnj : n < j) : left < f n ∧ f n < right := by
    refine ⟨?_, hbefore n hnj⟩
    by_contra! hh
    exact (not_lt_of_ge (Finset.le_max' P n (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hnj, hh⟩))) hin
  let d := (successor ω)^[i] e
  have hdhead : d.head = ((successor ω)^[i + 1] e).tail := by
    rw [iterate_succ_apply', successor_tail]
  let a : CutStub inside :=
    ⟨d, hdhead ▸ (hinside _ (by omega)).mpr (hm _ (by omega) hgap),
      fun hv ↦ (not_lt_of_ge hLeft) ((hinside _ (by omega)).mp hv).1⟩
  have htrace : a.trace ω = dartInterval l i j := by
    symm
    refine eq_cutTrace_of_follows_exit a ω _ (dartInterval_head?_eq ω e l hfirst hf hij hj)
      (follows_dartInterval ω hf i j) ?_ ?_
    · intro n hn
      have hn' : n < (dartInterval l i j).length := by omega
      have hnj : i + n + 1 < j := by rw [dartInterval_length l hj] at hn; omega
      rw [dartInterval_getElem _ hj hn', follows_getElem_iterate ω e l hfirst hf,
        ← successor_tail, ← iterate_succ_apply' (successor ω) (i + n) e]
      exact (hinside _ (by omega)).mpr (hm _ (by omega) hnj)
    · let n := j - i - 1
      have hn : n < (dartInterval l i j).length := by rw [dartInterval_length l hj]; omega
      let out := (dartInterval l i j)[n]
      have he : out.head = ((successor ω)^[j] e).tail := by
        dsimp [out]
        rw [dartInterval_getElem _ hj hn, follows_getElem_iterate ω e l hfirst hf,
          ← successor_tail, ← iterate_succ_apply' (successor ω) (i + n) e]
        rw [show (i + n).succ = j by dsimp [n]; omega]
      refine ⟨out, ?_, ?_⟩
      · rw [List.getLast?_eq_getElem?, dartInterval_length l hj, List.getElem?_eq_getElem (by
          rw [dartInterval_length l hj]; omega)]
        rfl
      · rw [he]
        exact fun hh ↦ (not_lt_of_ge hRight) ((hinside _ hj).mp hh).2
  exact ⟨a, i, j, hij, hj, htrace, rfl, (hm _ (by omega) hgap).1, hLeft,
    hbefore _ (by omega), hRight⟩


/-- Coordinates relative to the fixed center and mesh of the template family. -/
def seedLatticePoint (origin : Point) (mesh : ℝ) (v : Vertex) : Point :=
  (mesh * ((v.1 : ℝ) - origin.1), mesh * ((v.2 : ℝ) - origin.2))

theorem seedLong_step (a : SeedData) (hu : a.1.1 ^ 2 + a.1.2 ^ 2 = 1)
    (origin : Point) (mesh : ℝ) (hm : 0 ≤ mesh) (d : Dart) :
    seedLong a (seedLatticePoint origin mesh d.head) ≤
      seedLong a (seedLatticePoint origin mesh d.tail) + mesh := by
  have ha : |a.1.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.1.2]) zero_le_one
  have hb : |a.1.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a.1.1]) zero_le_one
  obtain ⟨h₁, h₃⟩ := abs_le.mp ha
  obtain ⟨h₂, h₄⟩ := abs_le.mp hb
  rcases d with ⟨⟨x,y⟩, d⟩
  cases d <;> simp [Dart.head, Direction.step, seedLatticePoint, seedLong]
  · nlinarith only [mul_le_mul_of_nonneg_left h₃ hm]
  · nlinarith only [mul_le_mul_of_nonneg_left h₄ hm]
  · nlinarith only [mul_le_mul_of_nonneg_left h₁ hm]
  · nlinarith only [mul_le_mul_of_nonneg_left h₂ hm]

/-- The actual finite lattice cut for a seed rectangle. -/
noncomputable def seedCut (W : Finset Vertex) (origin : Point) (mesh ε : ℝ)
    (a : SeedData) : Finset Vertex := by
  classical
  exact W.filter fun v ↦
    let p := seedLatticePoint origin mesh v
    a.2.1.1 + 2 * ε < seedLong a p ∧ seedLong a p < a.2.1.2 - 2 * ε ∧
    a.2.2.1 - 2 * ε < seedShort a p ∧ seedShort a p < a.2.2.2 + 2 * ε

/-- A test on terminal lists only, for a left-gate entrance and right-gate exit. -/
def SeedGateCrossing (origin : Point) (mesh ε : ℝ) (a : SeedData) (l : List Dart) : Prop :=
  ∃ first last : Dart, l.head? = some first ∧ l.getLast? = some last ∧
    seedLong a (seedLatticePoint origin mesh first.tail) ≤ a.2.1.1 + 2 * ε ∧
    a.2.1.2 - 2 * ε ≤ seedLong a (seedLatticePoint origin mesh last.head)

/-- Finite lattice template capture is uniform over configurations and input paths.
The chosen terminal trace is a sublist of the original, so it inherits its bonds. -/
theorem finite_seed_captures_lattice_path (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : Finset (seedDomain δ),
      (∀ a ∈ T,
        (1 + δ / 2) * (seedHeight a.val + 4 * (δ / 128)) ≤
          seedWidth a.val - 4 * (δ / 128)) ∧
      ∀ (W : Finset Vertex) (origin : Point) (mesh : ℝ), 0 < mesh → mesh ≤ 1 / 4 →
      ∀ (ω : Config) (e : Dart) (l : List Dart) (b : seedDomain δ),
      l.head? = some e → TraceSegment.follows ω l →
      (∀ i ≤ l.length, let v := ((successor ω)^[i] e).tail
        let p := seedLatticePoint origin mesh v
        v ∈ W ∧ |p.1| ≤ 8 ∧ |p.2| ≤ 8 ∧
        b.val.2.2.1 ≤ seedShort b.val p ∧ seedShort b.val p ≤ b.val.2.2.2) →
      seedLong b.val (seedLatticePoint origin mesh e.tail) = b.val.2.1.1 →
      seedLong b.val (seedLatticePoint origin mesh ((successor ω)^[l.length] e).tail) =
        b.val.2.1.2 →
      ∃ a ∈ T, ∃ stub : CutStub (seedCut W origin mesh (δ / 128) a.val),
        (stub.trace ω).Sublist l ∧ SeedGateCrossing origin mesh (δ / 128) a.val (stub.trace ω) := by
  obtain ⟨T, hshape, hT⟩ := exists_finite_seed_templates δ hδ hδ'
  refine ⟨T, hshape, ?_⟩
  intro W origin mesh hm hm' ω e l b hhead hfollow hlocal hlo hhi
  obtain ⟨a, ha, hleft, hright, hshort⟩ := hT b.val b.property
  let ε := δ / 128
  let L := a.val.2.1.1 + 2 * ε
  let R := a.val.2.1.2 - 2 * ε
  let X (i : ℕ) := ((successor ω)^[i] e).tail
  let f (i : ℕ) := seedLong a.val (seedLatticePoint origin mesh (X i))
  have hstep (i : ℕ) : f (i + 1) ≤ f i + mesh := by
    simp only [f, X, iterate_succ_apply', successor_tail]
    exact seedLong_step a.val a.property.2.1 origin mesh hm.le _
  have hwidth : (1/2 : ℝ) ≤ seedWidth a.val := a.property.2.2.1
  have hsep : L + mesh < R := by
    unfold seedWidth at hwidth
    dsimp [L, R, ε]
    linarith
  have hstart : f 0 ≤ L := by
    obtain ⟨_, hx, hy, _⟩ := hlocal 0 (Nat.zero_le _)
    dsimp [f, X, L, ε]
    have h := hleft (seedLatticePoint origin mesh e.tail)
      (by simpa using hx) (by simpa using hy) hlo
    linarith
  have hfinish : R ≤ f l.length := by
    obtain ⟨_, hx, hy, _⟩ := hlocal l.length le_rfl
    have h := hright _ hx hy hhi
    dsimp [R, f, X, ε]
    linarith
  have hinside (i : ℕ) (hi : i ≤ l.length) :
      X i ∈ seedCut W origin mesh ε a.val ↔ L < f i ∧ f i < R := by
    obtain ⟨hW, hx, hy, hb, ht⟩ := hlocal i hi
    obtain ⟨h₁, h₂⟩ := hshort _ hx hy hb ht
    simp only [seedCut, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2.1⟩, fun ⟨hL, hR⟩ ↦
      ⟨hW, hL, hR, by dsimp [ε] at *; linarith, by dsimp [ε] at *; linarith⟩⟩
  obtain ⟨stub, i, j, hij, hj, htrace, _, _, hentry, _, hexit⟩ :=
    capture_projected_terminal ω e l hhead hfollow (seedCut W origin mesh ε a.val)
      f L R mesh hstep hsep (lt_of_le_of_lt (le_add_of_nonneg_right hm.le) hsep)
      hstart hfinish hinside
  refine ⟨a, ha, stub, ?_, ?_⟩
  · rw [htrace]
    exact (List.take_prefix _ _).sublist.trans (List.drop_sublist _ _)
  · let k := j - i - 1
    have hk : k < (dartInterval l i j).length := by rw [dartInterval_length _ hj]; omega
    let out := (dartInterval l i j)[k]
    refine ⟨(successor ω)^[i] e, out, ?_, ?_, hentry, ?_⟩
    · rw [htrace]
      exact dartInterval_head?_eq ω e l hhead hfollow hij hj
    · have hidx : (dartInterval l i j).length - 1 = k := by
        rw [dartInterval_length _ hj]
      rw [htrace, List.getLast?_eq_getElem?, hidx, List.getElem?_eq_getElem hk]
    · have hout : out.head = X j := by
        dsimp [out, X]
        rw [dartInterval_getElem _ hj hk, follows_getElem_iterate ω e l hhead hfollow,
          ← successor_tail, ← iterate_succ_apply' (successor ω) (i + k) e,
          show (i + k).succ = j by dsimp [k]; omega]
      rw [hout]
      exact hexit

end Lorentz.Geometry
