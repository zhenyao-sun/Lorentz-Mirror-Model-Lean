import LorentzMirror.Affine.ExteriorJumpWitness
import LorentzMirror.Affine.SearchLines

open Set

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {erased : Finset (Site d)}

noncomputable def treeNeighbors (registered : V.PortAt → Prop) (x : VolumeSite V) :
    Finset (VolumeSite V) := by
  classical
  exact Finset.univ.filter fun y => (interiorGraph V ω erased registered).Adj x y

theorem treeNeighbors_card (registered : V.PortAt → Prop) (x : VolumeSite V) :
    (treeNeighbors (ω := ω) (erased := erased) registered x).card ≤ 2 * d := by
  classical
  let N := treeNeighbors (ω := ω) (erased := erased) registered x
  have h (y : VolumeSite V) (hy : y ∈ N) :
      ∃ a b, ErasedRoute V ω erased (x, a) (y, b) := by
    obtain ⟨_, a, b, _, _, hr⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨a, b, hr⟩
  choose a b hr using h
  have hcard : N.card ≤ (Finset.univ : Finset (Port d)).card := by
    by_cases hn : N.Nonempty
    · obtain ⟨y0, hy0⟩ := hn
      let pick (y : VolumeSite V) := if hy : y ∈ N then a y hy else a y0 hy0
      apply Finset.card_le_card_of_injOn pick (fun _ _ => Finset.mem_univ _)
      intro y hy z hz he
      change y ∈ N at hy
      change z ∈ N at hz
      have heq : a y hy = a z hz := by simpa [pick, hy, hz] using he
      have hother := hr z hz
      rw [← heq] at hother
      exact congrArg Prod.fst ((hr y hy).endpoint_unique V hother)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  simpa [N, Port, Fintype.card_prod, Nat.mul_comm] using hcard

/-- All vertices reachable in at most k registered raw steps. Stays are
permitted, so the set contains every shorter walk as well. -/
noncomputable def treeBall (registered : V.PortAt → Prop) (x : VolumeSite V) :
    ℕ → Finset (VolumeSite V)
  | 0 => {x}
  | k + 1 => by
      classical
      exact (treeBall registered x k).biUnion fun y =>
        insert y (treeNeighbors (ω := ω) (erased := erased) registered y)

theorem treeBall_card (registered : V.PortAt → Prop) (x : VolumeSite V) (k : ℕ) :
    (treeBall (ω := ω) (erased := erased) registered x k).card ≤ (2 * d + 1)^k := by
  classical
  induction k with
  | zero => simp [treeBall]
  | succ k ih =>
    let B := treeBall (ω := ω) (erased := erased) registered x k
    let ext (y : VolumeSite V) := insert y (treeNeighbors (ω := ω) (erased := erased) registered y)
    change (B.biUnion ext).card ≤ _
    calc
      _ ≤ ∑ y ∈ B, (ext y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B, (2 * d + 1) := by
        apply Finset.sum_le_sum
        intro y _
        exact (Finset.card_insert_le y _).trans
          (Nat.add_le_add_right (treeNeighbors_card (ω := ω) (erased := erased) registered y) 1)
      _ = B.card * (2 * d + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem treeBall_self (registered : V.PortAt → Prop) (x : VolumeSite V) (n : ℕ) :
    x ∈ treeBall (ω := ω) (erased := erased) registered x n := by
  classical
  induction n with
  | zero => simp [treeBall]
  | succ n ih =>
    exact Finset.mem_biUnion.mpr ⟨x, ih, Finset.mem_insert_self _ _⟩

theorem treeBall_step {registered : V.PortAt → Prop} {x y z : VolumeSite V} {k : ℕ}
    (hy : y ∈ treeBall (ω := ω) (erased := erased) registered x k)
    (h : (interiorGraph V ω erased registered).Adj y z) :
    z ∈ treeBall (ω := ω) (erased := erased) registered x (k + 1) := by
  classical
  exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h⟩)⟩

theorem treeBall_walk {registered : V.PortAt → Prop} {x y : VolumeSite V}
    (w : (interiorGraph V ω erased registered).Walk x y) :
    y ∈ treeBall (ω := ω) (erased := erased) registered x w.length := by
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => exact treeBall_self _ _ _
  | Hconcat p hp ih => exact (SimpleGraph.Walk.length_concat p hp).symm ▸ treeBall_step ih hp

/-- A possible root bond has a site on the specified face and lies on the
registered central line through one of its terminal marks. Axis-wise
straight lines meet this face in at most one such lower bond site. -/
structure FaceRoot (V : CutVolume d) (axis : Fin d) (plane : ℤ) where
  bond : Site d
  onFace : bond axis = plane
  endpoint₁ : V.PortAt
  endpoint₂ : V.PortAt
  line₁ : bond ∈ axisLine axis endpoint₁.1.val
  line₂ : bond ∈ axisLine axis endpoint₂.1.val

theorem faceBond_unique {axis : Fin d} {plane : ℤ} {a b anchor : Site d}
    (ha : a axis = plane) (hb : b axis = plane)
    (hla : a ∈ axisLine axis anchor) (hlb : b ∈ axisLine axis anchor) :
    a = b := by
  ext i
  by_cases hi : i = axis
  · subst i; exact ha.trans hb.symm
  · exact (hla i hi).trans (hlb i hi).symm

/-- A witness at a core jump tail can be reached from either central
endpoint of a face root. A query budget of k bounds its root fiber by the
number of ports in the radius-k graph ball around the witness. -/
theorem faceRootFiber_card {R : Type*} [DecidableEq R] (roots : Finset R)
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Set.InjOn (fun r => (root r).bond) (roots : Set R))
    (registered : V.PortAt → Prop) (x : VolumeSite V) (k : ℕ) :
    let B := treeBall (ω := ω) (erased := erased) registered x k
    let reaches := fun r => (root r).endpoint₁.1 ∈ B ∨ (root r).endpoint₂.1 ∈ B
    (roots.filter reaches).card ≤ (2 * d + 1)^k * (2 * d) := by
  classical
  let B := treeBall (ω := ω) (erased := erased) registered x k
  let reaches := fun r => (root r).endpoint₁.1 ∈ B ∨ (root r).endpoint₂.1 ∈ B
  let pick (r : R) := if (root r).endpoint₁.1 ∈ B then (root r).endpoint₁ else (root r).endpoint₂
  have hline (r : R) : (root r).bond ∈ axisLine axis (pick r).1.val := by
    unfold pick
    split
    · exact (root r).line₁
    · exact (root r).line₂
  change (roots.filter reaches).card ≤ _
  calc
    _ ≤ (B ×ˢ (Finset.univ : Finset (Port d))).card := by
      apply Finset.card_le_card_of_injOn pick
      · intro r hr
        change r ∈ roots.filter reaches at hr
        apply Finset.mem_product.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        have hreach := (Finset.mem_filter.mp hr).2
        unfold pick
        split
        · assumption
        · exact hreach.resolve_left (by assumption)
      · intro r hr t ht he
        change r ∈ roots.filter reaches at hr
        change t ∈ roots.filter reaches at ht
        apply hinj (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp ht).1
        apply faceBond_unique (root r).onFace (root t).onFace (hline r)
        simpa only [he] using hline t
    _ ≤ _ := by
      rw [Finset.card_product]
      have hp : (Finset.univ : Finset (Port d)).card = 2 * d := by
        simp [Port, Fintype.card_prod, Nat.mul_comm]
      rw [hp]
      exact Nat.mul_le_mul_right _ (treeBall_card (ω := ω) (erased := erased) registered x k)

end LorentzMirror.Affine.Raw
