import LorentzMirror.Affine.ExteriorMultiplicity

open scoped BigOperators

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {erased core : Finset (Site d)}

noncomputable def selectedFaceJumps (region : Finset (Site d)) : Finset (V.Jump ω core) := by
  classical
  exact Finset.univ.filter fun j => ∃ x : V.PortAt, j.val.val = .inl x ∧ x.1.val ∈ region

/-- The full selected collection includes all actual outgoing core
incidences in the region. One such label per port suffices, including
distinct labels that have coincident midpoint coordinates. -/
theorem selectedFaceJumps_card (region : Finset (Site d)) :
    (selectedFaceJumps (V := V) (ω := ω) (core := core) region).card ≤ region.card * (2 * d) := by
  classical
  let J := selectedFaceJumps (V := V) (ω := ω) (core := core) region
  have h (j : V.Jump ω core) (hj : j ∈ J) :
      ∃ x : V.PortAt, j.val.val = .inl x ∧ x.1.val ∈ region := (Finset.mem_filter.mp hj).2
  choose x hx hregion using h
  have hcard : J.card ≤ (region ×ˢ (Finset.univ : Finset (Port d))).card := by
    by_cases he : J.Nonempty
    · obtain ⟨j0, hj0⟩ := he
      let pick (j : V.Jump ω core) := if hj : j ∈ J then ((x j hj).1.val, (x j hj).2)
        else ((x j0 hj0).1.val, (x j0 hj0).2)
      apply Finset.card_le_card_of_injOn pick
      · intro j hj
        change j ∈ J at hj
        change pick j ∈ region ×ˢ Finset.univ
        rw [show pick j = ((x j hj).1.val, (x j hj).2) by simp [pick, hj]]
        exact Finset.mem_product.mpr ⟨hregion j hj, Finset.mem_univ _⟩
      · intro j hj l hl he
        change j ∈ J at hj
        change l ∈ J at hl
        have he' : ((x j hj).1.val, (x j hj).2) = ((x l hl).1.val, (x l hl).2) := by
          simpa [pick, hj, hl] using he
        have hs : x j hj = x l hl :=
          Prod.ext (Subtype.ext (Prod.mk.inj he').1) (Prod.mk.inj he').2
        exact Subtype.ext (Subtype.ext ((hx j hj).trans ((congrArg Sum.inl hs).trans (hx l hl).symm)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  simpa [J, Finset.card_product, Port, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm] using hcard

/-- Endpoints of compressed jumps, as physical marked sites. Terminal
labels have no core tail and are excluded from the witness relation. -/
def JumpReaches {axis : Fin d} {plane : ℤ} (registered : V.PortAt → Prop) (k : ℕ)
    (r : FaceRoot V axis plane) (j : V.Jump ω core) : Prop :=
  ∃ x : V.PortAt, j.val.val = .inl x ∧
    (r.endpoint₁.1 ∈ treeBall (ω := ω) (erased := erased) registered x.1 k ∨
      r.endpoint₂.1 ∈ treeBall (ω := ω) (erased := erased) registered x.1 k)

theorem JumpReaches.card_fiber {R : Type*} [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Function.Injective (fun r => (root r).bond))
    (registered : V.PortAt → Prop) (k : ℕ) (j : V.Jump ω core) :
    letI := Classical.propDecidable
    (rootFiber (fun r j => JumpReaches (erased := erased) registered k (root r) j) j).card ≤
      (2 * d + 1)^k * (2 * d) := by
  classical
  cases hj : j.val.val with
  | inr t => simp [rootFiber, JumpReaches, hj]
  | inl x =>
    simpa [rootFiber, JumpReaches, hj] using
      faceRootFiber_card (ω := ω) (erased := erased) Finset.univ root hinj.injOn registered x.1 k

def CrossWindowLink {axis : Fin d} {plane : ℤ} (registered : V.PortAt → Prop)
    (region : Finset (Site d)) (k : ℕ) (r t : FaceRoot V axis plane) : Prop :=
  ∃ x y : V.PortAt, ErasedRoute V ω erased x y ∧
    ¬registered x ∧ ¬registered y ∧
    x.1.val ∈ core ∧ y.1.val ∈ core ∧ V.Active ω (.inl x) ∧
    x.1.val ∈ region ∧ y.1.val ∈ region ∧
    (r.endpoint₁.1 ∈ treeBall (ω := ω) (erased := erased) registered x.1 k ∨
      r.endpoint₂.1 ∈ treeBall (ω := ω) (erased := erased) registered x.1 k) ∧
    (t.endpoint₁.1 ∈ treeBall (ω := ω) (erased := erased) registered y.1 k ∨
      t.endpoint₂.1 ∈ treeBall (ω := ω) (erased := erased) registered y.1 k)

/-- The pointwise face pair bound, in terms of the full selected jumps.
The sum keeps diagonal pairs and applies even when the chosen exterior
link was selected from the same physical sample. -/
theorem crossWindowLink_card {R : Type*} [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Function.Injective (fun r => (root r).bond))
    (registered : V.PortAt → Prop) (region : Finset (Site d)) (k : ℕ) :
    letI := Classical.propDecidable
    let J := selectedFaceJumps (V := V) (ω := ω) (core := core) region
    let bad := ((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      CrossWindowLink (V := V) (ω := ω) (erased := erased) (core := core) registered region k
        (root rt.1) (root rt.2)
    bad.card ≤ ((2 * d + 1)^k * (2 * d))^2 *
      (((Finset.univ : Finset J) ×ˢ (Finset.univ : Finset J)).filter fun (jk : J × J) =>
        Affine.CutVolume.fullPathLabel V ω core jk.1.val =
        Affine.CutVolume.fullPathLabel V ω core jk.2.val).card := by
  classical
  dsimp only
  let J := selectedFaceJumps (V := V) (ω := ω) (core := core) region
  let path (j : J) := Affine.CutVolume.fullPathLabel V ω core j.val
  let touches (r : R) (j : J) := JumpReaches (erased := erased) registered k (root r) j.val
  let M := (2 * d + 1)^k * (2 * d)
  have hsub : ((Finset.univ : Finset R) ×ˢ Finset.univ).filter (fun rt =>
      CrossWindowLink (V := V) (ω := ω) (erased := erased) (core := core) registered region k
        (root rt.1) (root rt.2)) ⊆ linkedRootPairs path touches := by
    intro rt hrt
    obtain ⟨x, y, he, _, _, hx, hy, ha, hxr, hyr, hr, ht⟩ := (Finset.mem_filter.mp hrt).2
    obtain ⟨j, l, hj, hl, hlabel⟩ := erased_route_core_jump_witness he hx hy ha
    have hjr : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hj, hxr⟩
    have hlr : l ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hl, hyr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      ⟨⟨j, hjr⟩, ⟨l, hlr⟩, hlabel, ⟨x, hj, hr⟩, ⟨y, hl, ht⟩⟩⟩
  apply (Finset.card_le_card hsub).trans
  have hf (j : J) : (rootFiber touches j).card ≤ M :=
    JumpReaches.card_fiber (erased := erased) root hinj registered k j.val
  have he := linkedRootPairs_card_le path touches M hf
  convert he using 2
  congr 1
  ext jk
  simp [path]

end LorentzMirror.Affine.Raw
