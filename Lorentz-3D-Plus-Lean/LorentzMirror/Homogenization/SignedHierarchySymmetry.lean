import LorentzMirror.Homogenization.SignedPhysicalInputLaw

open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical

namespace LorentzMirror.Homogenization

variable {b d : ℕ} [NeZero b]

/-- The same signed linear action conjugates each successive parent
map in the original digit hierarchy. -/
theorem alignedTileParent_signedGridDigits (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (z : GridDigits b d) (x : Site d) (j : ℕ) :
    alignedTileParent (fun i k => signedGridDigits e flip z (i,k)) j (signedCellName e flip x) =
      signedCellName e flip (alignedTileParent (fun i k => z (i,k)) j x) := by
  funext i
  let t := (z (e.symm i,j)).val
  change (signedCellName e flip x i + (signedGridDigits e flip z (i,j)).val)/(b : ℤ) =
    if flip i then -((x (e.symm i) + (t : ℤ))/(b : ℤ)) else (x (e.symm i)+(t : ℤ))/(b : ℤ)
  by_cases hi : flip i = true
  · have ht : t+1 ≤ b := (z (e.symm i,j)).isLt
    simp only [signedCellName,signedGridDigits,hi,ite_true,Fin.val_rev]
    change (-x (e.symm i) + ((b-(t+1) : ℕ) : ℤ))/(b : ℤ) = _
    rw [Nat.cast_sub ht,Nat.cast_add,Nat.cast_one]
    rw [show -x (e.symm i) + ((b : ℤ)-((t : ℤ)+1)) =
      (b : ℤ)-1-(x (e.symm i)+(t : ℤ)) by ring]
    exact signedGrid_ediv_reflected _ _ (by exact_mod_cast NeZero.pos b)
  · simp [signedCellName,signedGridDigits,hi,t]

/-- The signed permutation transports the exact finite child lists. -/
theorem alignedTileChildren_signedGridDigits (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (z : GridDigits b d) (x : Site d) (j : ℕ) :
    alignedTileChildren (fun i k => signedGridDigits e flip z (i,k)) j (signedCellName e flip x) =
      (alignedTileChildren (fun i k => z (i,k)) j x).image (signedCellName e flip) := by
  ext y
  let S := (signedLatticeSymmetry e flip).site.toEquiv
  obtain ⟨v,rfl⟩ := S.surjective y
  change signedCellName e flip v ∈ _ ↔ signedCellName e flip v ∈ _
  rw [mem_alignedTileChildren (NeZero.pos b),alignedTileParent_signedGridDigits]
  have hinj : Function.Injective (signedCellName e flip) := S.injective
  rw [hinj.eq_iff,Finset.mem_image]
  exact ⟨fun h => ⟨v,(mem_alignedTileChildren (NeZero.pos b) _ _ _ _).mpr h,rfl⟩,
    fun ⟨u,hu,he⟩ => (mem_alignedTileChildren (NeZero.pos b) _ _ _ _).mp (hinj he ▸ hu)⟩

/-- There is no lexicographic dependence in the recursive retained
hierarchy: its at-most-one-bad-child rule is preserved by the exact
transport of the elementary cell predicates. -/
theorem signedGrid_goodAt_iff (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (z : GridDigits b d) (base new : Site d → Prop)
    (hbase : ∀ x, new (signedCellName e flip x) ↔ base x) (j : ℕ) (x : Site d) :
    goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => signedGridDigits e flip z (i,k)))
      new j (signedCellName e flip x) ↔
      goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => z (i,k))) base j x := by
  induction j generalizing x with
  | zero => exact hbase x
  | succ j ih =>
    unfold goodAt
    rw [alignedTileChildren_signedGridDigits]
    let C := alignedTileChildren (fun i k => z (i,k)) j x
    let old := goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => z (i,k))) base j
    let fresh := goodAt (L := fun _ => Site d)
      (alignedTileChildren (fun i k => signedGridDigits e flip z (i,k))) new j
    have hinj : Function.Injective (signedCellName e flip) := (signedLatticeSymmetry e flip).site.injective
    have he : ((C.image (signedCellName e flip)).filter (fun x => ¬fresh x)) =
        (C.filter (fun x => ¬old x)).image (signedCellName e flip) := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨u,hu,rfl⟩,hf⟩
        exact ⟨u,⟨hu,fun ho => hf ((ih u).mpr ho)⟩,rfl⟩
      · rintro ⟨u,⟨hu,ho⟩,rfl⟩
        exact ⟨⟨u,hu,rfl⟩,fun hf => ho ((ih u).mp hf)⟩
    change ((C.image (signedCellName e flip)).filter (fun x => ¬fresh x)).card ≤ 1 ↔
      (C.filter (fun x => ¬old x)).card ≤ 1
    rw [he,Finset.card_image_of_injective _ hinj]

end LorentzMirror.Homogenization
