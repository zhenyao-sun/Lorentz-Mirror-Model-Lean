import LorentzMirror.Homogenization.RareRoot.AnchorGeometry
import LorentzMirror.Foundation.Symmetry
import LorentzMirror.Homogenization.GridCellTranslation

open MeasureTheory ProbabilityTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical

namespace LorentzMirror.Homogenization

variable {b d B : ℕ}

/-- The linear action on elementary cell names. Reflection of physical
sites adds the cell-centre offset, while their cell names are negated. -/
def signedCellName (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (q : Site d) : Site d :=
  fun i => if flip i then -q (e.symm i) else q (e.symm i)

/-- The physical signed permutation with the root elementary cell fixed
setwise. Reflected coordinates use the integer offset B−1. -/
def signedCellSite (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (x : Site d) : Site d :=
  fun i => if flip i then (B : ℤ)-1-x (e.symm i) else x (e.symm i)

/-- Reflection of a hierarchy interval complements all of its digits. -/
def signedGridDigits (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (z : GridDigits b d) : GridDigits b d :=
  fun a => if flip a.1 then (z (e.symm a.1,a.2)).rev else z (e.symm a.1,a.2)

theorem signedGrid_ediv_reflected (u N : ℤ) (hN : 0 < N) :
    (N-1-u)/N = -(u/N) := by
  have hmod := Int.emod_add_ediv_mul u N
  have h0 := Int.emod_nonneg u hN.ne'
  have h1 := Int.emod_lt_of_pos u hN
  apply ((Int.ediv_emod_unique (q := -(u/N)) (r := N-1-u%N) hN).mpr ?_).1
  refine ⟨?_,by omega,by omega⟩
  rw [mul_neg,mul_comm N (u/N)]
  linarith

/-- Exact integer cell index identity, also for reflected negative
physical coordinates and elementary cell boundaries. -/
theorem gridCellIndex_signedCellSite (hB : 0 < B)
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (x : Site d) :
    gridCellIndex B (signedCellSite B e flip x) =
      signedCellName e flip (gridCellIndex B x) := by
  ext i
  by_cases hi : flip i = true
  · simpa [gridCellIndex,signedCellSite,signedCellName,hi] using
      signedGrid_ediv_reflected (x (e.symm i)) B (by exact_mod_cast hB)
  · simp [gridCellIndex,signedCellSite,signedCellName,hi]

private theorem digitAmbientRoot_signed_val [NeZero b]
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (z : GridDigits b d)
    (j : ℕ) (i : Fin d) :
    (digitAmbientRoot (fun k l => signedGridDigits e flip z (k,l)) j i).val =
      if flip i then b^j-1-(digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).val
      else (digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).val := by
  induction j with
  | zero =>
    have hx := (digitAmbientRoot (fun k l => z (k,l)) 0 (e.symm i)).isLt
    have hy := (digitAmbientRoot (fun k l => signedGridDigits e flip z (k,l)) 0 i).isLt
    simp only [pow_zero] at hx hy ⊢
    split <;> omega
  | succ j ih =>
    rw [digitAmbientRoot_succ,digitAmbientRoot_succ,ih,pow_succ]
    by_cases hi : flip i = true
    · simp only [signedGridDigits,hi,ite_true,Fin.val_rev]
      let R := (digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).val
      let m := (z (e.symm i,j)).val
      have hR : R < b^j := (digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).isLt
      have hm : m < b := (z (e.symm i,j)).isLt
      have hDigits : (b-(m+1))+m+1 = b := by omega
      have he : b^j * (b-(m+1)) + b^j * m + b^j = b^j*b := by
        calc
          _ = b^j * ((b-(m+1))+m+1) := by ring
          _ = _ := by rw [hDigits]
      change b^j-1-R + b^j*(b-(m+1)) = b^j*b-1-(R+b^j*m)
      omega
    · simp [signedGridDigits,hi]

/-- The digit-complement transformation conjugates all actual
ancestors, simultaneously at every finite level. -/
theorem alignedAncestor_signedGridDigits [NeZero b]
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) (z : GridDigits b d)
    (q : Site d) (j : ℕ) :
    alignedAncestor (fun i k => signedGridDigits e flip z (i,k)) (signedCellName e flip q) j =
      signedCellName e flip (alignedAncestor (fun i k => z (i,k)) q j) := by
  ext i
  rw [alignedAncestor_eq_offset_div (NeZero.pos b),digitAmbientRoot_signed_val]
  by_cases hi : flip i = true
  · simp only [signedCellName,hi,ite_true,alignedAncestor_eq_offset_div (NeZero.pos b)]
    have hP : 0 < b^j := Nat.pow_pos (NeZero.pos b)
    have hval := (digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).isLt
    rw [Nat.cast_sub (show (digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).val ≤ b^j-1 by omega),
      Nat.cast_sub (show 1 ≤ b^j by omega),Nat.cast_pow,Nat.cast_one]
    rw [show -q (e.symm i) + ((b : ℤ)^j-1-
        (digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).val) =
        (b : ℤ)^j-1-(q (e.symm i)+(digitAmbientRoot (fun k l => z (k,l)) j (e.symm i)).val) by ring]
    exact signedGrid_ediv_reflected _ _ (pow_pos (by exact_mod_cast NeZero.pos b) _)
  · simp [signedCellName,hi,alignedAncestor_eq_offset_div (NeZero.pos b)]

private theorem finRev_uniform_preserves (b : ℕ) :
    MeasurePreserving (@Fin.rev b) (uniformOn (Set.univ : Set (Fin b))) (uniformOn Set.univ) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton (fun x => ?_)⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (@Fin.rev b) ⁻¹' {x} = {x.rev} := by
    ext y
    exact (Fin.revPerm.eq_symm_apply).symm
  rw [he]
  simp [uniformOn, ProbabilityTheory.cond_apply]

/-- Independent uniform digits are invariant under the exact
reindexing and complementation used in the reflected hierarchy. -/
theorem signedGridDigits_preserves [NeZero b]
    (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    MeasurePreserving (signedGridDigits (b := b) e flip) (gridDigitLaw b d) (gridDigitLaw b d) := by
  let perm := MeasurableEquiv.piCongrLeft (fun _ : Fin d × ℕ => Fin b)
    (e.prodCongr (Equiv.refl ℕ))
  have hp : MeasurePreserving perm (gridDigitLaw b d) (gridDigitLaw b d) :=
    ⟨perm.measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : Fin d × ℕ => uniformOn (Set.univ : Set (Fin b))) _⟩
  let f (a : Fin d × ℕ) (x : Fin b) := if flip a.1 then x.rev else x
  have hf (a : Fin d × ℕ) :
      MeasurePreserving (f a) (uniformOn (Set.univ : Set (Fin b))) (uniformOn Set.univ) := by
    by_cases ha : flip a.1 = true
    · simpa [f,ha] using finRev_uniform_preserves b
    · have hid : f a = id := by funext x; simp [f,ha]
      rw [hid]
      exact MeasurePreserving.id _
  have hF : MeasurePreserving (fun z a => f a (z a)) (gridDigitLaw b d) (gridDigitLaw b d) := by
    refine ⟨measurable_pi_iff.mpr fun a => (hf a).measurable.comp (measurable_pi_apply a),?_⟩
    unfold gridDigitLaw
    rw [Measure.infinitePi_map_pi _ (fun a => (hf a).measurable)]
    simp only [(hf _).map_eq]
  have he : signedGridDigits (b := b) e flip = (fun z a => f a (z a)) ∘ perm := by
    funext z a
    have h := MeasurableEquiv.piCongrLeft_apply_apply (e.prodCongr (Equiv.refl ℕ))
      (β := fun _ => Fin b) z (e.symm a.1,a.2)
    simpa [perm,f,signedGridDigits] using congrArg (f a) h.symm
  rw [he]
  exact hF.comp hp

end LorentzMirror.Homogenization
