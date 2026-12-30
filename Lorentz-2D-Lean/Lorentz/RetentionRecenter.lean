module

public import Lorentz.RetentionChoice

@[expose] public section

namespace Lorentz.Geometry

open Function

theorem orbit_successor_root (ω : Config) (e : Dart) (i : ℤ) :
    orbit ω (successor ω e) i = orbit ω e (i+1) := by
  rw [← orbit_shift_geometry]
  simp [orbit]

theorem orbit_reverse_successor_root (ω : Config) (e : Dart) (i : ℤ) :
    orbit ω (successor ω e).reverse i = orbit ω e.reverse (i-1) := by
  have h := orbit_reverse_geometry ω e 1
  rw [show orbit ω e 1 = successor ω e by simp [orbit]] at h
  rw [h, orbit_shift_geometry, sub_eq_add_neg]

namespace CutRetentions

variable {ω : Config} {e : Dart} (R : CutRetentions ω e)

theorem future_first_of_kept_next (hkeep : R.retainedTime 1) : R.future.time 1 = -1 := by
  rcases hkeep with ⟨n,hn⟩ | ⟨n,hn⟩
  · have h := R.past.time_le n
    omega
  · have h := R.future.time_le n
    have hne : n ≠ 0 := by
      intro he
      rw [he,R.future.zero] at hn
      omega
    have he : n = 1 := by omega
    rwa [he] at hn

def shiftedPast : PastRetention ω (successor ω e) where
  time
    | 0 => 0
    | n+1 => R.past.time n - 1
  zero := rfl
  decreasing := by
    intro n
    cases n with
    | zero => change R.past.time 0 - 1 < 0; rw [R.past.zero]; decide
    | succ n =>
      change R.past.time (n+1) - 1 < R.past.time n - 1
      have h := R.past.decreasing n
      omega
  joined := by
    intro n
    cases n with
    | zero =>
      change (orbit ω (successor ω e) (R.past.time 0 - 1)).head =
        (orbit ω (successor ω e) 0).tail
      rw [R.past.zero, orbit_successor_root, orbit_successor_root, orbit_head_geometry]
      norm_num
    | succ n =>
      change (orbit ω (successor ω e) (R.past.time (n+1) - 1)).head =
        (orbit ω (successor ω e) (R.past.time n - 1)).tail
      simpa only [orbit_successor_root, sub_add_cancel] using R.past.joined n

def shiftedFuture (hkeep : R.retainedTime 1) : PastRetention ω (successor ω e).reverse where
  time n := R.future.time (n+1)+1
  zero := by rw [zero_add, R.future_first_of_kept_next hkeep]; norm_num
  decreasing n := add_lt_add_left (R.future.decreasing (n+1)) 1
  joined n := by
    simp only [orbit_reverse_successor_root, add_sub_cancel_right]
    exact R.future.joined (n+1)

/-- Rebase both physical half-retentions to the successor cut without
changing any kept bond. The added past step and removed future step
are both adjacent physical darts, so their gap lists are empty. -/
def shift (hkeep : R.retainedTime 1) : CutRetentions ω (successor ω e) :=
  ⟨R.shiftedPast, R.shiftedFuture hkeep⟩

theorem shift_retainedTime (hkeep : R.retainedTime 1) (i : ℤ) :
    (R.shift hkeep).retainedTime i ↔ R.retainedTime (i+1) := by
  constructor
  · rintro (⟨n,hn⟩ | ⟨n,hn⟩)
    · cases n with
      | zero =>
        change 0 = i at hn
        rw [← hn,zero_add]
        exact hkeep
      | succ n =>
        change R.past.time n - 1 = i at hn
        exact Or.inl ⟨n,by omega⟩
    · change R.future.time (n+1)+1 = -i at hn
      exact Or.inr ⟨n+1,by omega⟩
  · rintro (⟨n,hn⟩ | ⟨n,hn⟩)
    · exact Or.inl ⟨n+1,by
        change R.past.time n - 1 = i
        omega⟩
    · cases n with
      | zero =>
        rw [R.future.zero] at hn
        have hi : i = -1 := by omega
        exact Or.inl ⟨1,by change R.past.time 0 - 1 = i; rw [R.past.zero,hi,zero_sub]⟩
      | succ n =>
        exact Or.inr ⟨n,by change R.future.time (n+1)+1 = -i; omega⟩

theorem shiftedPast_gap_zero : R.shiftedPast.gapDarts 0 = [] := by
  unfold PastRetention.gapDarts
  change orbitIntervalDarts ω (successor ω e) (R.past.time 0 - 1 + 1)
    (0-(R.past.time 0 - 1 + 1)).toNat = []
  simp [R.past.zero,orbitIntervalDarts]

private theorem shiftedFuture_gap_old_zero (hkeep : R.retainedTime 1) :
    R.future.gapDarts 0 = [] := by
  simp [PastRetention.gapDarts, R.future.zero, R.future_first_of_kept_next hkeep,orbitIntervalDarts]

theorem shiftedPast_gap (n : ℕ) :
    R.shiftedPast.gapDarts (n+1) = R.past.gapDarts n := by
  unfold PastRetention.gapDarts orbitIntervalDarts
  change List.ofFn (fun k : Fin ((R.past.time n - 1) -
    (R.past.time (n+1) - 1 + 1)).toNat =>
      orbit ω (successor ω e) (R.past.time (n+1) - 1 + 1 + (k.val : ℤ))) = _
  have hn : ((R.past.time n - 1) - (R.past.time (n+1) - 1 + 1)).toNat =
    (R.past.time n - (R.past.time (n+1) + 1)).toNat := by congr 1; omega
  simp_rw [orbit_successor_root]
  generalize_proofs
  simp only [hn]
  congr 1
  funext k
  simp only [Fin.val_cast]
  congr 1
  omega

theorem shiftedFuture_gap (hkeep : R.retainedTime 1) (n : ℕ) :
    (R.shiftedFuture hkeep).gapDarts n = R.future.gapDarts (n+1) := by
  unfold PastRetention.gapDarts orbitIntervalDarts
  change List.ofFn (fun k : Fin ((R.future.time (n+1)+1) -
    (R.future.time (n+1+1)+1+1)).toNat =>
      orbit ω (successor ω e).reverse (R.future.time (n+1+1)+1+1+(k.val : ℤ))) = _
  have hn : ((R.future.time (n+1)+1) - (R.future.time (n+1+1)+1+1)).toNat =
    (R.future.time (n+1) - (R.future.time (n+1+1)+1)).toNat := by congr 1; omega
  simp_rw [orbit_reverse_successor_root]
  generalize_proofs
  simp only [hn]
  congr 1
  funext k
  simp only [Fin.val_cast]
  congr 1
  omega

private theorem finsum_succ_of_zero (a : ℕ → ZMod 2) (hz : a 0 = 0) :
    (∑ᶠ n, a (n+1)) = ∑ᶠ n, a n := by
  rw [← finsum_mem_range Nat.succ_injective]
  rw [← finsum_mem_support a]
  apply finsum_mem_inter_support_eq'
  intro n hn
  refine ⟨fun _ => hn, fun _ => ?_⟩
  have hp : n ≠ 0 := fun h => hn (h.symm ▸ hz)
  exact ⟨n-1, by omega⟩

theorem shift_omitted_indices (hkeep : R.retainedTime 1)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hb' : Injective fun i : ℤ => (orbit ω (successor ω e) i).bond) (x : Vertex) :
    (R.shift hkeep).past.omittedIndex hb' x = R.past.omittedIndex hb x ∧
      (R.shift hkeep).future.omittedIndex (reverse_orbit_bond_injective hb') x =
        R.future.omittedIndex (reverse_orbit_bond_injective hb) x := by
  let A := fun n => (R.shiftedPast.gapTrail hb' n).index x
  let B := fun n => (R.future.gapTrail (reverse_orbit_bond_injective hb) n).index x
  have hA : A 0 = 0 := by
    change trailFaceIndex (R.shiftedPast.gapDarts 0) x = 0
    rw [R.shiftedPast_gap_zero]
    rfl
  have hB : B 0 = 0 := by
    change trailFaceIndex (R.future.gapDarts 0) x = 0
    rw [R.shiftedFuture_gap_old_zero hkeep]
    rfl
  constructor
  · change (∑ᶠ n, A n) = _
    rw [← finsum_succ_of_zero A hA]
    apply congrArg finsum
    funext n
    change trailFaceIndex (R.shiftedPast.gapDarts (n+1)) x = trailFaceIndex (R.past.gapDarts n) x
    rw [R.shiftedPast_gap]
  · change _ = ∑ᶠ n, B n
    rw [← finsum_succ_of_zero B hB]
    apply congrArg finsum
    funext n
    change trailFaceIndex ((R.shiftedFuture hkeep).gapDarts n) x =
      trailFaceIndex (R.future.gapDarts (n+1)) x
    rw [R.shiftedFuture_gap hkeep]

private def shiftPair : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1+1,p.2+1)
  invFun p := (p.1-1,p.2-1)
  left_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem shifted_crossing (hkeep : R.retainedTime 1) (z : ℤ × ℤ) :
    RetainedCrossing ω (successor ω e) {i | (R.shift hkeep).retainedTime i} z ↔
      RetainedCrossing ω e {i | R.retainedTime i} (shiftPair z) := by
  simp only [RetainedCrossing, shiftPair, Equiv.coe_fn_mk, orbit_successor_root, Set.mem_ofPred_eq,
    R.shift_retainedTime hkeep, sub_add_cancel, add_sub_cancel_right, add_lt_add_iff_right]

theorem shift_crossingFinsum (hkeep : R.retainedTime 1) :
    (∑ᶠ z, cutCrossingBit (RetainedCrossing ω (successor ω e)
      {i | (R.shift hkeep).retainedTime i}) 0 z) =
      ∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 1 z := by
  classical
  apply finsum_eq_of_bijective shiftPair shiftPair.bijective
  intro z
  have hs : z.1 ≤ 0 ∧ 0 < z.2 ↔ (shiftPair z).1 ≤ 1 ∧ 1 < (shiftPair z).2 := by
    change z.1 ≤ 0 ∧ 0 < z.2 ↔ z.1+1 ≤ 1 ∧ 1 < z.2+1
    omega
  unfold cutCrossingBit
  exact if_congr (and_congr (R.shifted_crossing hkeep z) hs) rfl rfl

/-- Re-root the whole physical sign at the successor, on common
retentions containing both passages at the joint vertex. The original
and re-rooted contour sums agree because re-rooting drops one empty
future gap and adds one empty past gap. -/
theorem physicalRetentionSignBit_shift (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hb' : Injective fun i : ℤ => (orbit ω (successor ω e) i).bond)
    (hsurv : ¬ Periodic ω e)
    (hunique : ∀ d, ¬ Periodic ω d → SameTrajectory ω e d)
    (hk : R.retainedTime 1)
    (hkeep : ∀ i, (orbit ω e i).tail = (orbit ω e 1).tail →
      R.retainedTime (i-1) ∧ R.retainedTime i)
    (hcap : ∀ i j, i ≠ 1 → j ≠ 1 →
      (orbit ω e i).tail = (orbit ω e 1).tail →
      (orbit ω e j).tail = (orbit ω e 1).tail → i = j)
    (hcrossOld : (support (cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 0)).Finite)
    (hcrossNew : (support (cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 1)).Finite)
    (hfinite : (support fun c => (R.contours hb c).index (leftDualFace e)).Finite)
    (hfiniteNext : (support fun c => (R.contours hb c).index (leftDualFace (successor ω e))).Finite)
    (hfiniteShift : (support fun c => ((R.shift hk).contours hb' c).index
      (leftDualFace (successor ω e))).Finite) :
    (R.shift hk).physicalRetentionSignBit hb' = R.physicalRetentionSignBit hb := by
  have hcommon := R.sign_successor_on_common_stretch hb hsurv hunique hkeep hcap
    hcrossOld hcrossNew hfinite
  rw [physicalRetentionSignBit, R.shift_crossingFinsum hk]
  have hswap := R.shift_omitted_indices hk hb hb' (leftDualFace (successor ω e))
  have hsum :
      (∑ᶠ c, ((R.shift hk).contours hb' c).index (leftDualFace (successor ω e))) =
      ∑ᶠ c, (R.contours hb c).index (leftDualFace (successor ω e)) := by
    rw [(R.shift hk).contour_sum_decompose hb' _ hfiniteShift,
      R.contour_sum_decompose hb _ hfiniteNext, hswap.1, hswap.2]
  unfold retentionSignBit at hcommon ⊢
  rw [hsum]
  exact hcommon

end CutRetentions
/-- Translating the particle frame preserves the actual occurrence-pair
crossings of a retained set of times. -/
theorem retainedCrossing_translate (ω : Config) (e : Dart) (v : Vertex)
    (kept : Set ℤ) (z : ℤ × ℤ) :
    RetainedCrossing (translateConfig v ω) e kept z ↔
      RetainedCrossing ω (e.translate v) kept z := by
  have h (i : ℤ) : (orbit (translateConfig v ω) e i).tail + v =
      (orbit ω (e.translate v) i).tail := congrArg Dart.tail (orbit_translate_commute ω e v i)
  have heq : (orbit (translateConfig v ω) e z.1).tail =
      (orbit (translateConfig v ω) e z.2).tail ↔
      (orbit ω (e.translate v) z.1).tail = (orbit ω (e.translate v) z.2).tail := by
    rw [← h, ← h, add_right_cancel_iff]
  unfold RetainedCrossing
  rw [heq]
  change (_ ∧ _ ∧ ω ((orbit (translateConfig v ω) e z.1).tail+v) = _ ∧ _) ↔ _
  rw [h]

/-- For the actual retained occurrence-pair correction, a unit
translation of the cut and its contour family negates the sign. -/
theorem physical_crossing_signBit_unit_translate {ι : Type*} (trail : ι → ClosedBondTrail)
    (ω : Config) (e : Dart) (u : Direction) (kept : Set ℤ) :
    retentionSignBit (fun c => (trail c).translate u.step) (e.translate u.step)
      (∑ᶠ z, cutCrossingBit (RetainedCrossing ω (e.translate u.step) kept) 0 z) =
    retentionSignBit trail e
      (∑ᶠ z, cutCrossingBit (RetainedCrossing (translateConfig u.step ω) e kept) 0 z) + 1 := by
  have h : RetainedCrossing ω (e.translate u.step) kept =
      RetainedCrossing (translateConfig u.step ω) e kept :=
    funext fun z => propext (retainedCrossing_translate ω e u.step kept z).symm
  rw [h,retentionSignBit_unit_translate]

end Lorentz.Geometry
