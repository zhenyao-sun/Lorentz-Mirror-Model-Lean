import LorentzMirror.Homogenization.GridRootCoupling

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

variable {b d : ℕ} [NeZero b]

abbrev GridDigits (b d : ℕ) := Fin d × ℕ → Fin b

private theorem pow_base_pos (n : ℕ) : 0 < (b : ℤ)^n :=
  pow_pos (by exact_mod_cast (NeZero.pos b)) n

private def residue (z : GridDigits b d) (n : ℕ) (j : Fin d) : ℤ :=
  (digitAmbientRoot (fun j k => z (j,k)) n j).val

private theorem residue_lt (z : GridDigits b d) (n : ℕ) (j : Fin d) :
    residue z n j < (b : ℤ)^n := by
  unfold residue
  exact_mod_cast (digitAmbientRoot (fun j k => z (j,k)) n j).isLt

private theorem residue_mod (z : GridDigits b d) {m n : ℕ} (h : m ≤ n) (j : Fin d) :
    residue z n j % (b : ℤ)^m = residue z m j := by
  unfold residue
  exact_mod_cast digitAmbientRoot_mod (fun j k => z (j,k)) h j

private def shiftedResidue (q : Site d) (z : GridDigits b d) (n : ℕ) (j : Fin d) : ℤ :=
  (residue z n j + q j) % (b : ℤ)^n

private theorem shiftedResidue_nonneg (q : Site d) (z : GridDigits b d) (n : ℕ) (j : Fin d) :
    0 ≤ shiftedResidue q z n j := Int.emod_nonneg _ (pow_base_pos (b := b) n).ne'

private theorem shiftedResidue_lt (q : Site d) (z : GridDigits b d) (n : ℕ) (j : Fin d) :
    shiftedResidue q z n j < (b : ℤ)^n := Int.emod_lt_of_pos _ (pow_base_pos (b := b) n)

private theorem shiftedResidue_mod (q : Site d) (z : GridDigits b d)
    {m n : ℕ} (h : m ≤ n) (j : Fin d) :
    shiftedResidue q z n j % (b : ℤ)^m = shiftedResidue q z m j := by
  unfold shiftedResidue
  rw [Int.emod_emod_of_dvd _ (pow_dvd_pow _ h),
    Int.add_emod (residue z n j), residue_mod z h j]
  have hbase : residue z m j % (b : ℤ)^m = residue z m j := residue_mod z le_rfl j
  simpa only [hbase] using (Int.add_emod (residue z m j) (q j) ((b : ℤ)^m)).symm

private theorem shiftedDigit_range (q : Site d) (z : GridDigits b d) (n : ℕ) (j : Fin d) :
    (shiftedResidue q z (n+1) j / (b : ℤ)^n).toNat < b := by
  have h0 := Int.ediv_nonneg (shiftedResidue_nonneg q z (n+1) j)
    (by positivity : 0 ≤ (b : ℤ)^n)
  have hlt : shiftedResidue q z (n+1) j / (b : ℤ)^n < b :=
    (Int.ediv_lt_iff_lt_mul (pow_base_pos (b := b) n)).mpr
      (by simpa only [pow_succ'] using shiftedResidue_lt q z (n+1) j)
  exact_mod_cast (show ((shiftedResidue q z (n+1) j / (b : ℤ)^n).toNat : ℤ) < (b : ℤ) by
    simpa only [Int.toNat_of_nonneg h0] using hlt)

/-- Recenter the original common hierarchy by a translation through
whole elementary cells. Every base-(b) prefix is updated by its
own modular addition, including carries into higher levels. -/
def translateGridDigits (q : Site d) (z : GridDigits b d) : GridDigits b d :=
  fun (j,n) => ⟨(shiftedResidue q z (n+1) j / (b : ℤ)^n).toNat,shiftedDigit_range q z n j⟩

private theorem residue_translateGridDigits (q : Site d) (z : GridDigits b d)
    (n : ℕ) (j : Fin d) :
    residue (translateGridDigits q z) n j = shiftedResidue q z n j := by
  induction n with
  | zero =>
    simp [residue,shiftedResidue,digitAmbientRoot,gridDigitEquiv]
  | succ n ih =>
    have h0 := Int.ediv_nonneg (shiftedResidue_nonneg q z (n+1) j)
      (by positivity : 0 ≤ (b : ℤ)^n)
    unfold residue
    rw [digitAmbientRoot_succ]
    push_cast
    change residue (translateGridDigits q z) n j +
      (b : ℤ)^n * ((shiftedResidue q z (n+1) j / (b : ℤ)^n).toNat : ℤ) = _
    rw [ih,Int.toNat_of_nonneg h0,← shiftedResidue_mod q z (Nat.le_succ n) j]
    exact (congrArg (fun t => shiftedResidue q z (n+1) j % (b : ℤ)^n + t) (mul_comm _ _)).trans
      (Int.emod_add_ediv_mul _ _)

/-- The translated root is the original ambient root plus the
cell offset, reduced at the chosen height. -/
theorem digitAmbientRoot_translateGridDigits (q : Site d) (z : GridDigits b d)
    (n : ℕ) (j : Fin d) :
    ((digitAmbientRoot (fun j k => translateGridDigits q z (j,k)) n j).val : ℤ) =
      (((digitAmbientRoot (fun j k => z (j,k)) n j).val : ℤ) + q j) % (b : ℤ)^n :=
  residue_translateGridDigits q z n j

theorem measurable_translateGridDigits (q : Site d) :
    Measurable (translateGridDigits (b := b) q) := by
  apply measurable_pi_iff.mpr
  intro jk
  let read (c : AmbientCell d (b^(jk.2+1))) : Fin b :=
    ⟨((((c jk.1).val : ℤ) + q jk.1) % (b : ℤ)^(jk.2+1) / (b : ℤ)^jk.2).toNat, by
      have hnon := Int.ediv_nonneg (Int.emod_nonneg (((c jk.1).val : ℤ) + q jk.1)
        (pow_base_pos (b := b) (jk.2+1)).ne') (by positivity : (0 : ℤ) ≤ (b : ℤ)^jk.2)
      have hlt : (((c jk.1).val : ℤ) + q jk.1) % (b : ℤ)^(jk.2+1) / (b : ℤ)^jk.2 < b :=
        (Int.ediv_lt_iff_lt_mul (pow_base_pos (b := b) jk.2)).mpr (by
          rw [← pow_succ']
          exact Int.emod_lt_of_pos _ (pow_base_pos (b := b) (jk.2+1)))
      exact_mod_cast (show (((((c jk.1).val : ℤ) + q jk.1) % (b : ℤ)^(jk.2+1) /
        (b : ℤ)^jk.2).toNat : ℤ) < (b : ℤ) by simpa only [Int.toNat_of_nonneg hnon] using hlt)⟩
  exact (measurable_of_countable read).comp (measurable_digitAmbientRoot (jk.2+1))

/-- Translation of the actual hierarchy ancestor's relative corner,
with the same cells in the two coordinate frames. -/
theorem digitAncestorCorner_translateGridDigits (q x : Site d) (z : GridDigits b d)
    (m : ℕ) :
    q + digitAncestorCorner (fun j k => translateGridDigits q z (j,k)) m m x =
      digitAncestorCorner (fun j k => z (j,k)) m m (q+x) := by
  funext j
  simp only [Pi.add_apply,digitAncestorCorner,digitAmbientRoot_translateGridDigits]
  push_cast
  have h : (x j + (residue z m j + q j) % (b : ℤ)^m) % (b : ℤ)^m =
      (q j + x j + residue z m j) % (b : ℤ)^m := by
    rw [Int.add_emod,Int.emod_emod,← Int.add_emod]
    congr 1
    ring
  change q j + (x j - _) = _
  rw [show x j + (((digitAmbientRoot (fun j k => z (j,k)) m j).val : ℤ) + q j) %
    (b : ℤ)^m = x j + (residue z m j + q j) % (b : ℤ)^m from rfl,h]
  change q j + (x j - _)= q j + x j - (q j + x j + residue z m j) % (b : ℤ)^m
  ring

def translateAmbientResidue (q : Site d) (n : ℕ)
    (c : AmbientCell d (b^n)) : AmbientCell d (b^n) :=
  fun j => ⟨((((c j).val : ℤ) + q j) % (b : ℤ)^n).toNat, by
    have hp := pow_base_pos (b := b) n
    apply (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr
    push_cast
    exact Int.emod_lt_of_pos _ hp⟩

theorem translateAmbientResidue_apply (q : Site d) (n : ℕ)
    (c : AmbientCell d (b^n)) (j : Fin d) :
    ((translateAmbientResidue q n c j).val : ℤ) =
      (((c j).val : ℤ) + q j) % (b : ℤ)^n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_base_pos (b := b) n).ne')

theorem ambientRoot_translate_eq (q : Site d) (z : GridDigits b d) (n : ℕ) :
    digitAmbientRoot (fun j k => translateGridDigits q z (j,k)) n =
      translateAmbientResidue q n (digitAmbientRoot (fun j k => z (j,k)) n) := by
  funext j
  apply Fin.ext
  exact_mod_cast ((digitAmbientRoot_translateGridDigits q z n j).trans
    (translateAmbientResidue_apply q n _ j).symm)

theorem translateAmbientResidue_injective (q : Site d) (n : ℕ) :
    Function.Injective (translateAmbientResidue (b := b) q n) := by
  intro c c' h
  funext j
  have he := congrArg (fun z : AmbientCell d (b^n) => ((z j).val : ℤ)) h
  simp only [translateAmbientResidue_apply] at he
  have hm : ((c j).val : ℤ) ≡ ((c' j).val : ℤ) [ZMOD (b : ℤ)^n] :=
    Int.ModEq.add_right_cancel' (q j) he
  have hc : ((c j).val : ℤ) < (b : ℤ)^n := by exact_mod_cast (c j).isLt
  have hc' : ((c' j).val : ℤ) < (b : ℤ)^n := by exact_mod_cast (c' j).isLt
  have heq := hm.eq
  rw [Int.emod_eq_of_lt (by positivity) hc,Int.emod_eq_of_lt (by positivity) hc'] at heq
  exact Fin.ext (by exact_mod_cast heq)

private theorem ambientRoot_atom_eq_digits {n : ℕ} {z w : GridDigits b d}
    (h : digitAmbientRoot (fun j k => z (j,k)) n = digitAmbientRoot (fun j k => w (j,k)) n)
    (j : Fin d) (k : ℕ) (hk : k < n) : z (j,k) = w (j,k) :=
  (gridDigitPrefix_eq_iff _ _ n).mp ((gridDigitEquiv b n).injective (congrFun h j)) k hk

private theorem ambientRoot_map_translate (q : Site d) (n : ℕ) :
    ((gridDigitLaw b d).map (translateGridDigits (b := b) q)).map
      (fun z => digitAmbientRoot (fun j k => z (j,k)) n) =
    (gridDigitLaw b d).map (fun z => digitAmbientRoot (fun j k => z (j,k)) n) := by
  rw [Measure.map_map (measurable_digitAmbientRoot _) (measurable_translateGridDigits _)]
  apply Measure.ext_of_singleton
  intro c
  have hS := (Finite.injective_iff_surjective (f := translateAmbientResidue (b := b) q n)).mp
    (translateAmbientResidue_injective q n)
  obtain ⟨c',rfl⟩ := hS c
  rw [Measure.map_apply ((measurable_digitAmbientRoot _).comp (measurable_translateGridDigits _))
    (measurableSet_singleton _),
    Measure.map_apply (measurable_digitAmbientRoot _) (measurableSet_singleton _)]
  have hpre : (fun z : GridDigits b d =>
      digitAmbientRoot (fun j k => translateGridDigits q z (j,k)) n) ⁻¹'
      {translateAmbientResidue q n c'} =
      {z | digitAmbientRoot (fun j k => z (j,k)) n = c'} := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,mem_setOf_eq,ambientRoot_translate_eq,
      (translateAmbientResidue_injective q n).eq_iff]
  simp only [Function.comp_def] at ⊢
  rw [hpre]
  exact (digitAmbientRoot_atom n c').trans (digitAmbientRoot_atom n _).symm

/-- Translation by any whole-cell offset preserves the actual
compatible hierarchy law, on all digits jointly. -/
theorem translateGridDigits_preserves (q : Site d) :
    MeasurePreserving (translateGridDigits (b := b) q) (gridDigitLaw b d) (gridDigitLaw b d) := by
  refine ⟨measurable_translateGridDigits q,?_⟩
  let μ := gridDigitLaw b d
  let ν := μ.map (translateGridDigits (b := b) q)
  change ν = μ
  apply Measure.eq_infinitePi
  intro s t ht
  let n := s.sup Prod.snd + 1
  let root (z : GridDigits b d) := digitAmbientRoot (fun j k => z (j,k)) n
  let A := (s : Set (Fin d × ℕ)).pi t
  let E := root '' A
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hroot : Measurable root := measurable_digitAmbientRoot n
  have he : root ⁻¹' E = A := by
    ext z
    constructor
    · rintro ⟨y,hy,hroot⟩
      intro jk hjk
      have hlt : jk.2 < n := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hjk)
      rw [← ambientRoot_atom_eq_digits hroot jk.1 jk.2 hlt]
      exact hy jk hjk
    · exact fun hz => ⟨z,hz,rfl⟩
  change ν A = _
  rw [← he,← Measure.map_apply hroot hE,ambientRoot_map_translate,
    Measure.map_apply hroot hE,he]
  exact Measure.infinitePi_pi _ (fun i _ => ht i)

/-- Every finite ambient chart in which the shifted physical
origin lies re-centers exactly, with no modular wrap at that height. -/
theorem digitRootBox_translateGridDigits {B : ℕ} [NeZero B]
    (q : Site d) (z : GridDigits b d) (n : ℕ)
    (hx : (fun j => (B : ℤ)*q j) ∈ digitRootBox B (fun j k => z (j,k)) n) :
    digitRootBox B (fun j k => translateGridDigits q z (j,k)) n =
      rebaseBox (digitRootBox B (fun j k => z (j,k)) n) (fun j => (B : ℤ)*q j) := by
  have hB : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
  have he (j : Fin d) : residue (translateGridDigits q z) n j = residue z n j + q j := by
    rw [residue_translateGridDigits]
    have hh := (mem_digitRootBox B _ n _).mp hx j
    change -(B : ℤ) * residue z n j ≤ (B : ℤ)*q j ∧
      (B : ℤ)*q j < (B : ℤ) * ((b^n : ℕ) - residue z n j) at hh
    push_cast at hh
    apply Int.emod_eq_of_lt
    · apply le_of_mul_le_mul_left _ hB
      linarith [hh.1]
    · apply lt_of_mul_lt_mul_left _ hB.le
      linarith [hh.2]
  ext y
  rw [mem_rebaseBox,mem_digitRootBox,mem_digitRootBox]
  apply forall_congr'
  intro j
  change (-(B : ℤ) * residue (translateGridDigits q z) n j ≤ y j ∧
      y j < (B : ℤ) * ((b^n : ℕ) - residue (translateGridDigits q z) n j)) ↔
    (-(B : ℤ) * residue z n j ≤ (B : ℤ)*q j + y j ∧
      (B : ℤ)*q j + y j < (B : ℤ) * ((b^n : ℕ) - residue z n j))
  rw [he]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]


/-- The physical origins of the two ambient charts differ by the
requested cell displacement when the new origin lies in the box. -/
theorem ambientCellCorner_translateGridDigits {B : ℕ} [NeZero B]
    (q : Site d) (z : GridDigits b d) (n : ℕ)
    (hx : (fun j => (B : ℤ)*q j) ∈ digitRootBox B (fun j k => z (j,k)) n) :
    ambientCellCorner B (digitAmbientRoot (fun j k => translateGridDigits q z (j,k)) n) =
      ambientCellCorner B (digitAmbientRoot (fun j k => z (j,k)) n) +
        (fun j => (B : ℤ)*q j) := by
  have hB : 0 < (B : ℤ) := by exact_mod_cast NeZero.pos B
  funext j
  have hh := (mem_digitRootBox B _ n _).mp hx j
  change -(B : ℤ) * residue z n j ≤ (B : ℤ)*q j ∧
    (B : ℤ)*q j < (B : ℤ) * ((b^n : ℕ) - residue z n j) at hh
  push_cast at hh
  have he : residue (translateGridDigits q z) n j = residue z n j + q j := by
    rw [residue_translateGridDigits]
    apply Int.emod_eq_of_lt
    · apply le_of_mul_le_mul_left _ hB
      linarith [hh.1]
    · apply lt_of_mul_lt_mul_left _ hB.le
      linarith [hh.2]
  simp only [ambientCellCorner,Pi.add_apply]
  change (B : ℤ) * residue (translateGridDigits q z) n j - _ =
    ((B : ℤ) * residue z n j - _) + (B : ℤ) * q j
  rw [he]
  ring

theorem translateGridDigits_add (q r : Site d) (z : GridDigits b d) :
    translateGridDigits q (translateGridDigits r z) = translateGridDigits (r+q) z := by
  funext jk
  have h (n : ℕ) : digitAmbientRoot (fun j k => translateGridDigits q (translateGridDigits r z) (j,k)) n =
      digitAmbientRoot (fun j k => translateGridDigits (r+q) z (j,k)) n := by
    funext j
    apply Fin.ext
    have he : residue (translateGridDigits q (translateGridDigits r z)) n j =
        residue (translateGridDigits (r+q) z) n j := by
      rw [residue_translateGridDigits,residue_translateGridDigits]
      unfold shiftedResidue
      rw [residue_translateGridDigits]
      unfold shiftedResidue
      simp only [Pi.add_apply]
      rw [Int.add_emod,Int.emod_emod,← Int.add_emod,add_assoc]
    unfold residue at he
    exact_mod_cast he
  exact ambientRoot_atom_eq_digits (h (jk.2+1)) jk.1 jk.2 (Nat.lt_succ_self _)

@[simp] theorem translateGridDigits_zero (z : GridDigits b d) :
    translateGridDigits 0 z = z := by
  funext jk
  have h (n : ℕ) : digitAmbientRoot (fun j k => translateGridDigits 0 z (j,k)) n =
      digitAmbientRoot (fun j k => z (j,k)) n := by
    funext j
    apply Fin.ext
    have he : residue (translateGridDigits 0 z) n j = residue z n j := by
      rw [residue_translateGridDigits]
      simp only [shiftedResidue,Pi.zero_apply,add_zero]
      exact residue_mod z le_rfl j
    unfold residue at he
    exact_mod_cast he
  exact ambientRoot_atom_eq_digits (h (jk.2+1)) jk.1 jk.2 (Nat.lt_succ_self _)

end LorentzMirror.Homogenization
