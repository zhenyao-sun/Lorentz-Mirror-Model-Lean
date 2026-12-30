import LorentzMirror.Moments.FirstReturn

namespace LorentzMirror.Homogenization

open Function LorentzMirror.Moments

variable {P : Type*} [Finite P] {C F : Alternating P}

/-- At a compressed stop the exposed turn fixes the arriving dart. Between
stops, compressed and full crossings follow precisely the same darts. -/
theorem compressed_iterate_lt (hcross : C.cross = F.cross)
    (hturn : ∀ z, C.turn z ≠ z → C.turn z = F.turn z)
    (e : C.Stop) (j : ℕ) (hj : j < C.length e) :
    C.step^[j] e.val = F.step^[j] e.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstop := C.not_stop_of_lt_length e (Nat.succ_pos j) hj
    rw [iterate_succ_apply'] at hstop
    rw [iterate_succ_apply' C.step, iterate_succ_apply' F.step]
    have hn : C.turn (C.cross (C.step^[j] e.val)) ≠ C.cross (C.step^[j] e.val) := by
      intro he
      apply hstop
      change C.turn (C.turn (C.cross _)) = C.turn (C.cross _)
      rw [C.turn_involutive, he]
    change C.turn (C.cross (C.step^[j] e.val)) = F.turn (F.cross (F.step^[j] e.val))
    rw [hturn _ hn, hcross, ih (by omega)]

/-- The last crossing of a compressed jump is followed by the true turn
when continuing on the full physical trajectory. -/
theorem full_iterate_at_compressed_end (hcross : C.cross = F.cross)
    (hturn : ∀ z, C.turn z ≠ z → C.turn z = F.turn z)
    (e : C.Stop) :
    F.step^[C.length e] e.val = F.turn (C.opposite e).val := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (C.length_pos e).ne'
  have hjlt : j < C.length e := by omega
  have hf : (C.opposite e).val = C.cross (C.step^[j] e.val) := by
    apply C.turn_involutive.injective
    rw [(C.opposite e).property]
    change C.step^[C.length e] e.val = C.step (C.step^[j] e.val)
    rw [hj, iterate_succ_apply']
  rw [hj, iterate_succ_apply', hf, hcross, compressed_iterate_lt hcross hturn e j hjlt]
  rfl

/-- On a full path, an internal compressed jump advances the physical
departure index by its positive length and stays in the same path. -/
theorem compressed_continue_in_full_path (hcross : C.cross = F.cross)
    (hturn : ∀ z, C.turn z ≠ z → C.turn z = F.turn z)
    (e : C.Stop) (p : F.Stop) {i : ℕ} (hi : i < F.length p)
    (hindex : F.step^[i] p.val = e.val)
    (hhead : F.turn (C.opposite e).val ≠ (C.opposite e).val) :
    i + C.length e < F.length p ∧
      F.step^[i + C.length e] p.val = F.turn (C.opposite e).val := by
  have hlast : F.step^[i + C.length e] p.val = F.turn (C.opposite e).val := by
    rw [Nat.add_comm, iterate_add_apply, hindex]
    exact full_iterate_at_compressed_end hcross hturn e
  refine ⟨?_, hlast⟩
  by_contra! hle
  let k := F.length p - i
  have hk : 0 < k := by dsimp [k]; omega
  have hksum : k + i = F.length p := by dsimp [k]; omega
  rcases eq_or_lt_of_le hle with he | he
  · have hf : F.turn (C.opposite e).val = (F.opposite p).val := by
      rw [← hlast, ← he]
      rfl
    have hs := (F.opposite p).property
    rw [← hf, F.turn_involutive] at hs
    exact hhead hs.symm
  · have hklt : k < C.length e := by dsimp [k]; omega
    have hstep : C.step^[k] e.val = (F.opposite p).val := by
      rw [compressed_iterate_lt hcross hturn e k hklt, ← hindex, ← iterate_add_apply, hksum]
      rfl
    have hn := C.not_stop_of_lt_length e hk hklt
    rw [hstep] at hn
    exact hn (by rw [hturn _ hn, (F.opposite p).property])

/-- Physical times strictly before the next full terminal hit are unique. -/
theorem full_path_time_injective (p : F.Stop) {i j : ℕ}
    (hi : i < F.length p) (hj : j < F.length p)
    (h : F.step^[i] p.val = F.step^[j] p.val) : i = j := by
  have noLater {k l : ℕ} (hkl : k < l) (hl : l < F.length p)
      (he : F.step^[k] p.val = F.step^[l] p.val) : False := by
    have hd : F.step^[l - k] p.val = p.val := by
      apply F.step_injective.iterate k
      rw [← iterate_add_apply, show k + (l - k) = l by omega, ← he]
    exact F.not_stop_of_lt_length p (show 0 < l - k by omega)
      (show l - k < F.length p by omega) (by rw [hd, p.property])
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (noLater hlt hj h).elim
  · exact he
  · exact (noLater hgt hi h.symm).elim

end LorentzMirror.Homogenization
