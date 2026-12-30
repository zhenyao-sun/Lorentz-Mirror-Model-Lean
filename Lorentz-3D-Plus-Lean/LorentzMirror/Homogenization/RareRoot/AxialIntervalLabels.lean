import LorentzMirror.Homogenization.RareRoot.SimplePhysicalRoute

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical Sym2

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Original axial intervals use their increasing coordinate direction
as their name. The endpoints are marked and every intermediate site
is blank. -/
structure OriginalAxialInterval (mark : Site d → Bool) where
  start : Site d
  axis : Fin d
  gap : ℕ
  gap_pos : 0 < gap
  first_mark : mark start = true
  last_mark : mark (start + (gap : ℤ) • Port.displacement (axis,true)) = true
  inner_blank : ∀ n : ℕ, 0 < n → n < gap →
    mark (start + (n : ℤ) • Port.displacement (axis,true)) = false

namespace OriginalAxialInterval

variable {mark : Site d → Bool}

def site (I : OriginalAxialInterval mark) (n : ℕ) : Site d :=
  I.start + (n : ℤ) • Port.displacement (I.axis,true)

def left (I : OriginalAxialInterval mark) : State d := (I.start,I.axis,true)

def right (I : OriginalAxialInterval mark) : State d := (I.site I.gap,I.axis,false)

def ends (I : OriginalAxialInterval mark) : Finset (State d) := {I.left,I.right}

theorem site_zero (I : OriginalAxialInterval mark) : I.site 0 = I.start := by simp [site]

theorem site_succ (I : OriginalAxialInterval mark) (n : ℕ) :
    I.site (n+1) = I.site n + Port.displacement (I.axis,true) := by
  simp [site,Nat.cast_add,add_smul,add_assoc]

theorem site_from_right (I : OriginalAxialInterval mark) {n : ℕ} (hn : n ≤ I.gap) :
    I.site (I.gap-n) = I.site I.gap + (n : ℤ) • Port.displacement (I.axis,false) := by
  rw [site, Nat.cast_sub hn, sub_smul]
  have hflip : Port.displacement (I.axis,false) = -Port.displacement (I.axis,true) :=
    Port.displacement_opposite (I.axis,true)
  rw [hflip, smul_neg, sub_eq_add_neg, ← add_assoc]
  rfl

theorem eq_of_start_axis_gap {I J : OriginalAxialInterval mark}
    (hs : I.start = J.start) (ha : I.axis = J.axis) (hg : I.gap = J.gap) : I = J := by
  cases I
  cases J
  cases hs
  cases ha
  cases hg
  rfl

theorem left_injective : Function.Injective (left (mark := mark)) := by
  intro I J h
  have hs : I.start = J.start := congrArg Prod.fst h
  have ha : I.axis = J.axis := congrArg (fun a : State d => a.2.1) h
  have hsite (n : ℕ) : I.site n = J.site n := by simp [site,hs,ha]
  apply eq_of_start_axis_gap hs ha
  rcases lt_trichotomy I.gap J.gap with hlt | heq | hgt
  · have hblank := J.inner_blank I.gap I.gap_pos hlt
    have hm : mark (I.site I.gap) = true := I.last_mark
    rw [hsite] at hm
    exact Bool.noConfusion (hblank.symm.trans hm)
  · exact heq
  · have hblank := I.inner_blank J.gap J.gap_pos hgt
    have hm : mark (J.site J.gap) = true := J.last_mark
    rw [← hsite] at hm
    exact Bool.noConfusion (hblank.symm.trans hm)

theorem right_injective : Function.Injective (right (mark := mark)) := by
  intro I J h
  have hs : I.site I.gap = J.site J.gap := congrArg Prod.fst h
  have ha : I.axis = J.axis := congrArg (fun a : State d => a.2.1) h
  have hsite (n : ℕ) (hi : n ≤ I.gap) (hj : n ≤ J.gap) :
      I.site (I.gap-n) = J.site (J.gap-n) := by
    rw [I.site_from_right hi,J.site_from_right hj,hs,ha]
  have hg : I.gap = J.gap := by
    rcases lt_trichotomy I.gap J.gap with hlt | heq | hgt
    · have hm : mark (I.site (I.gap-I.gap)) = true := by
        simpa [site_zero] using I.first_mark
      rw [hsite I.gap le_rfl hlt.le] at hm
      exact Bool.noConfusion ((J.inner_blank _ (by omega) (by have := I.gap_pos; omega)).symm.trans hm)
    · exact heq
    · have hm : mark (J.site (J.gap-J.gap)) = true := by
        simpa [site_zero] using J.first_mark
      rw [← hsite J.gap hgt.le le_rfl] at hm
      exact Bool.noConfusion ((I.inner_blank _ (by omega) (by have := J.gap_pos; omega)).symm.trans hm)
  have he := hsite I.gap le_rfl hg.le
  rw [Nat.sub_self,show J.gap-I.gap = 0 by omega,site_zero,site_zero] at he
  exact eq_of_start_axis_gap he ha hg

theorem left_ne_right (I J : OriginalAxialInterval mark) : I.left ≠ J.right := by
  intro h
  have he := congrArg (fun a : State d => a.2.2) h
  cases he

/-- A signed physical port belongs to at most one original blank
axial interval, at either end. -/
theorem eq_of_mem_ends {I J : OriginalAxialInterval mark} {a : State d}
    (hi : a ∈ I.ends) (hj : a ∈ J.ends) : I = J := by
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact left_injective (hi.symm.trans hj)
  · exact (left_ne_right I J (hi.symm.trans hj)).elim
  · exact (left_ne_right J I (hj.symm.trans hi)).elim
  · exact right_injective (hi.symm.trans hj)

end OriginalAxialInterval

end LorentzMirror.Homogenization
