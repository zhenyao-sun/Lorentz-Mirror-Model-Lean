module

public import Lorentz.Rooted
public import Lorentz.ExposureGap

@[expose] public section

namespace Lorentz

open Geometry Surgery Function
open scoped Classical

/-- Integer radius within one lattice spacing of the normalized radius 0.72. -/
def rootedArmRadius (v : ℕ) : ℕ := (18 * 2^v) / 25

theorem rootedArmRadius_normalized (v : ℕ) :
    (18 : ℝ) / 25 - ((2 : ℝ)^v)⁻¹ <
      (rootedArmRadius v : ℝ) / (2 : ℝ)^v ∧
    (rootedArmRadius v : ℝ) / (2 : ℝ)^v ≤ (18 : ℝ) / 25 := by
  have h : 25 * rootedArmRadius v ≤ 18 * 2^v ∧ 18 * 2^v < 25 * (rootedArmRadius v + 1) := by
    unfold rootedArmRadius
    omega
  have hpos : (0 : ℝ) < (2 : ℝ)^v := by positivity
  have h₁ : 25 * (rootedArmRadius v : ℝ) ≤ 18 * (2 : ℝ)^v := by exact_mod_cast h.1
  have h₂ : 18 * (2 : ℝ)^v < 25 * ((rootedArmRadius v : ℝ)+1) := by exact_mod_cast h.2
  constructor
  · apply (lt_div_iff₀ hpos).mpr
    rw [sub_mul, inv_mul_cancel₀ hpos.ne']
    linarith
  · exact (div_le_iff₀ hpos).mpr (by linarith)

private theorem rootedArmRadius_bounds {v : ℕ} (hv : 7 ≤ v) :
    1 < rootedArmRadius v ∧ rootedArmRadius v ≤ 2^v-1 := by
  have h : 128 ≤ (2:ℕ)^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
  unfold rootedArmRadius
  omega

/-- An inward terminal trace reaching the tag crosses the prescribed
integer radius before the tag. The returned vertex is a read (the head
of a pre-tag dart) in the actual stopped trace. -/
theorem exists_preTag_radiusPoint {center : Vertex} {outer r : ℕ} (hr : r ≤ outer)
    {ω : Config} (a : CutStub (square center outer)) (tag : Dart)
    (htag : tag ∈ a.trace ω) (hsmall : supRadius center tag.tail < r) :
    ∃ x ∈ (traceBeforeTag a ω tag).map Dart.head, supRadius center x = r := by
  obtain ⟨pre, post, hsplit, _⟩ := List.eq_append_cons_of_mem htag
  have hpre : ∀ d ∈ pre, d.bond ≠ tag.bond := by
    have hn := a.trace_bond_nodup ω
    rw [hsplit,List.map_append,List.nodup_append] at hn
    intro d hd he
    apply hn.2.2 (Dart.bond d) (List.mem_map_of_mem hd) (Dart.bond tag)
    · simp
    · exact he
  rw [traceBeforeTag_of_split a ω tag tag pre post hsplit rfl hpre]
  let f (n : ℕ) := -supRadius center (((successor ω)^[n] a.dart).tail)
  have htagIter : (successor ω)^[pre.length] a.dart = tag := by
    have h := congrArg (fun l : List Dart => l[pre.length]?) hsplit
    change (a.trace ω)[pre.length]? = (pre ++ tag :: post)[pre.length]? at h
    rw [List.getElem?_eq_getElem (by rw [hsplit]; simp),a.trace_getElem,
      List.getElem?_append_right (by rfl),Nat.sub_self,List.getElem?_cons_zero] at h
    exact Option.some.inj h
  have hhit : ∃ j, -(r : ℤ) ≤ f j := ⟨pre.length,by dsimp [f]; rw [htagIter]; omega⟩
  have hstart : f 0 < -(r : ℤ) := by
    have h := a.tail_outside
    rw [← supRadius_le_iff_mem_square] at h
    have hr' : (r : ℤ) ≤ (outer : ℤ) := by exact_mod_cast hr
    simp only [f,iterate_zero_apply]
    omega
  have hstep (n : ℕ) : f (n+1) ≤ f n + 1 := by
    have h := supRadius_step center (((successor ω)^[n] a.dart).reverse)
    rw [Dart.head_reverse] at h
    change supRadius center ((successor ω)^[n] a.dart).tail ≤
      supRadius center ((successor ω)^[n] a.dart).head + 1 at h
    simp only [f,iterate_succ_apply',successor_tail]
    omega
  let n := firstAtLeast f (-(r : ℤ)) hhit
  have hn := firstAtLeast_exact f (-(r : ℤ)) hhit hstart.le hstep
  have hle : n ≤ pre.length := firstAtLeast_le_of_hit f (-(r : ℤ)) hhit (by
    dsimp [f]
    rw [htagIter]
    omega)
  have hnpos : 0 < n := by
    by_contra! hh
    have hz : firstAtLeast f (-(r : ℤ)) hhit = 0 := by omega
    rw [hz] at hn
    omega
  let j := n-1
  have hj : j < pre.length := by omega
  have hge : pre[j] = (successor ω)^[j] a.dart := by
    have hj' : j < (a.trace ω).length := by rw [hsplit]; simp; omega
    have h := congrArg (fun l : List Dart => l[j]?) hsplit
    change (a.trace ω)[j]? = (pre ++ tag :: post)[j]? at h
    rw [List.getElem?_eq_getElem hj',a.trace_getElem,List.getElem?_append_left hj,
      List.getElem?_eq_getElem hj] at h
    exact (Option.some.inj h).symm
  refine ⟨pre[j].head,List.mem_map_of_mem (List.getElem_mem hj),?_⟩
  rw [hge,← successor_tail,← iterate_succ_apply' (f := successor ω),show j.succ = n by omega]
  change f n = -(r : ℤ) at hn
  dsimp [f] at hn
  omega

/-- The two inward orientations of a tagged terminal path, each with
its reference point at the rounded radius 0.72. -/
structure RootedAnnularArms (v : ℕ) (ω : Config) where
  left : CutStub (square 0 (2^v-1))
  referenceLeft : Vertex
  referenceRight : Vertex
  referenceLeft_mem : referenceLeft ∈ (traceBeforeTag left ω (⟨0,.east⟩ : Dart)).map Dart.head
  referenceRight_mem : referenceRight ∈
    (traceBeforeTag (reverseStub left ω) ω (⟨0,.east⟩ : Dart)).map Dart.head
  left_radius : supRadius 0 referenceLeft = rootedArmRadius v
  right_radius : supRadius 0 referenceRight = rootedArmRadius v
  tag_mem : (⟨0,.east⟩ : Dart) ∈ left.trace ω

noncomputable def RootedAnnularArms.right {v : ℕ} {ω : Config} (A : RootedAnnularArms v ω) :
    CutStub (square 0 (2^v-1)) := reverseStub A.left ω

theorem rootedAnnularArms_nonempty {v : ℕ} (hv : 7 ≤ v) {ω : Config}
    (h : ω ∈ rootedExitEvent v) : Nonempty (RootedAnnularArms v ω) := by
  let tag : Dart := ⟨0,.east⟩
  rw [rootedExitEvent_eq_terminalTagEvent (by omega)] at h
  rw [mem_terminalTagEvent] at h
  obtain ⟨a,d,hd,hbond⟩ := h
  have hReverse {b : CutStub (square 0 (2^v-1))} {e : Dart}
      (he : e ∈ b.trace ω) : e.reverse ∈ (reverseStub b ω).trace ω := by
    rw [reverseStub_trace]
    exact List.mem_map_of_mem (List.mem_reverse.mpr he)
  obtain ⟨left,hleft⟩ : ∃ b : CutStub (square 0 (2^v-1)), tag ∈ b.trace ω := by
    rcases (Dart.bond_eq_iff _ _).mp hbond with he | he
    · have he' : d = tag := he
      exact ⟨a,he' ▸ hd⟩
    · exact ⟨reverseStub a ω,by simpa only [he,Dart.reverse_reverse] using hReverse hd⟩
  have hr := rootedArmRadius_bounds hv
  have hs : supRadius 0 tag.tail < rootedArmRadius v := by
    change supRadius 0 0 < _
    simp only [supRadius_self]
    omega
  have hs' : supRadius 0 tag.reverse.tail < rootedArmRadius v := by
    have hcalc : supRadius 0 tag.reverse.tail = 1 := by decide
    rw [hcalc]
    omega
  obtain ⟨x,hx,hxr⟩ := exists_preTag_radiusPoint hr.2 left tag hleft hs
  obtain ⟨y,hy,hyr⟩ :=
    exists_preTag_radiusPoint hr.2 (reverseStub left ω) tag.reverse (hReverse hleft) hs'
  have htagRev : tag.reverse.bond = tag.bond := Dart.bond_reverse tag
  have heq : traceBeforeTag (reverseStub left ω) ω tag.reverse =
      traceBeforeTag (reverseStub left ω) ω tag := by simp [traceBeforeTag,htagRev]
  rw [heq] at hy
  exact ⟨⟨left,x,y,hx,hy,hxr,hyr,hleft⟩⟩

/-- Horizontal coordinates excluded from the fixed-bond route gap:
the two outer endpoints and the two rounded reference points. -/
noncomputable def RootedAnnularArms.avoid {v : ℕ} {ω : Config} (A : RootedAnnularArms v ω) :
    Fin 4 → ℝ :=
  fun j => ((![A.left.dart.tail.1,A.right.dart.tail.1,A.referenceLeft.1,A.referenceRight.1] j : ℤ) : ℝ) /
    (2 : ℝ)^v

noncomputable def RootedAnnularArms.gap {v : ℕ} {ω : Config} (A : RootedAnnularArms v ω) : Fin 9 :=
  let admissible := Finset.univ.filter fun g : Fin 9 =>
    ∀ i, (1 : ℝ) / 25 ≤ |A.avoid i - Exposure.entranceGapCoordinate g|
  admissible.min' (by
    obtain ⟨g,hg⟩ := Exposure.exists_entranceGap (n := 4) (by decide) A.avoid
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩)

theorem RootedAnnularArms.gap_avoids {v : ℕ} {ω : Config} (A : RootedAnnularArms v ω) :
    ∀ i, (1 : ℝ) / 25 ≤ |A.avoid i - Exposure.entranceGapCoordinate A.gap| :=
by
  let S := Finset.univ.filter fun g : Fin 9 =>
    ∀ i, (1 : ℝ) / 25 ≤ |A.avoid i - Exposure.entranceGapCoordinate g|
  have hS : S.Nonempty := by
    obtain ⟨g,hg⟩ := Exposure.exists_entranceGap (n := 4) (by decide) A.avoid
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩
  have hm : A.gap ∈ S := Finset.min'_mem S hS
  exact (Finset.mem_filter.mp hm).2

theorem RootedAnnularArms.gap_le {v : ℕ} {ω : Config} (A : RootedAnnularArms v ω) (g : Fin 9)
    (h : ∀ i, (1 : ℝ) / 25 ≤ |A.avoid i - Exposure.entranceGapCoordinate g|) :
    A.gap ≤ g :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

end Lorentz
