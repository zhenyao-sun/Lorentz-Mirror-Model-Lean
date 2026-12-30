module

public import Lorentz.RootedRouteInnerCut
public import Lorentz.RootedClippedCount

@[expose] public section

namespace Lorentz.Geometry

open Function Surgery
open scoped Classical

private theorem rootedUTube_top_stems {g X Y : ℝ} (h : rootedUTube g X Y)
    (hy : 63/100 < Y) :
    |X-(g-1/50)| ≤ 1/5000 ∨ |X-(g+1/50)| ≤ 1/5000 := by
  rcases h with ⟨hX,_,_⟩ | ⟨hY,_,_⟩ | ⟨_,hY⟩ | ⟨hY,_⟩ | ⟨_,hY⟩ | ⟨hY,_,_⟩ | ⟨hX,_,_⟩
  · exact Or.inl hX
  · linarith [(abs_le.mp hY).2]
  · linarith [(abs_le.mp hY).2]
  · linarith [(abs_le.mp hY).2]
  · linarith [(abs_le.mp hY).2]
  · linarith [(abs_le.mp hY).2]
  · exact Or.inr hX

private theorem midpoint_tail_distance (d : Dart) :
    |(d.point (1/2)).1-(d.tail.1 : ℝ)| ≤ 1/2 ∧
    |(d.point (1/2)).2-(d.tail.2 : ℝ)| ≤ 1/2 := by
  have hm : d.reverse.point (1/2) = d.point (1/2) := by
    simpa only [show (1-(1/2):ℝ) = 1/2 by norm_num] using Dart.point_reverse d (1/2)
  simpa only [hm,Dart.head_reverse] using midpoint_head_distance d.reverse

private theorem rooted_of_midpoint_in_core {N : ℕ} (hN : 512 ≤ N) {d : Dart}
    (hx : |(d.point (1/2)).1/(N:ℝ)| ≤ 63/100)
    (hy : |(d.point (1/2)).2/(N:ℝ)| ≤ 63/100) :
    d.tail ∈ square 0 (N-1) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx hy
  have hh := midpoint_tail_distance d
  have hb₁ := abs_sub_le (d.tail.1 : ℝ) ((d.point (1/2)).1) 0
  have hb₂ := abs_sub_le (d.tail.2 : ℝ) ((d.point (1/2)).2) 0
  simp only [sub_zero] at hb₁ hb₂
  rw [abs_sub_comm (d.tail.1 : ℝ) ((d.point (1/2)).1)] at hb₁
  rw [abs_sub_comm (d.tail.2 : ℝ) ((d.point (1/2)).2)] at hb₂
  have hr : (512:ℝ) ≤ N := by exact_mod_cast hN
  have ht₁ : |(d.tail.1 : ℝ)| ≤ (N : ℝ)-1 := by linarith [hh.1]
  have ht₂ : |(d.tail.2 : ℝ)| ≤ (N : ℝ)-1 := by linarith [hh.2]
  have h₁ : |d.tail.1| ≤ ((N-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    exact_mod_cast ht₁
  have h₂ : |d.tail.2| ≤ ((N-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    exact_mod_cast ht₂
  obtain ⟨hxl,hxu⟩ := abs_le.mp h₁
  obtain ⟨hyl,hyu⟩ := abs_le.mp h₂
  exact (mem_square _ _ _).mpr ⟨by simpa using hxl,by simpa using hxu,
    by simpa using hyl,by simpa using hyu⟩

private theorem outside_inward_dart_lies_top {N : ℕ} (hN : 512 ≤ N) {a : CutStub (square 0 (N-1))}
    {g : Fin 9} (hTube : rootedUTube (Exposure.entranceGapCoordinate g)
      ((a.dart.point (1/2)).1/((N:ℝ)+1/2)) ((a.dart.point (1/2)).2/((N:ℝ)+1/2))) :
    a.dart.tail.2 = (N:ℤ) ∧ (a.dart.point (1/2)).1 = a.dart.tail.1 ∧
      (a.dart.point (1/2)).2 = (N:ℝ)-1/2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr : (512:ℝ) ≤ N := by exact_mod_cast hN
  have ht := rootedUTube_near_radius (gap_abs_le g) hr (by norm_num) hTube
  obtain ⟨hx,hy⟩ := rootedTube_extent (gap_abs_le g) ht
  have hY : (N:ℝ)-1 < (a.dart.tail.2 : ℝ) := by
    by_contra! hb
    have hh := midpoint_tail_distance a.dart
    have hy' := (le_div_iff₀ hp).mp hy
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
    -- The upper part may still be inside. Use the actual integral endpoint.
    have hx' := abs_sub_le (a.dart.tail.1 : ℝ) ((a.dart.point (1/2)).1) 0
    simp only [sub_zero] at hx'
    rw [abs_sub_comm (a.dart.tail.1 : ℝ) ((a.dart.point (1/2)).1)] at hx'
    have hxBound : |(a.dart.tail.1 : ℝ)| ≤ (N:ℝ)-1 := by linarith [hh.1]
    have hyBound : |(a.dart.tail.2 : ℝ)| ≤ (N:ℝ)-1 := by
      apply abs_le.mpr
      refine ⟨?_,hb⟩
      linarith [(abs_le.mp hh.2).2]
    have hxn : |a.dart.tail.1| ≤ ((N-1:ℕ):ℤ) := by
      rw [Nat.cast_sub (by omega)]
      exact_mod_cast hxBound
    have hyn : |a.dart.tail.2| ≤ ((N-1:ℕ):ℤ) := by
      rw [Nat.cast_sub (by omega)]
      exact_mod_cast hyBound
    exact a.tail_outside ((mem_square _ _ _).mpr
      ⟨by simpa using (abs_le.mp hxn).1,by simpa using (abs_le.mp hxn).2,
       by simpa using (abs_le.mp hyn).1,by simpa using (abs_le.mp hyn).2⟩)
  have hInside := (mem_square 0 a.dart.head (N-1)).mp a.head_inside |>.2.2.2
  simp only [Prod.snd_zero,zero_add,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at hInside
  have hyInt : (N:ℤ)-1 < a.dart.tail.2 := by exact_mod_cast hY
  have hdir : a.dart.direction = .south := by
    have hd : a.dart.head.2 = a.dart.tail.2 + a.dart.direction.step.2 := by rfl
    cases hD : a.dart.direction <;> simp only [hD,Direction.step,add_zero] at hd
    all_goals first | rfl | omega
  have hstep : a.dart.head.2 = a.dart.tail.2-1 := by simp [Dart.head,hdir,Direction.step,sub_eq_add_neg]
  have hyEq : a.dart.tail.2 = (N:ℤ) := by omega
  have hX := Axis.coord_dart_point .horizontal a.dart (1/2)
  have hY' := Axis.coord_dart_point .vertical a.dart (1/2)
  have hxEq : a.dart.head.1 = a.dart.tail.1 := by simp [Dart.head,hdir,Direction.step]
  simp only [Axis.coord,Vertex.toPoint,hxEq] at hX
  simp only [Axis.coord,Vertex.toPoint,hstep,hyEq] at hY'
  push_cast at hY'
  exact ⟨hyEq,by linarith,by linarith⟩

private theorem tube_window_abs {g x : ℝ} {left : Bool} (hg : |g| ≤ 2/5)
    (hx : |x-(g + if left then -(1/50) else 1/50)| ≤ 1/5000) : |x| ≤ 1 := by
  have ht := abs_sub_le x (g + if left then -(1/50) else 1/50) 0
  simp only [sub_zero] at ht
  have hb := abs_add_le g (if left then -(1/50) else 1/50)
  have hc : |(if left then -(1/50) else 1/50 : ℝ)| = 1/50 := by cases left <;> norm_num
  rw [hc] at hb
  linarith

private theorem outer_shell_window_rounding {N : ℕ} (hN : 512 ≤ N) {g : Fin 9}
    (j : ℤ) (hJ : (j:ℝ) ≤ Exposure.entranceGapCoordinate g*N)
    (hJ' : Exposure.entranceGapCoordinate g*N < (j:ℝ)+1)
    (a : CutStub (square 0 (N-1))) (left : Bool)
    (hside : if left then a.dart.tail.1 ≤ j else j < a.dart.tail.1)
    (hTube : rootedUTube (Exposure.entranceGapCoordinate g)
      ((a.dart.point (1/2)).1/((N:ℝ)+1/2)) ((a.dart.point (1/2)).2/((N:ℝ)+1/2))) :
    a.dart.tail.2 = (N:ℤ) ∧
      |(a.dart.tail.1:ℝ)/(N:ℝ) -
        (Exposure.entranceGapCoordinate g + if left then -(1/50) else 1/50)| ≤ 1/5000+((N:ℝ))⁻¹ := by
  obtain ⟨hTop,hX,hY⟩ := outside_inward_dart_lies_top hN hTube
  have hNr : (512:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  let S : ℝ := N+1/2
  let G := Exposure.entranceGapCoordinate g
  let x : ℝ := a.dart.tail.1
  have hS : 0 < S := by dsimp [S]; linarith
  have hs : |S-(N:ℝ)| ≤ 1/2 := by dsimp [S]; rw [show (N:ℝ)+1/2-N = 1/2 by ring]; norm_num
  have hy : (63:ℝ)/100 < ((a.dart.point (1/2)).2/S) := by
    rw [hY]
    exact (lt_div_iff₀ hS).mpr (by dsimp [S]; linarith)
  have hStem := rootedUTube_top_stems hTube hy
  rw [hX] at hStem
  have hBound : (N:ℝ)⁻¹ ≤ 1/512 := by
    rw [← one_div]
    exact (div_le_iff₀ hNp).mpr (by linarith)
  have hUpper : (j:ℝ)/(N:ℝ) ≤ G := (div_le_iff₀ hNp).mpr hJ
  have hLower : G-(N:ℝ)⁻¹ < (j:ℝ)/(N:ℝ) := by
    apply (lt_div_iff₀ hNp).mpr
    rw [sub_mul,inv_mul_cancel₀ hNp.ne']
    linarith [hJ']
  refine ⟨hTop,?_⟩
  cases left
  · have h : G-(N:ℝ)⁻¹ < x/(N:ℝ) := by
      apply hLower.trans
      apply (div_lt_div_iff_of_pos_right hNp).mpr
      change (j:ℝ) < (a.dart.tail.1:ℝ)
      have hside' : j < a.dart.tail.1 := by simpa using hside
      exact_mod_cast hside'
    rcases hStem with hl | hr
    · have hL := rooted_window_rounding hNp hS hs (tube_window_abs (left := true) (gap_abs_le g) hl) hl
      linarith [(abs_le.mp hL).2]
    · exact rooted_window_rounding hNp hS hs (tube_window_abs (left := false) (gap_abs_le g) hr) hr
  · have h : x/(N:ℝ) ≤ G := by
      apply le_trans ?_ hUpper
      apply (div_le_div_iff_of_pos_right hNp).mpr
      change (a.dart.tail.1:ℝ) ≤ (j:ℝ)
      have hside' : a.dart.tail.1 ≤ j := by simpa using hside
      exact_mod_cast hside'
    rcases hStem with hl | hr
    · exact rooted_window_rounding hNp hS hs (tube_window_abs (left := true) (gap_abs_le g) hl) hl
    · have hR := rooted_window_rounding hNp hS hs (tube_window_abs (left := false) (gap_abs_le g) hr) hr
      linarith [(abs_le.mp hR).1]

/-- A route produced in the one-layer larger square can be restricted
to the rooted cut even if it re-enters the boundary layer. The
selected inner trace retains the top windows after the same scaling
and inherits the producer's exact seven-leg midpoint tube. -/
theorem RootedClippedRoute.inner_shell_capture {i : ℕ} (hi : 9 ≤ i+1)
    {ω ω' : Config} {A : RootedAnnularArms (i+1) ω'}
    {a : CutStub (square 0 (2^(i+1)))}
    (H : RootedClippedRoute (2^(i+1)) ω A.gap a)
    (hag : ∀ x ∈ square 0 (2^(i+1)-1), ω x = ω' x) :
    ∃ b : CutStub (square 0 (2^(i+1)-1)), (b.trace ω).IsInfix (a.trace ω) ∧
      Nonempty (RootedAnnularRouteEvidence A b) := by
  let N : ℕ := 2^(i+1)
  let S : ℝ := (N:ℝ)+1/2
  let G := Exposure.entranceGapCoordinate A.gap
  let j : ℤ := ⌊G*(N:ℝ)⌋
  let inside := square 0 (N-1)
  have hN : 512 ≤ N := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
  have hNr : (512:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hS : 0 < S := by dsimp [S]; linarith
  have hs : |S-(N:ℝ)| ≤ 1/2 := by dsimp [S]; rw [show (N:ℝ)+1/2-N = 1/2 by ring]; norm_num
  have hInv : ((N:ℝ))⁻¹ ≤ 1/512 := by
    rw [← one_div]
    exact (div_le_iff₀ hNp).mpr (by linarith)
  have hJ : (j:ℝ) ≤ G*N := Int.floor_le _
  have hJ' : G*N < (j:ℝ)+1 := Int.lt_floor_add_one _
  have hUpper : (j:ℝ)/(N:ℝ) ≤ G := (div_le_iff₀ hNp).mpr hJ
  have hLower : G-(N:ℝ)⁻¹ < (j:ℝ)/(N:ℝ) := by
    apply (lt_div_iff₀ hNp).mpr
    rw [sub_mul,inv_mul_cancel₀ hNp.ne']
    linarith
  have hTube (d : Dart) (hd : d ∈ a.trace ω) :
      rootedUTube G ((d.point (1/2)).1/S) ((d.point (1/2)).2/S) :=
    H.tube _ (terminal_midpoint_mem_clippedTrace a hd)
  let left (x : Vertex) := x ∉ inside ∧ x.1 ≤ j
  let right (x : Vertex) := x ∉ inside ∧ j < x.1
  have hclass (x : Vertex) : x ∉ inside ↔ left x ∨ right x := by
    constructor
    · intro ho
      exact (le_or_gt x.1 j).elim (fun h => Or.inl ⟨ho,h⟩) (fun h => Or.inr ⟨ho,h⟩)
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hn (x : Vertex) : left x → ¬ right x := fun h₁ h₂ => (not_lt_of_ge h₁.2) h₂.2
  have hJmid : |((j:ℝ)+1/2)/(N:ℝ)-G| ≤ 1/100 := by
    have he : ((j:ℝ)+1/2)/(N:ℝ)-G = ((j:ℝ)+1/2-G*N)/N := by
      rw [sub_div,mul_div_cancel_right₀ _ hNp.ne']
    rw [he,abs_div,abs_of_pos hNp,div_le_iff₀ hNp]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hSep (d : Dart) (hd : d ∈ a.trace ω) (hl : left d.tail) (hr : right d.head) : False := by
    obtain ⟨hX,_⟩ := horizontal_divider_midpoint (x := j) (d := d) (iff_of_true hl.2 (not_le.mpr hr.2))
    have ht := rootedUTube_near_radius (gap_abs_le A.gap) hNr hs (hTube d hd)
    have he : |(d.point (1/2)).1/(N:ℝ)-G| ≤ 1/100 := by rwa [hX]
    have hx : |(d.point (1/2)).1/(N:ℝ)| ≤ 63/100 :=
      (rootedTube_extent (gap_abs_le A.gap) ht).1
    have hx' : |(d.point (1/2)).1/(N:ℝ)| < 62/100 := by
      have hh := abs_add_le ((d.point (1/2)).1/(N:ℝ)-G) G
      rw [sub_add_cancel] at hh
      linarith [gap_abs_le A.gap]
    have hyL := (rootedTube_extent (gap_abs_le A.gap) ht).2
    have hyU : (d.point (1/2)).2/(N:ℝ) ≤ -(62/100) := by
      rcases ht with ⟨_,_,h | h | h⟩ | ⟨_,h,_⟩
      · exact h
      · linarith
      · linarith [h.2]
      · linarith
    exact hl.1 (rooted_of_midpoint_in_core hN hx (abs_le.mpr ⟨hyL,by linarith⟩))
  obtain ⟨_,hU,hX⟩ := rootedClippedTopWindow_dart a H.left
  obtain ⟨_,hV,hZ⟩ := rootedClippedTopWindow_dart (reverseStub a ω) H.right
  have hL := H.left.2
  have hR := H.right.2
  simp only [rootedClipNormalize,hX,ite_true] at hL
  simp only [rootedClipNormalize,hZ,Bool.false_eq_true,ite_false] at hR
  change |(a.dart.tail.1:ℝ)/S-(G + -(1/50))| ≤ 1/5000 at hL
  change |((reverseStub a ω).dart.tail.1:ℝ)/S-(G + 1/50)| ≤ 1/5000 at hR
  have hL' := rooted_window_rounding hNp hS hs (tube_window_abs (left := true) (gap_abs_le A.gap) hL) hL
  have hR' := rooted_window_rounding hNp hS hs (tube_window_abs (left := false) (gap_abs_le A.gap) hR) hR
  have topOut (x : Vertex) (h : x.2 = (N:ℤ)+1) : x ∉ inside := by
    intro hh
    have ht := (mem_square 0 x (N-1)).mp hh |>.2.2.2
    simp only [Prod.snd_zero,zero_add,h,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at ht
    omega
  have hLeft : left a.dart.tail := by
    refine ⟨topOut _ hU,?_⟩
    have hl : (a.dart.tail.1:ℝ)/(N:ℝ) ≤ (j:ℝ)/N := by linarith [(abs_le.mp hL').2]
    exact_mod_cast (div_le_div_iff_of_pos_right hNp).mp hl
  have hRight : right (reverseStub a ω).dart.tail := by
    refine ⟨topOut _ hV,?_⟩
    have hr : (j:ℝ)/(N:ℝ) < ((reverseStub a ω).dart.tail.1:ℝ)/N := by linarith [(abs_le.mp hR').1]
    exact_mod_cast (div_lt_div_iff_of_pos_right hNp).mp hr
  obtain ⟨b,hb,hbl,hbr⟩ := terminal_innerCut_between_exterior_sides ω a left right hclass hn hSep hLeft hRight
  have hbD : b.dart ∈ a.trace ω := hb.sublist.subset (List.mem_of_head? (terminal_head?_eq b ω))
  have hbD' : (reverseStub b ω).dart.reverse ∈ a.trace ω :=
    hb.sublist.subset (List.mem_of_getLast? (terminal_last?_eq_reverseStub ω b))
  have ht' : rootedUTube G (((reverseStub b ω).dart.point (1/2)).1/S)
      (((reverseStub b ω).dart.point (1/2)).2/S) := by
    have he : (reverseStub b ω).dart.reverse.point (1/2) = (reverseStub b ω).dart.point (1/2) := by
      simpa only [show (1-(1/2):ℝ) = 1/2 by norm_num] using Dart.point_reverse (reverseStub b ω).dart (1/2)
    simpa only [he] using hTube _ hbD'
  obtain ⟨hbt,hbw⟩ := outer_shell_window_rounding hN j hJ hJ' b true hbl.2 (hTube _ hbD)
  obtain ⟨hbrt,hbrw⟩ := outer_shell_window_rounding hN j hJ hJ' (reverseStub b ω) false hbr.2 ht'
  have htrace : b.trace ω = b.trace ω' := b.trace_eq_of_agree hag
  have hrev : (reverseStub b ω).dart = (reverseStub b ω').dart := by
    have h := terminal_last?_eq_reverseStub ω b
    rw [htrace,terminal_last?_eq_reverseStub ω' b,Option.some.injEq] at h
    simpa only [Dart.reverse_reverse] using congrArg Dart.reverse h.symm
  refine ⟨b,hb,⟨rootedAnnularRouteEvidence_of_corridor hi hbt ?_ ?_ ?_ ?_⟩⟩
  · rwa [← hrev]
  · simpa [G,N,sub_eq_add_neg] using hbw
  · rw [← hrev]
    simpa [G,N] using hbrw
  · intro d hd
    have ht := rootedUTube_near_radius (gap_abs_le A.gap) hNr hs
      (hTube d (hb.sublist.subset (htrace.symm ▸ hd)))
    simpa [N] using ht

/-- Restriction of a larger-square catalog loses no choices. Two outer
routes selecting the same inner route would share its first directed
dart, which determines the original outer terminal route. -/
theorem rootedAnnularRouteSupply_of_outer_shell {i choices : ℕ} (hi : 9 ≤ i+1)
    {ω ω' : Config} (A : RootedAnnularArms (i+1) ω')
    (hag : ∀ x ∈ square 0 (2^(i+1)-1), ω x = ω' x)
    (hcount : choices ≤ (rootedClippedPaths (2^(i+1)) ω A.gap).card) :
    Nonempty (RootedAnnularRouteSupply i ω' choices) := by
  let P := rootedClippedOrientedStarts (2^(i+1)) ω A.gap
  have hP : choices ≤ P.card := by
    rwa [rootedClippedPaths_card_eq_oriented] at hcount
  have hex (a : P) := RootedClippedRoute.inner_shell_capture hi
    ((Finset.mem_filter.mp a.property).2) hag
  let f (a : P) := (hex a).choose
  have hf (a : P) := (hex a).choose_spec
  have hinj : Injective f := by
    intro a b hab
    apply Subtype.ext
    apply eq_stub_of_shared_dart ω a.val b.val (f a).dart
    · exact (hf a).1.sublist.subset (List.mem_of_head? (terminal_head?_eq (f a) ω))
    · rw [hab]
      exact (hf b).1.sublist.subset (List.mem_of_head? (terminal_head?_eq (f b) ω))
  refine ⟨⟨A,P.attach.image f,?_,?_⟩⟩
  · rwa [Finset.card_image_of_injective _ hinj,Finset.card_attach]
  · intro b hb
    suffices h : Nonempty (RootedAnnularRouteEvidence A b) from h.some
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact (hf a).2

/-- A count from the one-layer larger square bounds failure of the
actual rooted route supply in the original cut and its finite filling. -/
theorem rootedAnnularRouteFailure_subset_outer_shell_gaps {i choices : ℕ} (hi : 9 ≤ i+1) :
    rootedAnnularRouteFailure i choices ⊆
      ⋃ g : Fin 9, {ω | (rootedClippedPaths (2^(i+1)) ω g).card < choices} := by
  intro ω hw
  by_contra hn
  let field := Adaptive.extendFilling (square 0 (2^(i+1)-1)) (fun x => ω x)
  have hag (x : Vertex) (hx : x ∈ square 0 (2^(i+1)-1)) : ω x = field x :=
    (Adaptive.extendFilling_apply (fun x => ω x) ⟨x,hx⟩).symm
  have hOpen : field ∈ rootedExitEvent (i+1) :=
    (rootedExitEvent_congr_of_agree_inside (i+1) hag).mp hw.1
  obtain ⟨A⟩ := rootedAnnularArms_nonempty (by omega) hOpen
  apply hw.2
  apply rootedAnnularRouteSupply_of_outer_shell hi A hag
  by_contra! h
  exact hn (Set.mem_iUnion.mpr ⟨A.gap,h⟩)

end Lorentz.Geometry
