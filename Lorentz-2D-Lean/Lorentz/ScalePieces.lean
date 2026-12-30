module

public import Lorentz.SpanPiece

@[expose] public section

namespace Lorentz.Geometry

open Function
open Lorentz.Surgery

/-- Whole darts in the half-open interval of travel times. -/
def dartInterval (l : List Dart) (i j : ℕ) : List Dart :=
  (l.drop i).take (j - i)

theorem dartInterval_length (l : List Dart) {i j : ℕ} (hj : j ≤ l.length) :
    (dartInterval l i j).length = j - i := by
  simp [dartInterval, Nat.min_eq_left (Nat.sub_le_sub_right hj i)]

theorem dartInterval_getElem (l : List Dart) {i j k : ℕ} (hj : j ≤ l.length)
    (hk : k < (dartInterval l i j).length) :
    (dartInterval l i j)[k] = l[i+k]'(by rw [dartInterval_length l hj] at hk; omega) := by
  exact List.getElem_take.trans List.getElem_drop

theorem follows_dartInterval (ω : Config) {l : List Dart} (hf : TraceSegment.follows ω l)
    (i j : ℕ) : TraceSegment.follows ω (dartInterval l i j) :=
  (hf.drop i).take (j - i)

theorem dartInterval_bond_nodup {l : List Dart} (h : (l.map Dart.bond).Nodup)
    (i j : ℕ) : ((dartInterval l i j).map Dart.bond).Nodup :=
  (((List.take_prefix (j - i) (l.drop i)).sublist.trans (List.drop_sublist i l)).map _).nodup h

theorem dartInterval_support_disjoint {l : List Dart} (h : (l.map Dart.bond).Nodup)
    {i j k m : ℕ} (hjk : j ≤ k) (hj : j ≤ l.length) (hm : m ≤ l.length) :
    Disjoint (TraceSegment.support (dartInterval l i j)) (TraceSegment.support (dartInterval l k m)) := by
  rw [Finset.disjoint_left]
  intro bond ha hb
  simp only [TraceSegment.support, List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨d, hd, he⟩ := ha
  obtain ⟨e, he', hbe⟩ := hb
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he'
  rw [dartInterval_getElem _ hj ha] at he
  rw [dartInterval_getElem _ hm hb] at hbe
  have hab : i + a = k + b := by
    have hix : i + a < (l.map Dart.bond).length := by
      rw [dartInterval_length _ hj] at ha; simp; omega
    have hjx : k + b < (l.map Dart.bond).length := by
      rw [dartInterval_length _ hm] at hb; simp; omega
    apply (h.getElem_inj_iff (hi := hix) (hj := hjx)).mp
    simpa only [List.getElem_map] using he.trans hbe.symm
  rw [dartInterval_length _ hj] at ha
  omega

theorem dartInterval_head?_eq (ω : Config) (e : Dart) (l : List Dart) {i j : ℕ}
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (hij : i < j) (hj : j ≤ l.length) :
    (dartInterval l i j).head? = some ((successor ω)^[i] e) := by
  have hpos : 0 < (dartInterval l i j).length := by rw [dartInterval_length l hj]; omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, dartInterval_getElem _ hj hpos]
  simp only [Nat.add_zero, follows_getElem_iterate ω e l hfirst hf]

/-- From two ordered cuts whose endpoint vertices are r apart in sup
distance, take a small packing piece entirely between the cuts. -/
theorem exists_admissible_dartInterval_prefix (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (hnodup : (l.map Dart.bond).Nodup) {i j r : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (hr : 0 < r)
    (hspan : (r : ℤ) ≤ supRadius ((successor ω)^[i] e).tail ((successor ω)^[j] e).tail) :
    ∃ piece : List Dart, List.IsPrefix piece (dartInterval l i j) ∧
      TraceSegment.admissible ω (squarePoints ((successor ω)^[i] e).tail r) r piece := by
  apply exists_admissible_square_prefix ω ((successor ω)^[i] e) (dartInterval l i j)
    (dartInterval_head?_eq ω e l hfirst hf hij hj) (follows_dartInterval ω hf i j)
    (dartInterval_bond_nodup hnodup i j) r hr
  refine ⟨j - i, (dartInterval_length l hj).ge, ?_⟩
  rwa [← iterate_add_apply, Nat.sub_add_cancel hij.le]

/-- Locate one disjoint packing interval for each pair of consecutive
integer depth levels spaced r apart. Pieces inherit their support from
disjoint half-open dart index intervals of the original trace. -/
theorem depthPackingPieces (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (hf : TraceSegment.follows ω l)
    (hnodup : (l.map Dart.bond).Nodup) (axis : Axis) (k r : ℕ) (hr : 0 < r)
    (hreach : ∃ n ≤ l.length, depthProfile axis ω e 0 + (k : ℤ) * r ≤ depthProfile axis ω e n) :
    ∃ (piece : Fin k → List Dart) (center : Fin k → Vertex),
      (∀ i, List.Sublist (piece i) l ∧
        TraceSegment.admissible ω (squarePoints (center i) r) r (piece i) ∧
        ∃ d ∈ l, d.tail = center i) ∧
      Pairwise (fun i j ↦ Disjoint (TraceSegment.support (piece i)) (TraceSegment.support (piece j))) := by
  let f := depthProfile axis ω e
  let level (i : ℕ) := f 0 + (i : ℤ) * r
  obtain ⟨N, hN, hNhit⟩ := hreach
  have hit (i : Fin (k + 1)) : ∃ n, level i ≤ f n := by
    refine ⟨N, le_trans ?_ hNhit⟩
    change f 0 + (i.val : ℤ) * r ≤ f 0 + (k : ℤ) * r
    gcongr
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  let cut (i : Fin (k + 1)) := firstAtLeast f (level i) (hit i)
  have hcut (i : Fin (k + 1)) : cut i ≤ l.length := by
    refine (firstAtLeast_le_of_hit f _ _ (n := N) ?_).trans hN
    change f 0 + (i.val : ℤ) * r ≤ f N
    refine le_trans ?_ hNhit
    gcongr
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hlevel : StrictMono (fun i : Fin (k + 1) ↦ level i) := by
    intro i j hij
    change f 0 + (i.val : ℤ) * r < f 0 + (j.val : ℤ) * r
    have hcast : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast (show i.val < j.val from hij)
    have hpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
    linarith only [mul_lt_mul_of_pos_right hcast hpos]
  have hstart (i : Fin (k + 1)) : f 0 ≤ level i := by dsimp [level]; exact le_add_of_nonneg_right (by positivity)
  have hmono : StrictMono cut := fun i j hij ↦
    firstAtLeast_strictMono_levels f (hit i) (hit j) (hlevel hij) (hstart i)
      (depthProfile_step_le axis ω e)
  have hval (i : Fin (k + 1)) : f (cut i) = level i :=
    firstAtLeast_exact f _ (hit i) (hstart i) (depthProfile_step_le axis ω e)
  let center (i : Fin k) := ((successor ω)^[cut i.castSucc] e).tail
  have hspan (i : Fin k) :
      (r : ℤ) ≤ supRadius (center i) ((successor ω)^[cut i.succ] e).tail := by
    have hd : f (cut i.succ) - f (cut i.castSucc) = (r : ℤ) := by
      rw [hval, hval]
      simp [level, Nat.cast_succ]
      ring
    cases axis with
    | horizontal =>
      change (((successor ω)^[cut i.succ] e).tail.1 -
        ((successor ω)^[cut i.castSucc] e).tail.1) = (r : ℤ) at hd
      unfold supRadius center
      rw [← hd]
      exact (le_abs_self _).trans (le_max_left _ _)
    | vertical =>
      change (((successor ω)^[cut i.succ] e).tail.2 -
        ((successor ω)^[cut i.castSucc] e).tail.2) = (r : ℤ) at hd
      unfold supRadius center
      rw [← hd]
      exact (le_abs_self _).trans (le_max_right _ _)
  have hex (i : Fin k) : ∃ piece : List Dart,
      List.IsPrefix piece (dartInterval l (cut i.castSucc) (cut i.succ)) ∧
        TraceSegment.admissible ω (squarePoints (center i) r) r piece :=
    exists_admissible_dartInterval_prefix ω e l hfirst hf hnodup (hmono (by simp))
      (hcut i.succ) hr (hspan i)
  choose piece hpref hadm using hex
  refine ⟨piece, center, fun i ↦ ⟨?_, hadm i, ?_⟩, ?_⟩
  · exact (hpref i).sublist.trans
      ((List.take_prefix _ _).sublist.trans (List.drop_sublist _ _))
  · have hi : cut i.castSucc < l.length := (hmono (by simp)).trans_le (hcut i.succ)
    refine ⟨l[cut i.castSucc], List.getElem_mem (l := l) hi, ?_⟩
    rw [follows_getElem_iterate ω e l hfirst hf]
  · have support_mono {a b : List Dart} (hs : List.Sublist a b) :
        TraceSegment.support a ⊆ TraceSegment.support b := by
      intro d hd
      exact List.mem_toFinset.mpr ((hs.map Dart.bond).subset (List.mem_toFinset.mp hd))
    have order (i j : Fin k) (hij : i < j) :
        Disjoint (TraceSegment.support (piece i)) (TraceSegment.support (piece j)) := by
      have hle : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hij
      have hdis := dartInterval_support_disjoint hnodup (i := cut i.castSucc) (hmono.monotone hle)
        (hcut i.succ) (hcut j.succ)
      exact hdis.mono (support_mono (hpref i).sublist) (support_mono (hpref j).sublist)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact order _ _ hlt
    · exact (order _ _ hgt).symm

/-- Disjoint indexed pieces assigned to finitely many packing windows can
be charged to the sum of the maxima in those windows. The piece index can
include both the original trace and the ordinal of the depth interval. -/
theorem indexedPackingCover {ι J : Type*} [DecidableEq J]
    (ω : Config) (pieces : Finset ι) (windows : Finset J) (home : ι → J)
    (path : ι → List Dart) (vertices : J → Finset Vertex) (region : J → Set Point) (r : ℝ)
    (hhome : ∀ i ∈ pieces, home i ∈ windows)
    (hadm : ∀ i ∈ pieces, TraceSegment.admissible ω (region (home i)) r (path i))
    (hwindow : ∀ i ∈ pieces, ∀ d ∈ path i, d ∈ windowDarts (vertices (home i)))
    (hdis : ∀ i ∈ pieces, ∀ j ∈ pieces, i ≠ j →
      Disjoint (TraceSegment.support (path i)) (TraceSegment.support (path j))) :
    pieces.card ≤ ∑ j ∈ windows, packingNumber ω (vertices j) (region j) r := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hhome]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  let fiber := pieces.filter fun i ↦ home i = j
  let support (i : ι) := TraceSegment.support (path i)
  have hinj : (↑fiber : Set ι).InjOn support := by
    intro i hi k hk hsame
    by_contra hne
    have hip := (Finset.mem_filter.mp hi).1
    have hkp := (Finset.mem_filter.mp hk).1
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil (path i) (hadm i hip).1
    have hb : d.bond ∈ support i := List.mem_toFinset.mpr (List.mem_map_of_mem hd)
    have hbk : d.bond ∈ support k := hsame ▸ hb
    exact Finset.disjoint_left.mp (hdis i hip k hkp hne) hb hbk
  have hfamily : PackingFamily ω (vertices j) (region j) r (fiber.image support) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      exact hdis i (Finset.mem_filter.mp hi).1 k (Finset.mem_filter.mp hk).1
        (fun he ↦ hne (congrArg support he))
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hip, hij⟩ := Finset.mem_filter.mp hi
      exact ⟨path i, by simpa only [hij] using hwindow i hip,
        by simpa only [hij] using hadm i hip, rfl⟩
  change fiber.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  exact hfamily.card_le_packingNumber

/-- A deterministic scale comparison for disjoint long traces with
oriented depth witnesses and a finite cover of their dart tails. Each
input trace contributes k pieces, whose centers belong to the cover. -/
theorem forwardPackingCover_of_depth {ι J : Type*} [DecidableEq J]
    (ω : Config) (traces : Finset ι) (windows : Finset J)
    (path : ι → List Dart) (start : ι → Dart) (axis : ι → Axis) (k r shift : ℕ) (hr : 0 < r)
    (coverCenter : J → Vertex)
    (cover : ∀ i ∈ traces, ∀ d ∈ path i, ∃ j ∈ windows, d.tail ∈ square (coverCenter j) shift)
    (hfirst : ∀ i ∈ traces, (path i).head? = some (start i))
    (hfollow : ∀ i ∈ traces, TraceSegment.follows ω (path i))
    (hnodup : ∀ i ∈ traces, ((path i).map Dart.bond).Nodup)
    (hdis : ∀ i ∈ traces, ∀ j ∈ traces, i ≠ j →
      Disjoint (TraceSegment.support (path i)) (TraceSegment.support (path j)))
    (hreach : ∀ i ∈ traces, ∃ n ≤ (path i).length,
      depthProfile (axis i) ω (start i) 0 + (k : ℤ) * r ≤ depthProfile (axis i) ω (start i) n) :
    traces.card * k ≤ ∑ j ∈ windows,
      packingNumber ω (square (coverCenter j) (r + shift + 1))
        (squarePoints (coverCenter j) (r + shift)) r := by
  classical
  have hpieces (i : traces) := depthPackingPieces ω (start i) (path i)
    (hfirst i i.property) (hfollow i i.property) (hnodup i i.property) (axis i) k r hr (hreach i i.property)
  choose chunk origin hpiece hpair using hpieces
  let idx := traces.attach ×ˢ (Finset.univ : Finset (Fin k))
  let piece (ij : traces × Fin k) := chunk ij.1 ij.2
  have homeExists (ij : traces × Fin k) :
      ∃ j ∈ windows, origin ij.1 ij.2 ∈ square (coverCenter j) shift := by
    obtain ⟨d, hd, he⟩ := (hpiece ij.1 ij.2).2.2
    simpa only [he] using cover ij.1 ij.1.property d hd
  choose home hhome hnear using homeExists
  have hadm (ij : traces × Fin k) :
      TraceSegment.admissible ω (squarePoints (coverCenter (home ij)) (r + shift)) r (piece ij) := by
    obtain ⟨hn, hnodup, hf, s, t, hs, ht, hpositive, hsubset, a, ha, b, hb, hspan⟩ :=
      (hpiece ij.1 ij.2).2.1
    exact ⟨hn, hnodup, hf, s, t, hs, ht, hpositive,
      hsubset.trans (squarePoints_subset_shift _ _ _ _ (hnear ij)), a, ha, b, hb, hspan⟩
  have hsub (ij : traces × Fin k) : TraceSegment.support (piece ij) ⊆
      TraceSegment.support (path ij.1) := by
    intro b hb
    exact List.mem_toFinset.mpr (((hpiece ij.1 ij.2).1.map Dart.bond).subset (List.mem_toFinset.mp hb))
  rw [show traces.card * k = idx.card by simp [idx]]
  refine indexedPackingCover ω idx windows home piece (fun j ↦ square (coverCenter j) (r + shift + 1))
    (fun j ↦ squarePoints (coverCenter j) (r + shift)) r
    (fun ij _ ↦ hhome ij) (fun ij _ ↦ hadm ij)
    (fun ij _ d hd ↦ TraceSegment.mem_windowDarts_of_admissible (hadm ij) hd) ?_
  rintro ⟨i, a⟩ _ ⟨j, b⟩ _ hne
  by_cases he : i = j
  · subst j
    exact hpair i (fun hb ↦ hne (congrArg (Prod.mk i) (show a = b from hb)))
  · exact (hdis i i.property j j.property (fun h ↦ he (Subtype.ext h))).mono
      (hsub (i, a)) (hsub (j, b))

end Lorentz.Geometry
