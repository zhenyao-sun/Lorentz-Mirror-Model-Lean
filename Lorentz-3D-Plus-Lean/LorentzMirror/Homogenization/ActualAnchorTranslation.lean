import LorentzMirror.Homogenization.RareRoot.AnchorGeometry
import LorentzMirror.Homogenization.RootedCoreCellTranslation
import LorentzMirror.Homogenization.RootedCoreShift
import LorentzMirror.Homogenization.SpatialAnchorObservation
import LorentzMirror.Homogenization.ZeroWalkCellCoordinates

open Filter MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention CutVolume

variable {b d B : ℕ} [NeZero b] [NeZero B]

private def gridLevelCarry (q : Site d) (digits : GridDigits b d) (j : ℕ) : Site d :=
  fun i => (((digitAmbientRoot (fun i k => digits (i,k)) j i).val : ℤ) + q i) / (b : ℤ)^j

@[simp] private theorem gridLevelCarry_zero (q : Site d) (digits : GridDigits b d) :
    gridLevelCarry q digits 0 = q := by
  ext i
  simp [gridLevelCarry,digitAmbientRoot]

private theorem alignedAncestor_translateGridDigits (q x : Site d) (digits : GridDigits b d) (j : ℕ) :
    alignedAncestor (fun i k => digits (i,k)) (q+x) j =
      alignedAncestor (fun i k => translateGridDigits q digits (i,k)) x j + gridLevelCarry q digits j := by
  ext i
  rw [Pi.add_apply,alignedAncestor_eq_offset_div (NeZero.pos b),alignedAncestor_eq_offset_div (NeZero.pos b),
    digitAmbientRoot_translateGridDigits]
  let N := (b : ℤ)^j
  let r : ℤ := (digitAmbientRoot (fun i k => digits (i,k)) j i).val
  have hN : 0 < N := pow_pos (by exact_mod_cast NeZero.pos b) _
  change (q i + x i + r)/N = (x i + (r+q i)%N)/N + (r+q i)/N
  have he : q i + x i + r = (x i + (r+q i)%N) + ((r+q i)/N)*N := by
    have hh := Int.emod_add_mul_ediv (r+q i) N
    linarith
  rw [he,Int.add_mul_ediv_right _ _ hN.ne']

private theorem alignedAncestor_surjective (digits : Fin d → ℕ → Fin b) (j : ℕ) :
    Function.Surjective (fun x : Site d => alignedAncestor digits x j) := by
  intro y
  refine ⟨(fun i => y i * (b : ℤ)^j - ((digitAmbientRoot digits j i).val : ℤ)),?_⟩
  ext i
  dsimp only
  rw [alignedAncestor_eq_offset_div (NeZero.pos b),sub_add_cancel,Int.mul_ediv_cancel]
  exact (pow_pos (by exact_mod_cast NeZero.pos b : 0 < (b : ℤ)) j).ne'

private theorem alignedTileParent_translateGridDigits (q y : Site d) (digits : GridDigits b d) (j : ℕ) :
    alignedTileParent (fun i k => digits (i,k)) j (y + gridLevelCarry q digits j) =
      alignedTileParent (fun i k => translateGridDigits q digits (i,k)) j y + gridLevelCarry q digits (j+1) := by
  obtain ⟨x,hx⟩ := alignedAncestor_surjective (fun i k => translateGridDigits q digits (i,k)) j y
  have h0 := alignedAncestor_translateGridDigits q x digits j
  have h1 := alignedAncestor_translateGridDigits q x digits (j+1)
  simp only [alignedAncestor,h0,hx] at h1
  exact h1

private theorem zeroCutMarkedGridBase_translate (L M K slope : ℝ)
    (q x : Site d) (z : RootedZeroCutSample b d) :
    let z' := translateZeroGeometry (B := B) q z
    zeroCutMarkedGridBase (B := B) L M K slope (fun a => (z'.2 a).1) (fun a => (z'.2 a).2) x ↔
      zeroCutMarkedGridBase (B := B) L M K slope (fun a => (z.2 a).1) (fun a => (z.2 a).2) (q+x) := by
  let shift := cellOffset B q
  let corner := gridCellCorner B (q+x)
  let ω : Environment d := fun a => (z.2 a).2
  have hc : -shift + corner = gridCellCorner B x := by
    ext i
    simp [shift,corner,cellOffset,gridCellCorner,Pi.add_apply,mul_add]
  have h := markedCellGood_rebase (B := B) L M K slope shift corner (markedCellTriple B corner)
    (fun a => (z.2 a).1) (Nonreturning ω)
  rw [← markedCellTriple_rebase, hc] at h
  simp only [zeroCutMarkedGridBase,translateZeroGeometry]
  convert h using 2
  funext a
  exact propext (nonreturning_translate_iff ω shift a)

private theorem zeroCutGood_translate (L M K slope : ℝ) (q : Site d)
    (z : RootedZeroCutSample b d) (j : ℕ) (a : Site d) :
    let z' := translateZeroGeometry (B := B) q z
    goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => z'.1 (i,k)))
      (zeroCutMarkedGridBase (B := B) L M K slope (fun x => (z'.2 x).1) (fun x => (z'.2 x).2)) j a ↔
    goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => z.1 (i,k)))
      (zeroCutMarkedGridBase (B := B) L M K slope (fun x => (z.2 x).1) (fun x => (z.2 x).2)) j
      (a + gridLevelCarry q z.1 j) := by
  let z' := translateZeroGeometry (B := B) q z
  let new : (j : ℕ) → Site d → Finset (Site d) := alignedTileChildren (fun i k => z'.1 (i,k))
  let old : (j : ℕ) → Site d → Finset (Site d) := alignedTileChildren (fun i k => z.1 (i,k))
  let fresh := zeroCutMarkedGridBase (B := B) L M K slope (fun x => (z'.2 x).1) (fun x => (z'.2 x).2)
  let initial := zeroCutMarkedGridBase (B := B) L M K slope (fun x => (z.2 x).1) (fun x => (z.2 x).2)
  change goodAt (L := fun _ => Site d) new fresh j a ↔ goodAt (L := fun _ => Site d) old initial j (a + gridLevelCarry q z.1 j)
  induction j generalizing a with
  | zero =>
    simp only [goodAt,gridLevelCarry_zero]
    simpa only [add_comm a q] using zeroCutMarkedGridBase_translate (B := B) L M K slope q a z
  | succ j ih =>
    simp only [goodAt]
    let carry := gridLevelCarry q z.1 j
    let carry' := gridLevelCarry q z.1 (j+1)
    have hmem (y : Site d) : y ∈ new j a ↔ y+carry ∈ old j (a+carry') := by
      dsimp only [new,old]
      rw [mem_alignedTileChildren (NeZero.pos b),mem_alignedTileChildren (NeZero.pos b)]
      change alignedTileParent (fun i k => translateGridDigits q z.1 (i,k)) j y = a ↔ _
      rw [alignedTileParent_translateGridDigits,add_left_inj]
    have hcard : ((new j a).filter fun y => ¬goodAt (L := fun _ => Site d) new fresh j y).card =
        ((old j (a+carry')).filter fun y => ¬goodAt (L := fun _ => Site d) old initial j y).card := by
      apply Finset.card_bij' (fun y _ => y + carry) (fun y _ => y - carry)
      · intro y hy
        have hh := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(hmem y).mp hh.1,fun h => hh.2 ((ih y).mpr h)⟩
      · intro y hy
        have hh := Finset.mem_filter.mp hy
        have he : (y-carry)+carry = y := sub_add_cancel _ _
        refine Finset.mem_filter.mpr ⟨(hmem (y-carry)).mpr (by rw [he]; exact hh.1),?_⟩
        intro h
        apply hh.2
        have hy' := (ih (y-carry)).mp h
        rwa [he] at hy'
      · intro y _
        exact add_sub_cancel_right _ _
      · intro y _
        exact sub_add_cancel _ _
    rw [hcard]

theorem zeroCutAncestorGood_cellTranslate (L M K slope : ℝ) (q x : Site d)
    (z : RootedZeroCutSample b d) (j : ℕ) :
    let z' := translateZeroGeometry (B := B) q z
    goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => z'.1 (i,k)))
      (zeroCutMarkedGridBase (B := B) L M K slope (fun a => (z'.2 a).1) (fun a => (z'.2 a).2))
      j (alignedAncestor (fun i k => z'.1 (i,k)) x j) ↔
    goodAt (L := fun _ => Site d) (alignedTileChildren (fun i k => z.1 (i,k)))
      (zeroCutMarkedGridBase (B := B) L M K slope (fun a => (z.2 a).1) (fun a => (z.2 a).2))
      j (alignedAncestor (fun i k => z.1 (i,k)) (q+x) j) := by
  intro z'
  rw [alignedAncestor_translateGridDigits q x z.1 j]
  exact zeroCutGood_translate (B := B) L M K slope q z j _

private theorem gridCellIndex_translate (q x : Site d) :
    gridCellIndex B (cellOffset B q + x) = q + gridCellIndex B x :=
  walkCellIndex_translate q x

private theorem mem_own_gridCell (x : Site d) :
    x ∈ cellSites (gridCellCorner B (gridCellIndex B x)) B := by
  let t := walkWithinCell B x
  have ht : walkCellSite B (gridCellIndex B x) t = x := walkCellSite_reconstruct x
  show x ∈ cellSites (gridCellCorner B (gridCellIndex B x)) B
  exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩

private theorem completeLineAtSite_rebase_observed (ω : Environment d) (X c x : Site d) :
    completeLineAtSite (B := B) (-X+c) x (Nonreturning (translate X ω)) ↔
      completeLineAtSite (B := B) c (X+x) (Nonreturning ω) := by
  constructor
  · rintro ⟨L,k,he,hL⟩
    refine ⟨L,k,?_,?_⟩
    · rw [← cellLine_site_rebase L c X k,he]
    · intro j side
      have h := (nonreturning_translate_iff ω X (L.site (-X+c) j,L.axis,side)).mp (hL j side)
      simpa only [shiftState,cellLine_site_rebase] using h
  · rintro ⟨L,k,he,hL⟩
    refine ⟨L,k,?_,?_⟩
    · exact add_left_cancel ((cellLine_site_rebase L c X k).trans he)
    · intro j side
      apply (nonreturning_translate_iff ω X (L.site (-X+c) j,L.axis,side)).mpr
      simpa only [shiftState,cellLine_site_rebase] using hL j side

private theorem mem_zeroCutAnchorCandidates_iff (L M K slope : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (j : ℕ) (q a : Site d) :
    a ∈ zeroCutAnchorCandidates (B := B) L M K slope mark ω digits j q ↔
      alignedAncestor digits (gridCellIndex B a) j = q ∧
      mark a = true ∧ completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B a)) a (Nonreturning ω) ∧
      ∀ k ≤ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) L M K slope mark ω) k (alignedAncestor digits (gridCellIndex B a) k) := by
  constructor
  · intro ha
    obtain ⟨x,hx,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hc,hh⟩ := Finset.mem_filter.mp ha
    have he := gridCellIndex_of_cellSites_mem x a hc
    rw [he]
    exact ⟨(mem_alignedBaseDescendants (NeZero.pos b) digits j q x).mp hx,hh⟩
  · rintro ⟨hq,hh⟩
    refine Finset.mem_biUnion.mpr ⟨gridCellIndex B a,
      (mem_alignedBaseDescendants (NeZero.pos b) digits j q (gridCellIndex B a)).mpr hq,?_⟩
    exact Finset.mem_filter.mpr ⟨mem_own_gridCell a,hh⟩

private theorem zeroCutAnchorCandidates_translate (L M K slope : ℝ)
    (q x : Site d) (z : RootedZeroCutSample b d) (j : ℕ) (a : Site d) :
    let z' := translateZeroGeometry (B := B) q z
    a ∈ zeroCutAnchorCandidates (B := B) L M K slope (fun y => (z'.2 y).1) (fun y => (z'.2 y).2)
        (fun i k => z'.1 (i,k)) j (alignedAncestor (fun i k => z'.1 (i,k)) x j) ↔
      cellOffset B q + a ∈ zeroCutAnchorCandidates (B := B) L M K slope
        (fun y => (z.2 y).1) (fun y => (z.2 y).2) (fun i k => z.1 (i,k))
        j (alignedAncestor (fun i k => z.1 (i,k)) (q+x) j) := by
  intro z'
  let X := cellOffset B q
  rw [mem_zeroCutAnchorCandidates_iff,mem_zeroCutAnchorCandidates_iff,gridCellIndex_translate]
  have ha := alignedAncestor_translateGridDigits q (gridCellIndex B a) z.1 j
  have hx := alignedAncestor_translateGridDigits q x z.1 j
  change _ = _ ∧ _ ↔ _ = _ ∧ _
  rw [ha,hx,add_left_inj]
  apply and_congr_right
  intro _
  have hcorner : -X + gridCellCorner B (q+gridCellIndex B a) = gridCellCorner B (gridCellIndex B a) := by
    ext i
    simp [X,gridCellCorner,cellOffset,Pi.add_apply,mul_add]
  have hline := completeLineAtSite_rebase_observed (B := B) (fun y => (z.2 y).2)
    X (gridCellCorner B (q+gridCellIndex B a)) a
  rw [hcorner] at hline
  exact and_congr_right fun _ => and_congr hline
    (forall_congr' fun k => forall_congr' fun _ =>
      zeroCutAncestorGood_cellTranslate L M K slope q (gridCellIndex B a) z k)

/-- The exact lexicographic mark selected by the shared anchor rule
translates with the original compatible hierarchy. -/
theorem zeroCutAnchor_cellTranslate (L M K slope : ℝ)
    (q x : Site d) (z : RootedZeroCutSample b d) :
    let z' := translateZeroGeometry (B := B) q z
    (zeroCutAnchor (B := B) L M K slope (fun y => (z'.2 y).1) (fun y => (z'.2 y).2)
      (fun i k => z'.1 (i,k)) x).map (fun a => (a.1,cellOffset B q + a.2)) =
    zeroCutAnchor (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (fun i k => z.1 (i,k)) (q+x) := by
  intro z'
  let X := cellOffset B q
  let D' := fun i k => z'.1 (i,k)
  let D := fun i k => z.1 (i,k)
  let base' := zeroCutMarkedGridBase (B := B) L M K slope (fun y => (z'.2 y).1) (fun y => (z'.2 y).2)
  let base := zeroCutMarkedGridBase (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2)
  let P' (j : ℕ) := ∀ k ≥ j, goodAt (L := fun _ => Site d) (alignedTileChildren D') base' k
    (alignedAncestor D' x k)
  let P (j : ℕ) := ∀ k ≥ j, goodAt (L := fun _ => Site d) (alignedTileChildren D) base k
    (alignedAncestor D (q+x) k)
  have hp (j : ℕ) : P' j ↔ P j :=
    forall_congr' fun k => forall_congr' fun _ => zeroCutAncestorGood_cellTranslate L M K slope q x z k
  let C' j := zeroCutAnchorCandidates (B := B) L M K slope (fun y => (z'.2 y).1) (fun y => (z'.2 y).2)
    D' j (alignedAncestor D' x j)
  let C j := zeroCutAnchorCandidates (B := B) L M K slope (fun y => (z.2 y).1) (fun y => (z.2 y).2)
    D j (alignedAncestor D (q+x) j)
  let O' j := (C' j).image fun a => toLex (a - gridCellCorner B x)
  let O j := (C j).image fun a => toLex (a - gridCellCorner B (q+x))
  have hc : gridCellCorner B (q+x) = X + gridCellCorner B x := by
    ext i
    simp [gridCellCorner,X,cellOffset,Pi.add_apply,mul_add]
  have hO j : O' j = O j := by
    ext w
    simp only [O',O,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨X+a,(zeroCutAnchorCandidates_translate (B := B) L M K slope q x z j a).mp ha,?_⟩
      rw [hc,add_sub_add_left_eq_sub]
    · rintro ⟨a,ha,rfl⟩
      have he : X + (-X+a) = a := by abel
      refine ⟨-X+a,(zeroCutAnchorCandidates_translate (B := B) L M K slope q x z j (-X+a)).mpr
        (he.symm ▸ ha),?_⟩
      congr 1
      rw [hc]
      abel
  let chooseAnchor (R : ℕ → Prop) (T : ℕ → Finset (Lex (Site d))) (corner : Site d) :
      Option (ℕ × Site d) :=
    if h : ∃ j, R j then
      let j := Nat.find h
      if hn : (T j).Nonempty then some (j,ofLex ((T j).min' hn) + corner) else none
    else none
  change (chooseAnchor P' O' (gridCellCorner B x)).map (fun a => (a.1,X+a.2)) =
    chooseAnchor P O (gridCellCorner B (q+x))
  have hP : P' = P := funext fun j => propext (hp j)
  rw [hP,show O' = O from funext hO,hc]
  unfold chooseAnchor
  split
  · dsimp only
    split <;> simp [add_left_comm]
  · simp

end LorentzMirror.Homogenization
