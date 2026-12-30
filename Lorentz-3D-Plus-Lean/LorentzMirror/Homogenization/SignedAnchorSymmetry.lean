import LorentzMirror.Homogenization.SignedRetainedBaseSymmetry
import LorentzMirror.Homogenization.SignedHierarchySymmetry
import LorentzMirror.Homogenization.WithinCellAnchorRoutes

open Filter
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

namespace LorentzMirror.Homogenization

variable {B d b : ℕ} [NeZero B] [NeZero b]

/-- The first-retained cell level is invariant. The transformed
lexicographic choice and the transported original choice are both
candidates of that same physical ancestor. -/
theorem zeroCutAnchor_signed_candidates (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) (z : GridDigits b d) (q x y : Site d)
    (L M K h : ℝ) (j k : ℕ)
    (hx : zeroCutAnchor (B := B) L M K h (fun u => (f u).1) (fun u => (f u).2)
      (fun i m => z (i,m)) q = some (j,x))
    (hy : zeroCutAnchor (B := B) L M K h (fun u => (signedMarkedEnvironment B e flip f u).1)
      (fun u => (signedMarkedEnvironment B e flip f u).2) (fun i m => signedGridDigits e flip z (i,m))
      (signedCellName e flip q) = some (k,y)) :
    j = k ∧ signedCellSite B e flip x ∈ zeroCutAnchorCandidates (B := B) L M K h
      (fun u => (signedMarkedEnvironment B e flip f u).1)
      (fun u => (signedMarkedEnvironment B e flip f u).2) (fun i m => signedGridDigits e flip z (i,m))
      k (alignedAncestor (fun i m => signedGridDigits e flip z (i,m)) (signedCellName e flip q) k) := by
  let mark (u : Site d) := (f u).1
  let ω (u : Site d) := (f u).2
  let f' := signedMarkedEnvironment B e flip f
  let mark' (u : Site d) := (f' u).1
  let ω' (u : Site d) := (f' u).2
  let D (i : Fin d) (m : ℕ) := z (i,m)
  let D' (i : Fin d) (m : ℕ) := signedGridDigits e flip z (i,m)
  let base := zeroCutMarkedGridBase (B := B) L M K h mark ω
  let base' := zeroCutMarkedGridBase (B := B) L M K h mark' ω'
  let G := goodAt (L := fun _ => Site d) (alignedTileChildren D) base
  let G' := goodAt (L := fun _ => Site d) (alignedTileChildren D') base'
  let S := signedCellName e flip
  have hb := NeZero.pos b
  have hbase (u : Site d) : base' (S u) ↔ base u := zeroCutMarkedGridBase_signed_iff e flip f u L M K h
  have hG (u : Site d) (m : ℕ) : G' m (alignedAncestor D' (S u) m) ↔ G m (alignedAncestor D u m) := by
    rw [show alignedAncestor D' (S u) m = S (alignedAncestor D u m) from
      alignedAncestor_signedGridDigits e flip z u m]
    exact signedGrid_goodAt_iff e flip z base base' hbase m _
  obtain ⟨hxg,hxmin,hxc,_⟩ :=
    (zeroCutAnchor_some_iff_minimal (B := B) L M K h mark ω D q j x).mp hx
  obtain ⟨hyg,hymin,_,_⟩ :=
    (zeroCutAnchor_some_iff_minimal (B := B) L M K h mark' ω' D' (S q) k y).mp hy
  have he : j = k := by
    apply le_antisymm
    · exact le_of_not_gt (fun hlt => hxmin k hlt (fun m hm => (hG q m).mp (hyg m hm)))
    · exact le_of_not_gt (fun hlt => hymin j hlt (fun m hm => (hG q m).mpr (hxg m hm)))
  subst k
  refine ⟨rfl,?_⟩
  obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hxc
  obtain ⟨hsite,hmark,hline,htower⟩ := Finset.mem_filter.mp hxv
  have hv' : S v ∈ alignedBaseDescendants D' j (alignedAncestor D' (S q) j) := by
    apply (mem_alignedBaseDescendants hb D' j _ _).mpr
    rw [show alignedAncestor D' (S v) j = S (alignedAncestor D v j) from
      alignedAncestor_signedGridDigits e flip z v j,
      show alignedAncestor D' (S q) j = S (alignedAncestor D q j) from
      alignedAncestor_signedGridDigits e flip z q j,
      (mem_alignedBaseDescendants hb D j _ _).mp hv]
  have hsite' : signedCellSite B e flip x ∈ cellSites (gridCellCorner B (S v)) B := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hsite
    exact Finset.mem_image.mpr ⟨signedCellResidue e flip r,Finset.mem_univ _,
      (signedCellSite_gridCellResidue e flip v r).symm⟩
  have hmark' : mark' (signedCellSite B e flip x) = true :=
    (signedMarkedEnvironment_mark (B := B) e flip f x).trans hmark
  have hline' : completeLineAtSite (B := B) (gridCellCorner B (S v))
      (signedCellSite B e flip x) (Nonreturning ω') := by
    have hact (a : State d) : Nonreturning ω' (signedCellState B e flip a) ↔ Nonreturning ω a := by
      constructor
      · intro H m hm he
        exact H m hm ((signedCellState_stateAtInt B e flip f a (m : ℤ)).trans
          (congrArg (signedCellState B e flip) he))
      · intro H m hm he
        exact H m hm ((signedCellState B e flip).injective
          ((signedCellState_stateAtInt B e flip f a (m : ℤ)).symm.trans he))
    obtain ⟨line,a,ha,hcomplete⟩ := hline
    refine ⟨signedCellLine e flip line,signedAxisOffset flip (e line.axis) a,?_,?_⟩
    · rw [← signedCellLine_site,ha]
    · have hl : line ∈ completeMarkedLines B (gridCellCorner B v) (Nonreturning ω) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcomplete⟩
      exact (Finset.mem_filter.mp ((signedCellLine_complete_iff e flip v line
        (Nonreturning ω) (Nonreturning ω') hact).mpr hl)).2
  exact Finset.mem_biUnion.mpr ⟨S v,hv',Finset.mem_filter.mpr
    ⟨hsite',hmark',hline',fun m hm => (hG v m).mpr (htower m hm)⟩⟩

/-- The actual changed lexicographic anchor is compared with the
transported original anchor by a simple word of physical named
intervals in their one common retained ancestor. -/
theorem zeroCutAnchor_signed_comparisonRoute {n : ℕ} (hb : 3 ≤ b)
    (e : Equiv.Perm (Fin (n+3))) (flip : Fin (n+3) → Bool)
    (f : Site (n+3) → Bool × Matching (n+3)) (z : GridDigits b (n+3))
    (q x y : Site (n+3)) (L M K h : ℝ) (hcap : 2*K < B)
    (hsize : K+1 < B) (hpos : 0 < h) (j k : ℕ)
    (hx : zeroCutAnchor (B := B) L M K h (fun u => (f u).1) (fun u => (f u).2)
      (fun i m => z (i,m)) q = some (j,x))
    (hy : zeroCutAnchor (B := B) L M K h (fun u => (signedMarkedEnvironment B e flip f u).1)
      (fun u => (signedMarkedEnvironment B e flip f u).2) (fun i m => signedGridDigits e flip z (i,m))
      (signedCellName e flip q) = some (k,y))
    (hex : ∀ u, ∀ᶠ t in atTop,
      u ∈ digitRootBox B (fun i m => signedGridDigits e flip z (i,m)) t)
    (hstraight : ∀ u, (signedMarkedEnvironment B e flip f u).1 = false →
      (signedMarkedEnvironment B e flip f u).2 = Matching.straight (n+3)) :
    ∃ word, originalRouteEligible (B := B) L M K h
      (signedGridDigits e flip z,signedMarkedEnvironment B e flip f)
      (signedCellName e flip q) (b^k) (signedCellSite B e flip x) y word := by
  have hX := (zeroCutAnchor_signed_candidates e flip f z q x y L M K h j k hx hy).2
  obtain ⟨hg,hY⟩ := zeroCutAnchor_some_retained (B := B) L M K h _ _ _
    (signedCellName e flip q) k y hy
  exact originalSameAncestorRoute_exists hb L M K h hcap hsize hpos
    (signedGridDigits e flip z,signedMarkedEnvironment B e flip f) (signedCellName e flip q)
    (signedCellSite B e flip x) y k hex hstraight hg hX hY

end LorentzMirror.Homogenization
