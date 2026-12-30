import LorentzMirror.Homogenization.RareRoot.AnchorExistence
import Mathlib.Order.PiLex

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments CutVolume

variable {d B b : ℕ} [NeZero B]

/-- Finite base-cell support of an aligned ancestor in the actual
common digit hierarchy. -/
noncomputable def alignedBaseDescendants (digits : Fin d → ℕ → Fin b) :
    ℕ → Site d → Finset (Site d)
  | 0, x => {x}
  | j+1, x => (alignedTileChildren digits j x).biUnion (alignedBaseDescendants digits j)

theorem mem_alignedBaseDescendants (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (j : ℕ) (x q : Site d) :
    q ∈ alignedBaseDescendants digits j x ↔ alignedAncestor digits q j = x := by
  induction j generalizing x with
  | zero => simp [alignedBaseDescendants,alignedAncestor]
  | succ j ih =>
    simp only [alignedBaseDescendants,Finset.mem_biUnion,ih,mem_alignedTileChildren hb,alignedAncestor]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact hc
    · exact fun h => ⟨alignedAncestor digits q j,h,rfl⟩

theorem gridCellIndex_of_cellSites_mem (q x : Site d)
    (hx : x ∈ cellSites (gridCellCorner B q) B) : gridCellIndex B x = q := by
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
  funext j
  have hB : (0 : ℤ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have hr : ((r j).val : ℤ) < B := by exact_mod_cast (r j).isLt
  change ((B : ℤ) * q j + (r j).val) / B = q j
  rw [add_comm, mul_comm (B : ℤ), Int.add_mul_ediv_right _ _ hB.ne',
    Int.ediv_eq_zero_of_lt (by positivity) hr, zero_add]

variable (lineCap trailCap incompleteCap expansion : ℝ)
  (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)

local notation "baseGood" => zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω
local notation "good" => goodAt (L := fun _ => Site d) (alignedTileChildren digits) baseGood

/-- Marked, complete-line anchor candidates with every descendant
level retained up through the selected ancestor. -/
noncomputable def zeroCutAnchorCandidates (j : ℕ) (x : Site d) : Finset (Site d) :=
  (alignedBaseDescendants digits j x).biUnion fun q =>
    (cellSites (gridCellCorner B q) B).filter fun a =>
      mark a = true ∧ completeLineAtSite (B := B) (gridCellCorner B q) a (Nonreturning ω) ∧
        ∀ k ≤ j, good k (alignedAncestor digits q k)

theorem zeroCutAnchorCandidates_nonempty (hb : 0 < b) (hsize : 2 ≤ b ^ d)
    (i j : Fin d) (hij : i ≠ j) (hcap : incompleteCap + 1 < B) (hexp : 0 < expansion)
    (m : ℕ) (x : Site d) (hg : good m x) :
    (zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap expansion mark ω digits m x).Nonempty := by
  obtain ⟨q,hq,hchain⟩ := goodAlignedAncestor_has_base hb hsize digits baseGood m x hg
  have hbase : baseGood q := hchain 0 (Nat.zero_le _)
  obtain ⟨a,ha,hm,hl⟩ := markedCellGood_has_core_mark i j hij lineCap trailCap incompleteCap expansion
    hcap hexp mark (markedCellTriple B (gridCellCorner B q)) (gridCellCorner B q) (Nonreturning ω) hbase
  refine ⟨a,Finset.mem_biUnion.mpr ⟨q,(mem_alignedBaseDescendants hb digits m x q).mpr hq,?_⟩⟩
  exact Finset.mem_filter.mpr ⟨ha,hm,hl,hchain⟩

theorem alignedAncestor_eq_above (q r : Site d) {k l : ℕ} (hkl : k ≤ l)
    (h : alignedAncestor digits q k = alignedAncestor digits r k) :
    alignedAncestor digits q l = alignedAncestor digits r l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hl ih => simp only [alignedAncestor,ih]

/-- A candidate at a retained ancestor is an actual infinite uncut
core vertex. The high-level tests are inherited from that ancestor. -/
theorem zeroCutAnchorCandidates_subset_core (hb : 0 < b) (q : Site d) (m : ℕ)
    (hhigh : ∀ k ≥ m, good k (alignedAncestor digits q k)) :
    (zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap expansion mark ω digits m
      (alignedAncestor digits q m) : Set (Site d)) ⊆
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨has,hm,hl,hchain⟩ := Finset.mem_filter.mp ha
  have he : gridCellIndex B a = r := gridCellIndex_of_cellSites_mem r a has
  have hsame := (mem_alignedBaseDescendants hb digits m _ r).mp hr
  change mark a = true ∧ (∀ k, good k (alignedAncestor digits (gridCellIndex B a) k)) ∧
    completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B a)) a (Nonreturning ω)
  rw [he]
  exact ⟨hm, fun k => (le_total k m).elim (hchain k) (fun hk => by
    rw [alignedAncestor_eq_above digits r q hk hsame]
    exact hhigh k hk),hl⟩

/-- The first retained ancestor and the least relative lexicographic
core mark are chosen from the actual infinite uncut hierarchy. -/
noncomputable def zeroCutAnchor (q : Site d) : Option (ℕ × Site d) :=
  if h : ∃ m, ∀ k ≥ m, good k (alignedAncestor digits q k) then
    let m := Nat.find h
    let candidates := zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap expansion
      mark ω digits m (alignedAncestor digits q m)
    let ordered := candidates.image fun a => toLex (a - gridCellCorner B q)
    if hn : ordered.Nonempty then
      some (m,ofLex (ordered.min' hn) + gridCellCorner B q)
    else none
  else none

/-- A reported anchor supplies its actual retained chain and
candidate membership at the reported height. -/
theorem zeroCutAnchor_some_retained (q : Site d) (m : ℕ) (a : Site d)
    (ha : zeroCutAnchor (B := B) lineCap trailCap incompleteCap expansion mark ω digits q = some (m,a)) :
    (∀ k ≥ m, good k (alignedAncestor digits q k)) ∧
    a ∈ zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      m (alignedAncestor digits q m) := by
  by_cases h : ∃ m, ∀ k ≥ m, good k (alignedAncestor digits q k)
  · let j := Nat.find h
    let candidates := zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap
      expansion mark ω digits j (alignedAncestor digits q j)
    let ordered := candidates.image fun x => toLex (x - gridCellCorner B q)
    unfold zeroCutAnchor at ha
    rw [dite_eq_left h] at ha
    change (if hn : ordered.Nonempty then some (j,ofLex (ordered.min' hn) + gridCellCorner B q)
      else none) = some (m,a) at ha
    by_cases hn : ordered.Nonempty
    · rw [dite_eq_left hn,Option.some.injEq,Prod.mk.injEq] at ha
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (ordered.min'_mem hn)
      have hxa : x = a := by
        rw [← ha.2,← he]
        exact (sub_add_cancel _ _).symm
      refine ⟨ha.1 ▸ Nat.find_spec h,?_⟩
      exact ha.1 ▸ (hxa ▸ hx)
    · simp [hn] at ha
  · simp [zeroCutAnchor,h] at ha

/-- The actual anchor readout is characterized by its least retained
height and its least translation-relative candidate. -/
theorem zeroCutAnchor_some_iff_minimal (q : Site d) (m : ℕ) (a : Site d) :
    let passed (k : ℕ) := ∀ j ≥ k, good j (alignedAncestor digits q j)
    let candidates (k : ℕ) := zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap
      expansion mark ω digits k (alignedAncestor digits q k)
    let wt (x : Site d) := toLex (x-gridCellCorner B q)
    zeroCutAnchor (B := B) lineCap trailCap incompleteCap expansion mark ω digits q = some (m,a) ↔
      passed m ∧ (∀ k < m, ¬ passed k) ∧ a ∈ candidates m ∧
        ∀ x ∈ candidates m, wt a ≤ wt x := by
  intro passed candidates wt
  by_cases hs : ∃ k, passed k
  · let j := Nat.find hs
    have hj : passed j := Nat.find_spec hs
    have hj' (k : ℕ) (hk : k < j) : ¬ passed k := Nat.find_min hs hk
    let ordered := (candidates j).image wt
    by_cases hn : ordered.Nonempty
    · let c := ofLex (ordered.min' hn) + gridCellCorner B q
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (ordered.min'_mem hn)
      have hcx : c = x := by
        change ofLex (ordered.min' hn) + gridCellCorner B q = x
        rw [← he]
        exact sub_add_cancel _ _
      have hc : c ∈ candidates j := hcx.symm ▸ hx
      have hwt : wt c = ordered.min' hn := hcx.symm ▸ he
      have hmin (x : Site d) (hx : x ∈ candidates j) : wt c ≤ wt x := by
        rw [hwt]
        exact ordered.min'_le _ (Finset.mem_image_of_mem wt hx)
      have hcall : zeroCutAnchor (B := B) lineCap trailCap incompleteCap expansion mark ω digits q =
          some (j,c) := by
        unfold zeroCutAnchor
        rw [dite_eq_left hs]
        exact dite_eq_left hn
      rw [hcall,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨hj,hj',hc,hmin⟩
      · rintro ⟨hm,hm',ha,ha'⟩
        have hjm : j = m := le_antisymm (Nat.find_min' hs hm) (by
          by_contra! h
          exact hm' j h hj)
        subst m
        have he : wt c = wt a := le_antisymm (hmin a ha) (ha' c hc)
        have hd : c - gridCellCorner B q = a - gridCellCorner B q := toLex.injective he
        exact ⟨rfl,(sub_add_cancel c _).symm.trans
          ((congrArg (fun t => t + gridCellCorner B q) hd).trans (sub_add_cancel a _))⟩
    · have hnone : zeroCutAnchor (B := B) lineCap trailCap incompleteCap expansion mark ω digits q =
          none := by
        unfold zeroCutAnchor
        rw [dite_eq_left hs]
        exact dite_eq_right hn
      rw [hnone]
      constructor
      · simp
      · rintro ⟨hm,hm',ha,_⟩
        have hjm : j = m := le_antisymm (Nat.find_min' hs hm) (by
          by_contra! h
          exact hm' j h hj)
        subst m
        exact (hn ⟨_,Finset.mem_image_of_mem wt ha⟩).elim
  · have hnone : zeroCutAnchor (B := B) lineCap trailCap incompleteCap expansion mark ω digits q =
        none := dite_eq_right hs
    rw [hnone]
    constructor
    · simp
    · rintro ⟨hm,_,_,_⟩
      exact (hs ⟨m,hm⟩).elim

theorem zeroCutAnchor_exists (hb : 0 < b) (hsize : 2 ≤ b ^ d)
    (i j : Fin d) (hij : i ≠ j) (hcap : incompleteCap + 1 < B) (hexp : 0 < expansion)
    (q : Site d) (h : ∃ m, ∀ k ≥ m, good k (alignedAncestor digits q k)) :
    ∃ m a, zeroCutAnchor (B := B) lineCap trailCap incompleteCap expansion mark ω digits q = some (m,a) ∧
      m = Nat.find h ∧
      a ∈ zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits := by
  let m := Nat.find h
  have hg := Nat.find_spec h
  let candidates := zeroCutAnchorCandidates (B := B) lineCap trailCap incompleteCap expansion
    mark ω digits m (alignedAncestor digits q m)
  let ordered := candidates.image fun a => toLex (a - gridCellCorner B q)
  have hn : ordered.Nonempty :=
    (zeroCutAnchorCandidates_nonempty lineCap trailCap incompleteCap expansion mark ω digits
      hb hsize i j hij hcap hexp m (alignedAncestor digits q m) (hg m le_rfl)).image _
  let a := ofLex (ordered.min' hn) + gridCellCorner B q
  refine ⟨m,a,?_,rfl,?_⟩
  · unfold zeroCutAnchor
    rw [dite_eq_left h]
    change (if hz : ordered.Nonempty then _ else none) = _
    rw [dite_eq_left hn]
  · apply zeroCutAnchorCandidates_subset_core lineCap trailCap incompleteCap expansion mark ω digits
      hb q m hg
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (ordered.min'_mem hn)
    have hax : a = x := by
      change ofLex (ordered.min' hn) + gridCellCorner B q = x
      rw [← he]
      exact sub_add_cancel _ _
    change a ∈ candidates
    rwa [hax]

end LorentzMirror.Homogenization
