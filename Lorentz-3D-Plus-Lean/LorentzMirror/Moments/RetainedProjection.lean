import LorentzMirror.Escape.Retention.PhysicalTileWitness
import LorentzMirror.Moments.JumpDiameter

namespace LorentzMirror.Moments

open LorentzMirror.Retention
open scoped Classical

variable {d : ℕ} (b h : ℕ) (base : Site d → Prop) (roots : Finset (Site d))

/-- Bottom cells in the physical top tile set, prior to deleting holes. -/
abbrev FullBottom := {x : Site d // (tileParent b)^[h] x ∈ roots}

/-- A projection of one bottom cell to a retained cell within a
lowest retained ancestor of its physical location. -/
structure RetainedProjection (x : FullBottom b h roots) where
  level : ℕ
  bounded : level ≤ h
  retainedAncestor : (tileParent b)^[level] x.val ∈ physicalTileFrontier b h base roots (h - level)
  lowest : ∀ j < level, (tileParent b)^[j] x.val ∉ physicalTileFrontier b h base roots (h - j)
  target : physicalTileFrontier b h base roots h
  targetAncestor : (tileParent b)^[level] target.val = (tileParent b)^[level] x.val

private theorem frontier_has_retained_child {b h : ℕ} (hb : 0 < b) (hsize : 3 ≤ b ^ d)
    (base : Site d → Prop) (roots : Finset (Site d))
    (hroot : ∀ x ∈ roots, physicalTileGood b base h x) {k : ℕ}
    {x : Site d} (hx : x ∈ physicalTileFrontier b h base roots k) :
    ∃ y ∈ physicalTileFrontier b h base roots (k + 1), tileParent b y = x := by
  obtain ⟨y, hy, _, _, _, hgood, _⟩ := (physicalChildren_two_good_bad x
    (physicalChildTest b h base k) hsize).1
      (physicalTileFrontier_oneBad hb base roots hroot k x hx)
  have hp := (mem_physicalChildren hb _ _).mp hy
  refine ⟨y, ?_, hp⟩
  change y ∈ retainedTileChildren b (physicalTileFrontier b h base roots k) _
  exact (mem_retainedTileChildren hb _ _ _).mpr ⟨hp ▸ hx, hgood⟩

/-- Every retained ancestor has a retained bottom descendant. The
descendant's iterated physical parent is the specified ancestor. -/
theorem frontier_has_bottom_descendant {b h : ℕ} (hb : 0 < b) (hsize : 3 ≤ b ^ d)
    (base : Site d → Prop) (roots : Finset (Site d))
    (hroot : ∀ x ∈ roots, physicalTileGood b base h x) {k : ℕ} (hk : k ≤ h)
    {x : Site d} (hx : x ∈ physicalTileFrontier b h base roots k) :
    ∃ y ∈ physicalTileFrontier b h base roots h, (tileParent b)^[h - k] y = x := by
  generalize hn : h - k = n
  induction n generalizing k x with
  | zero =>
    have he : k = h := by omega
    subst k
    exact ⟨x, hx, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hpy⟩ := frontier_has_retained_child hb hsize base roots hroot hx
    obtain ⟨z, hz, hpz⟩ := ih (by omega : k + 1 ≤ h) hy (by omega)
    refine ⟨z, hz, ?_⟩
    rw [Function.iterate_succ_apply', hpz]
    exact hpy

/-- Reading physical parents of a retained cell stays within the
retained frontier at the corresponding depth. -/
theorem frontier_ancestor {b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (roots : Finset (Site d)) (k n : ℕ)
    {x : Site d} (hx : x ∈ physicalTileFrontier b h base roots (k + n)) :
    (tileParent b)^[n] x ∈ physicalTileFrontier b h base roots k := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    change x ∈ retainedTileChildren b (physicalTileFrontier b h base roots (k + n))
      (physicalChildTest b h base (k + n)) at hx
    rw [Function.iterate_succ_apply]
    exact ih ((mem_retainedTileChildren hb _ _ _).mp hx).1


/-- Select a retained bottom projection using the given physical good
tests. In a bad child the bottom image is chosen in a good sibling of
that child, since the lowest retained ancestor contains both. -/
noncomputable def retainedProjection {b h : ℕ} (hb : 0 < b) (hsize : 3 ≤ b ^ d)
    (base : Site d → Prop) (roots : Finset (Site d))
    (hroot : ∀ x ∈ roots, physicalTileGood b base h x) (x : FullBottom b h roots) :
    RetainedProjection b h base roots x := by
  let good (j : ℕ) : Prop :=
    j ≤ h ∧ (tileParent b)^[j] x.val ∈ physicalTileFrontier b h base roots (h - j)
  have hex : ∃ j, good j := ⟨h, le_rfl, by simpa [physicalTileFrontier] using x.property⟩
  let j := Nat.find hex
  have hj : good j := Nat.find_spec hex
  let witness := frontier_has_bottom_descendant hb hsize base roots hroot
    (Nat.sub_le h j) hj.2
  let y := witness.choose
  have hy := witness.choose_spec
  refine ⟨j, hj.1, hj.2, ?_, ⟨y, hy.1⟩, ?_⟩
  · intro i hi hmem
    exact Nat.find_min hex hi ⟨hi.le.trans hj.1, hmem⟩
  · have he : h - (h - j) = j := by have := hj.1; omega
    calc
      (tileParent b)^[j] y = (tileParent b)^[h - (h - j)] y :=
        congrArg (fun n => (tileParent b)^[n] y) he.symm
      _ = _ := hy.2

/-- Projection leaves the retained bottom frontier pointwise fixed. -/
theorem RetainedProjection.eq_on_retained {b h : ℕ} {base : Site d → Prop}
    {roots : Finset (Site d)} {x : FullBottom b h roots}
    (q : RetainedProjection b h base roots x)
    (hx : x.val ∈ physicalTileFrontier b h base roots h) : q.target.val = x.val := by
  have hz : q.level = 0 := by
    by_contra! hn
    exact q.lowest 0 (Nat.pos_of_ne_zero hn) (by simpa using hx)
  simpa [hz] using q.targetAncestor

/-- All larger physical ancestors agree between a bottom cell and
its retained projection. -/
theorem RetainedProjection.ancestor_eq {b h : ℕ} {base : Site d → Prop}
    {roots : Finset (Site d)} {x : FullBottom b h roots}
    (q : RetainedProjection b h base roots x) {j : ℕ} (hj : q.level ≤ j) :
    (tileParent b)^[j] q.target.val = (tileParent b)^[j] x.val := by
  rw [show j = j - q.level + q.level by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, q.targetAncestor]

private theorem tileParent_eq_or_adj {b : ℕ} (hb : 0 < b) {x y : Site d}
    (hxy : x = y ∨ (tileGrid d).Adj x y) :
    tileParent b x = tileParent b y ∨ (tileGrid d).Adj (tileParent b x) (tileParent b y) := by
  rcases hxy with rfl | hxy
  · exact Or.inl rfl
  obtain ⟨a, ha | ha⟩ := hxy
  · have hlocal : tileParent b y a = tileParent b x a ∨
        tileParent b y a = tileParent b x a + 1 := by
      have hB : 0 < (b : ℤ) := by exact_mod_cast hb
      have hnear := latticeCellIndex_near (0 : Site d) x y hB a
        (by have := ha.1; omega) (by have := ha.1; omega)
      have hu : tileParent b y a ≤ tileParent b x a + 1 := by
        simpa only [latticeCellIndex, Pi.zero_apply, sub_zero, tileParent] using hnear.2
      have hl : tileParent b x a ≤ tileParent b y a := Int.ediv_le_ediv hB (by have := ha.1; omega)
      omega
    rcases hlocal with h | h
    · exact Or.inl (funext fun i => by
        by_cases hi : i = a
        · simpa [hi] using h.symm
        · simp only [tileParent, ha.2 i hi])
    · exact Or.inr ⟨a, Or.inl ⟨h, fun i hi => by simp only [tileParent, ha.2 i hi]⟩⟩
  · have hlocal : tileParent b x a = tileParent b y a ∨
        tileParent b x a = tileParent b y a + 1 := by
      have hB : 0 < (b : ℤ) := by exact_mod_cast hb
      have hnear := latticeCellIndex_near (0 : Site d) y x hB a
        (by have := ha.1; omega) (by have := ha.1; omega)
      have hu : tileParent b x a ≤ tileParent b y a + 1 := by
        simpa only [latticeCellIndex, Pi.zero_apply, sub_zero, tileParent] using hnear.2
      have hl : tileParent b y a ≤ tileParent b x a := Int.ediv_le_ediv hB (by have := ha.1; omega)
      omega
    rcases hlocal with h | h
    · exact Or.inl (funext fun i => by
        by_cases hi : i = a
        · simpa [hi] using h
        · simp only [tileParent, ha.2 i hi])
    · exact Or.inr ⟨a, Or.inr ⟨h, fun i hi => by simp only [tileParent, ha.2 i hi]⟩⟩

/-- Coarsening an actual nearest-neighbor bond yields a single parent
or two adjacent parents at every scale. -/
theorem tileAncestor_eq_or_adj {b : ℕ} (hb : 0 < b) {x y : Site d}
    (hxy : (tileGrid d).Adj x y) (j : ℕ) :
    (tileParent b)^[j] x = (tileParent b)^[j] y ∨
      (tileGrid d).Adj ((tileParent b)^[j] x) ((tileParent b)^[j] y) := by
  induction j with
  | zero => exact Or.inr hxy
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact tileParent_eq_or_adj hb ih


/-- Every physical ancestor at or above the projection depth is
retained, for both the selected target and the original cell. -/
theorem RetainedProjection.ancestor_mem {b h : ℕ} (hb : 0 < b) {base : Site d → Prop}
    {roots : Finset (Site d)} {x : FullBottom b h roots}
    (q : RetainedProjection b h base roots x) {j : ℕ} (hlo : q.level ≤ j) (hhi : j ≤ h) :
    (tileParent b)^[j] x.val ∈ physicalTileFrontier b h base roots (h - j) := by
  rw [← q.ancestor_eq hlo]
  apply frontier_ancestor hb
  simpa only [Nat.sub_add_cancel hhi] using q.target.property


/-- At positive projection depth the source child fails the actual
retention test, the target child passes it, and they share their
physical parent. -/
theorem RetainedProjection.bad_child_to_good_sibling {b h : ℕ} (hb : 0 < b)
    {base : Site d → Prop} {roots : Finset (Site d)} {x : FullBottom b h roots}
    (q : RetainedProjection b h base roots x) (hpos : 0 < q.level) :
    let k := h - q.level
    let source := (tileParent b)^[q.level - 1] x.val
    let target := (tileParent b)^[q.level - 1] q.target.val
    tileParent b source = tileParent b target ∧
      ¬ physicalChildTest b h base k source ∧ physicalChildTest b h base k target := by
  intro k source target
  have hk : q.level - 1 + 1 = q.level := by omega
  have hk' : k + 1 = h - (q.level - 1) := by
    have hq := q.bounded
    dsimp [k]
    omega
  have hs : tileParent b source = (tileParent b)^[q.level] x.val := by
    change tileParent b ((tileParent b)^[q.level - 1] x.val) = _
    have he := Function.iterate_succ_apply' (tileParent b) (q.level - 1) x.val
    rw [show (q.level - 1).succ = q.level from hk] at he
    exact he.symm
  have ht : tileParent b target = (tileParent b)^[q.level] q.target.val := by
    change tileParent b ((tileParent b)^[q.level - 1] q.target.val) = _
    have he := Function.iterate_succ_apply' (tileParent b) (q.level - 1) q.target.val
    rw [show (q.level - 1).succ = q.level from hk] at he
    exact he.symm
  refine ⟨hs.trans (q.targetAncestor.symm.trans ht.symm), ?_, ?_⟩
  · intro hg
    apply q.lowest (q.level - 1) (by omega)
    change source ∈ physicalTileFrontier b h base roots (h - (q.level - 1))
    rw [← hk']
    apply (mem_retainedTileChildren hb _ _ _).mpr
    exact ⟨by rw [hs]; exact q.retainedAncestor, hg⟩
  · have hmem : target ∈ physicalTileFrontier b h base roots (k + 1) := by
      rw [hk']
      simpa [Nat.sub_add_cancel (show q.level - 1 ≤ h from (Nat.sub_le ..).trans q.bounded)]
        using frontier_ancestor hb base roots (h - (q.level - 1)) (q.level - 1)
          (x := q.target.val) (by
            rw [Nat.sub_add_cancel (show q.level - 1 ≤ h from (Nat.sub_le ..).trans q.bounded)]
            exact q.target.property)
    exact ((mem_retainedTileChildren hb _ _ _).mp hmem).2


/-- The projected ends of a physical grid link belong to the same
or adjacent ancestors at the maximum of their projection depths. -/
theorem RetainedProjection.adjacent_ancestors {b h : ℕ} (hb : 0 < b)
    {base : Site d → Prop} {roots : Finset (Site d)} {x y : FullBottom b h roots}
    (p : RetainedProjection b h base roots x) (q : RetainedProjection b h base roots y)
    (hxy : (tileGrid d).Adj x.val y.val) :
    let j := max p.level q.level
    let a := (tileParent b)^[j] p.target.val
    let c := (tileParent b)^[j] q.target.val
    a = c ∨ (tileGrid d).Adj a c := by
  intro j a c
  have hx : p.level ≤ j := le_max_left _ _
  have hy : q.level ≤ j := le_max_right _ _
  change (tileParent b)^[j] p.target.val = (tileParent b)^[j] q.target.val ∨
    (tileGrid d).Adj ((tileParent b)^[j] p.target.val) ((tileParent b)^[j] q.target.val)
  rw [p.ancestor_eq hx, q.ancestor_eq hy]
  exact tileAncestor_eq_or_adj hb hxy j


/-- Powers of the physical parent map are the signed lattice quotients
at the corresponding ancestor side length. -/
theorem iterate_tileParent_apply (b : ℕ) (x : Site d) (j : ℕ) (i : Fin d) :
    ((tileParent b)^[j] x) i = x i / (b : ℤ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change ((tileParent b)^[j] x) i / (b : ℤ) = _
    rw [ih, Int.ediv_ediv_of_nonneg (pow_nonneg (by positivity) _), pow_succ]

/-- A depth-(j) projection moves any coordinate by less than the
physical ancestor side (b^j), including for negative site indices. -/
theorem RetainedProjection.coordinate_displacement_lt {b h : ℕ} (hb : 0 < b)
    {base : Site d → Prop} {roots : Finset (Site d)} {x : FullBottom b h roots}
    (q : RetainedProjection b h base roots x) (i : Fin d) :
    q.target.val i - x.val i < (b : ℤ)^q.level ∧
      x.val i - q.target.val i < (b : ℤ)^q.level := by
  have hB : 0 < (b : ℤ)^q.level := pow_pos (by exact_mod_cast hb) _
  have h := congrFun q.targetAncestor i
  simp only [iterate_tileParent_apply] at h
  have hxL := Int.ediv_mul_le (x.val i) hB.ne'
  have hxU := Int.lt_ediv_add_one_mul_self (x.val i) hB
  have hyL := Int.ediv_mul_le (q.target.val i) hB.ne'
  have hyU := Int.lt_ediv_add_one_mul_self (q.target.val i) hB
  rw [h] at hyL hyU
  rw [add_mul, one_mul] at hxU hyU
  omega

/-- At bounded projection depth the preimages of a retained site all
lie in one physical ancestor block. This bounds each truncated
grounding multiplicity by the volume of that block. -/
theorem RetainedProjection.fibre_card_le {b h : ℕ} (hb : 0 < b)
    {base : Site d → Prop} {roots : Finset (Site d)}
    (source : Finset (FullBottom b h roots))
    (q : ∀ x : FullBottom b h roots, RetainedProjection b h base roots x)
    (y : Site d) (j : ℕ) :
    (source.filter fun x => (q x).target.val = y ∧ (q x).level ≤ j).card ≤ (b ^ j) ^ d := by
  let fibre := source.filter fun x => (q x).target.val = y ∧ (q x).level ≤ j
  have hB : 0 < (b : ℤ)^j := pow_pos (by exact_mod_cast hb) _
  have h (x : fibre) (i : Fin d) :
      x.val.val i / (b : ℤ)^j = y i / (b : ℤ)^j := by
    obtain ⟨he, hl⟩ := (Finset.mem_filter.mp x.property).2
    have ha := congrFun ((q x.val).ancestor_eq hl) i
    rw [he, iterate_tileParent_apply, iterate_tileParent_apply] at ha
    exact ha.symm
  let offset (x : fibre) (i : Fin d) : Fin (b ^ j) :=
    ⟨(x.val.val i - y i / (b : ℤ)^j * (b : ℤ)^j).toNat, by
      have hU := Int.lt_ediv_add_one_mul_self (x.val.val i) hB
      rw [h x i, add_mul, one_mul] at hU
      have hc : ((b ^ j : ℕ) : ℤ) = (b : ℤ)^j := by push_cast; rfl
      omega⟩
  have hOffset (x : fibre) (i : Fin d) :
      (offset x i).val = (x.val.val i - y i / (b : ℤ)^j * (b : ℤ)^j).toNat := rfl
  have hinj : Function.Injective offset := by
    intro x z he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi := congrArg Fin.val (congrFun he i)
    rw [hOffset, hOffset] at hi
    have hxL := Int.ediv_mul_le (x.val.val i) hB.ne'
    have hzL := Int.ediv_mul_le (z.val.val i) hB.ne'
    rw [h x i] at hxL
    rw [h z i] at hzL
    omega
  simpa only [fibre, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective offset hinj

end LorentzMirror.Moments
