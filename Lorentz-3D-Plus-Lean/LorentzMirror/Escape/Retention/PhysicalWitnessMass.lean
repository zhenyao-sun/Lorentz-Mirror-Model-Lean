import LorentzMirror.Escape.Retention.PhysicalWitnessSplitCurrent

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- Every local parent has its full physical good-child fiber.
The fiber count is independent of the other roots in the support. -/
theorem retainedTileParent_fiber_card {d b : ℕ} (hb : 0 < b)
    (roots : Finset (Site d)) (test : Site d → Prop) (parent : ↥roots) :
    Fintype.card {x // retainedTileParent hb roots test x = parent} =
      (goodChildren b parent.val test).card := by
  classical
  let localChildren := goodChildren b parent.val test
  let full := retainedTileChildren b roots test
  let P := retainedTileParent hb roots test
  let e : {x : ↥full // P x = parent} ≃ ↥localChildren :=
    { toFun := fun x => ⟨x.val.val, by
        have hx := (mem_retainedTileChildren hb roots test x.val.val).mp x.val.property
        have hp : tileParent b x.val.val = parent.val := congrArg Subtype.val x.property
        exact Finset.mem_filter.mpr ⟨(mem_physicalChildren hb _ _).mpr hp,hx.2⟩⟩
      invFun := fun x => by
        obtain ⟨hx,ht⟩ := Finset.mem_filter.mp x.property
        have hp := (mem_physicalChildren hb parent.val x.val).mp hx
        exact ⟨⟨x.val,(mem_retainedTileChildren hb roots test x.val).mpr ⟨hp.symm ▸ parent.property,ht⟩⟩,
          Subtype.ext hp⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- Ambient expression for the mass reaching a tile at depth `k`
from a specified weight on the root level. It uses only physical
parent coordinates and the goodness test at each level. -/
noncomputable def physicalDescendantWeight {d : ℕ} (b h : ℕ) (base : Site d → Prop)
    (initial : Site d → ℝ) : ℕ → Site d → ℝ
  | 0, x => initial x
  | k+1, x => if physicalChildTest b h base k x then
      physicalDescendantWeight b h base initial k (tileParent b x) /
        ((goodChildren b (tileParent b x) (physicalChildTest b h base k)).card : ℝ)
    else 0

/-- A graph-local refined divergence agrees with one ambient mass
expression on every member of the frontier. Thus two constructions
of the same descendant mass can cancel after embedding in the same
fine graph, even if their local root supports differ. -/
theorem descendantWeights_eq_physicalDescendantWeight {d b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (roots : Finset (Site d)) (initial : Site d → ℝ) (k : ℕ)
    (x : ↥(physicalTileFrontier b h base roots k)) :
    let p (j : ℕ) : ↥(physicalTileFrontier b h base roots (j+1)) →
        ↥(physicalTileFrontier b h base roots j) :=
      retainedTileParent hb (physicalTileFrontier b h base roots j) (physicalChildTest b h base j)
    descendantWeights (L := fun j => ↥(physicalTileFrontier b h base roots j)) p (fun y : ↥roots => initial y.val) k x =
      physicalDescendantWeight b h base initial k x.val := by
  intro p
  induction k with
  | zero => rfl
  | succ k ih =>
    have hx := ((mem_retainedTileChildren hb _ _ x.val).mp x.property).2
    change refineWeights (p k) (descendantWeights (L := fun j => ↥(physicalTileFrontier b h base roots j)) p (fun y : ↥roots => initial y.val) k) x =
      physicalDescendantWeight b h base initial (k+1) x.val
    rw [physicalDescendantWeight,ite_eq_left hx]
    unfold refineWeights
    rw [ih (p k x)]
    have he := retainedTileParent_fiber_card hb (physicalTileFrontier b h base roots k)
      (physicalChildTest b h base k) (p k x)
    have hpv : (p k x).val = tileParent b x.val := rfl
    apply congrArg₂ (· / ·)
    · exact congrArg (physicalDescendantWeight b h base initial k) hpv
    · apply congrArg (fun c : ℕ => (c : ℝ))
      have he' := he.trans (congrArg
        (fun y => (goodChildren b y (physicalChildTest b h base k)).card) hpv)
      convert he' using 1
      apply congrArg (@Fintype.card {a // p k a = p k x})
      exact Subsingleton.elim _ _

/-- Changing the indexing from an intermediate height to its
physical parent splits weights in exactly one step. -/
theorem physicalDescendantWeight_from_child_level {d : ℕ} (b h : ℕ)
    (base : Site d → Prop) (initial : Site d → ℝ) (k : ℕ) (hk : k ≤ h)
    (x : Site d) :
    physicalDescendantWeight b (h+1) base initial (k+1) x =
      physicalDescendantWeight b h base
        (physicalDescendantWeight b (h+1) base initial 1) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have he : physicalChildTest b (h+1) base (k+1) = physicalChildTest b h base k := by
      funext y
      apply propext
      unfold physicalChildTest
      have hlt : k+1 < h+1 ↔ k < h := by omega
      have hh : h+1-(k+1+1) = h-(k+1) := by omega
      rw [hlt,hh]
    rw [physicalDescendantWeight,ih (by omega) (tileParent b x),he]
    rfl

/-- The ambient descendant weight vanishes off the good frontier if
the initial weight vanishes off its root support. -/
theorem physicalDescendantWeight_eq_zero_outside {d b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (roots : Finset (Site d)) (initial : Site d → ℝ)
    (hs : ∀ y ∉ roots, initial y = 0) (k : ℕ) (x : Site d)
    (hx : x ∉ physicalTileFrontier b h base roots k) :
    physicalDescendantWeight b h base initial k x = 0 := by
  induction k generalizing x with
  | zero => exact hs x hx
  | succ k ih =>
    rw [physicalDescendantWeight]
    split
    · rename_i htest
      rw [ih _ (fun hh => hx ((mem_retainedTileChildren hb _ _ _).mpr ⟨hh,htest⟩)),zero_div]
    · rfl

/-- Uniform mass on the good children is the first descendant
mass of the good parent, defined at every ambient site. -/
theorem physicalDescendantWeight_point_first {d b h : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (parent x : Site d) :
    physicalDescendantWeight b (h+1) base (fun y => if y = parent then 1 else 0) 1 x =
      (if x ∈ goodChildren b parent (physicalTileGood b base h) then
        1 / ((goodChildren b parent (physicalTileGood b base h)).card : ℝ) else 0) := by
  classical
  rw [physicalDescendantWeight]
  have ht : physicalChildTest b (h+1) base 0 = physicalTileGood b base h := by
    funext y
    simp [physicalChildTest]
  rw [ht]
  change (if physicalTileGood b base h x then
    (if tileParent b x = parent then 1 else 0) /
      ((goodChildren b (tileParent b x) (physicalTileGood b base h)).card : ℝ) else 0) = _
  simp only [goodChildren,Finset.mem_filter,mem_physicalChildren hb]
  by_cases he : tileParent b x = parent <;> by_cases hg : physicalTileGood b base h x <;>
    simp [he,hg]

/-- Descendant splitting is linear on ambient signed weights. -/
theorem physicalDescendantWeight_sub {d : ℕ} (b h : ℕ) (base : Site d → Prop)
    (f g : Site d → ℝ) (k : ℕ) (x : Site d) :
    physicalDescendantWeight b h base (fun y => f y-g y) k x =
      physicalDescendantWeight b h base f k x-physicalDescendantWeight b h base g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [physicalDescendantWeight]
    split
    · rw [ih,sub_div]
    · ring

/-- Unit mass on the good descendants of one physical tile. -/
noncomputable def physicalTileMass {d : ℕ} (b h : ℕ) (base : Site d → Prop)
    (root : Site d) (k : ℕ) (x : Site d) : ℝ :=
  physicalDescendantWeight b h base (fun y => if y = root then 1 else 0) k x

private theorem uniformOn_goodChildren_image {d b : ℕ}
    (test : Site d → Prop) (a c : Site d)
    (x : ↥(goodChildren b a test ∪ goodChildren b c test)) :
    SimpleGraphCurrent.uniformOn ((goodChildren b c test).attach.image
      (fun y => (⟨y.val,Finset.mem_union.mpr (Or.inr y.property)⟩ :
        ↥(goodChildren b a test ∪ goodChildren b c test)))) x =
      if x.val ∈ goodChildren b c test then 1/((goodChildren b c test).card : ℝ) else 0 := by
  classical
  let e (y : ↥(goodChildren b c test)) : ↥(goodChildren b a test ∪ goodChildren b c test) :=
    ⟨y.val,Finset.mem_union.mpr (Or.inr y.property)⟩
  have hinj : Function.Injective e := fun _ _ he =>
    Subtype.ext (congrArg (fun z : ↥(goodChildren b a test ∪ goodChildren b c test) => z.val) he)
  have hmem : x ∈ (goodChildren b c test).attach.image e ↔ x.val ∈ goodChildren b c test := by
    constructor
    · intro hx
      obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
      have hxy : y.val = x.val := congrArg (fun z : ↥(goodChildren b a test ∪ goodChildren b c test) => z.val) he
      exact hxy ▸ y.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x.val,hx⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩
  change SimpleGraphCurrent.uniformOn ((goodChildren b c test).attach.image e) x = _
  unfold SimpleGraphCurrent.uniformOn
  rw [Finset.card_image_of_injective _ hinj,Finset.card_attach]
  by_cases hx : x.val ∈ goodChildren b c test
  · simp [hx,hmem.mpr hx]
  · have hnot : x ∉ (goodChildren b c test).attach.image e := fun h => hx (hmem.mp h)
    simp [hx,hnot]

/-- The refined split current's divergence is the signed sum of two
ambient child masses and twice the good parent's ambient mass.
This identity uses the same ambient coordinates at any depth. -/
theorem TileWitness.Split.current_down_mass {b n h : ℕ} {base : Site (n+3) → Prop}
    {w : TileWitness b base (h+1)} (s : w.Split) (hb : 3 ≤ b) (k : ℕ) (hk : k ≤ h) :
    let good := physicalTileGood b base h
    let roots := goodChildren b w.bad good ∪ goodChildren b w.good good
    let L := positiveTileLevel (physicalTileFrontier b h base roots k)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : L.Edge → ℝ,
      (∀ x : L.Vertex, L.divergence J x =
        physicalTileMass b h base (s.child false).live k x.val +
        physicalTileMass b h base (s.child true).live k x.val -
        2*physicalTileMass b (h+1) base w.good (k+1) x.val) ∧
      L.energy J ≤ η^k*((8*b^(n+3) : ℕ) : ℝ) := by
  classical
  intro good roots L η
  obtain ⟨J,hJ,hE⟩ := s.current_down hb k
  let p (j : ℕ) := retainedTileParent (b := b) (by omega)
    (physicalTileFrontier b h base roots j) (physicalChildTest b h base j)
  refine ⟨J,?_,hE⟩
  intro x
  have hx := hJ x
  have hterm (i : Bool) :
      descendantWeights (L := fun j => ↥(physicalTileFrontier b h base roots j)) p
        (fun y : ↥roots => (if y.val = (s.child i).live then 1 else 0) -
          SimpleGraphCurrent.uniformOn ((goodChildren b w.good good).attach.image
            (fun z => (⟨z.val,Finset.mem_union.mpr (Or.inr z.property)⟩ : ↥roots))) y) k x =
      physicalTileMass b h base (s.child i).live k x.val -
        physicalTileMass b (h+1) base w.good (k+1) x.val := by
    unfold physicalTileMass
    rw [physicalDescendantWeight_from_child_level b h base _ k hk,← physicalDescendantWeight_sub]
    rw [← descendantWeights_eq_physicalDescendantWeight (by omega) base roots _ k x]
    congr 1
    funext y
    have he := uniformOn_goodChildren_image good w.bad w.good y
    rw [physicalDescendantWeight_point_first (by omega),he]
  refine hx.trans ?_
  refine (congrArg₂ (·+·) (hterm false) (hterm true)).trans ?_
  ring

end LorentzMirror.Retention
