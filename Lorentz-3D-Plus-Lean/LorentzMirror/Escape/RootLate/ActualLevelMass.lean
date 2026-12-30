import LorentzMirror.Escape.RootLate.RefinedRetainedMass

namespace LorentzMirror.Retention

open LorentzMirror.Moments
open scoped Classical BigOperators

variable {d : ℕ}

theorem physicalTileMass_nonneg (b h : ℕ) (base : Site d → Prop)
    (root : Site d) (j : ℕ) (x : Site d) : 0 ≤ physicalTileMass b h base root j x := by
  induction j generalizing x with
  | zero =>
    unfold physicalTileMass physicalDescendantWeight
    split <;> norm_num
  | succ j ih =>
    unfold physicalTileMass physicalDescendantWeight
    split
    · exact div_nonneg (ih _) (by positivity)
    · exact le_rfl

/-- The actual equal splitting preserves the full unit mass on the
descendant frontier of a retained tile. -/
theorem physicalTileMass_sum_on_frontier {b h : ℕ} (hb : 0 < b) (hsize : 3 ≤ b^d)
    (base : Site d → Prop) (root : Site d) (hroot : physicalTileGood b base h root)
    (j : ℕ) :
    ∑ x : ↥(physicalTileFrontier b h base {root} j),
      physicalTileMass b h base root j x.val = 1 := by
  classical
  let L (k : ℕ) := ↥(physicalTileFrontier b h base {root} k)
  let parent (k : ℕ) : L (k+1) → L k :=
    retainedTileParent hb (physicalTileFrontier b h base {root} k) (physicalChildTest b h base k)
  let start (p : L 0) : ℝ := if p.val = root then 1 else 0
  have hsurj (k : ℕ) : Function.Surjective (parent k) := by
    intro p
    have hhole := physicalTileFrontier_oneBad hb base {root} (by simpa using hroot)
      k p.val p.property
    have he := Finset.card_filter_add_card_filter_not (s := physicalChildren b p.val)
      (p := physicalChildTest b h base k)
    rw [physicalChildren_card] at he
    have hc : 0 < (goodChildren b p.val (physicalChildTest b h base k)).card := by
      change 0 < ((physicalChildren b p.val).filter (physicalChildTest b h base k)).card
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hc
    obtain ⟨hpz, hgood⟩ := Finset.mem_filter.mp hz
    have he := (mem_physicalChildren hb _ _).mp hpz
    let a : L (k+1) := ⟨z, (mem_retainedTileChildren hb _ _ _).mpr ⟨he.symm ▸ p.property,hgood⟩⟩
    exact ⟨a, Subtype.ext he⟩
  have hd (k : ℕ) (x : L k) :
      descendantWeights (L := L) parent start k x = physicalTileMass b h base root k x.val :=
    descendantWeights_eq_physicalDescendantWeight hb base {root}
      (fun y => if y = root then 1 else 0) k x
  change ∑ x : L j, physicalTileMass b h base root j x.val = 1
  simp only [← hd j]
  induction j with
  | zero =>
    let p : L 0 := ⟨root,Finset.mem_singleton_self _⟩
    rw [Finset.sum_eq_single p]
    · simp [descendantWeights, start, p]
    · intro x _ hx
      have hn : x.val ≠ root := fun he => hx (Subtype.ext he)
      simp [descendantWeights, start, hn]
    · simp
  | succ k ih =>
    change ∑ x : L (k+1), refineWeights (parent k) (descendantWeights parent start k) x = 1
    rwa [sum_refineWeights _ _ (hsurj k)]

end LorentzMirror.Retention

namespace LorentzMirror.Moments

open LorentzMirror.Retention
open scoped Classical BigOperators

/-- The mass used by the level-j face dual is supported precisely
within the designated tile's actual retained descendants. The
artificial neighboring root does not add mass to that subtree. -/
theorem retainedLevelFace_mass_support {d b j above : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (root ghost : Site d) (hne : root ≠ ghost)
    (x : ↥(physicalTileFrontier b (j+above) base {root} above)) :
    let good := groundAugmentedGood b (j+above) ghost base
    let localCells := physicalTileFrontier b j good {x.val} j
    let real := physicalTileFrontier b (j+above) base {root} (j+above)
    localCells ⊆ real ∧
      ∀ z ∉ localCells, physicalTileMass b j good x.val j z = 0 := by
  intro good localCells real
  have hmono (k : ℕ) : physicalTileFrontier b (j+above) good {root} k ⊆
      physicalTileFrontier b (j+above) good (insert ghost {root}) k := by
    induction k with
    | zero => exact Finset.subset_insert _ _
    | succ k ih =>
      intro z hz
      have hp := (mem_retainedTileChildren hb _ _ _).mp hz
      exact (mem_retainedTileChildren hb _ _ _).mpr ⟨ih hp.1,hp.2⟩
  have hparents : ({x.val} : Finset (Site d)) ⊆
      physicalTileFrontier b (j+above) good (insert ghost {root}) above := by
    intro z hz
    have hz' := Finset.mem_singleton.mp hz
    subst z
    exact hmono above
      (physicalTileFrontier_mono_base hb (fun _ hx => Or.inl hx) {root} above x.property)
  refine ⟨?_,?_⟩
  · intro z hz
    have hs := (physicalTileFrontier_shift_mem hb good (insert ghost {root}) {x.val}
      above (by omega) hparents j z).1 (by simpa only [Nat.add_sub_cancel] using hz)
    have hx : (tileParent b)^[above] x.val = root := Finset.mem_singleton.mp
      (frontier_ancestor (h := j+above) hb base {root} 0 above (by simpa only [Nat.zero_add] using x.property))
    have hzroot : (tileParent b)^[j+above] z = root := by
      rw [Nat.add_comm j above, Function.iterate_add_apply, Finset.mem_singleton.mp hs.2, hx]
    exact groundAugmentedFrontier_mem_real hb base {root} ghost (j+above) le_rfl z
      (by simpa only [Nat.add_comm above j] using hs.1) (hzroot ▸ hne)
  · intro z hz
    exact physicalDescendantWeight_eq_zero_outside hb good {x.val}
      (fun y => if y = x.val then 1 else 0)
      (fun _ hy => ite_eq_right (fun he => hy (Finset.mem_singleton.mpr he))) j z hz

end LorentzMirror.Moments
