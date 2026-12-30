import LorentzMirror.Escape.RootLate.PhysicalFirstArm
import LorentzMirror.Escape.RootLate.LongRootPhysicalBlock

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

/-- Reversing an index direction does not change the physical cell. -/
theorem gridRegion_orientation_eq (low : Site d) (sign sign' : Fin d → Bool) (B : ℕ) :
    gridRegion low sign B = gridRegion low sign' B := by
  have incl (a b : Fin d → Bool) : gridRegion low a B ⊆ gridRegion low b B := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    let y (i : Fin d) := if a i = b i then x i else (x i).rev
    apply Finset.mem_image.mpr
    refine ⟨y,Finset.mem_univ _,?_⟩
    funext i
    have hx : (x i).val < B := (x i).isLt
    cases ha : a i <;> cases hb : b i <;> simp [gridSite,y,ha,hb,Fin.val_rev] <;> omega
  exact Finset.Subset.antisymm (incl sign sign') (incl sign' sign)

noncomputable def LongRootBox.reorient (Q : LongRootBox d B) (sign : Fin d → Bool) :
    LongRootBox d B where
  low := Q.low
  sign := sign
  exterior := Q.exterior
  keep := Q.keep
  start := (⟨Q.start.1.val,by rw [gridRegion_orientation_eq Q.low sign Q.sign]; exact Q.start.1.property⟩,Q.start.2)
  root := Q.root
  lo := Q.lo
  hi := Q.hi
  keepsInterior := fun z hz => Q.keepsInterior z
    (gridRegion_orientation_eq Q.low sign Q.sign B ▸ hz)
  coordinateBox := fun z => by rw [gridRegion_orientation_eq Q.low sign Q.sign B]; exact Q.coordinateBox z
  rootBond := Q.rootBond
  width := Q.width
  positive := Q.positive

theorem groundSites_card_eq (hB : 0 < B) (j : Fin d) (arms : Finset (Row hB j)) :
    (RoutedRows.groundSites hB j arms).card = arms.card*B := by
  let e := rowEquiv hB j
  let S := RoutedRows.groundSites hB j arms
  have he : S.map e.toEmbedding = arms ×ˢ (Finset.univ : Finset (Fin B)) := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp h
      change e y = x at he
      exact Finset.mem_product.mpr ⟨he ▸ (Finset.mem_filter.mp hy).2,Finset.mem_univ _⟩
    · intro h
      refine Finset.mem_map.mpr ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        e.apply_symm_apply x⟩
      change (e (e.symm x)).1 ∈ arms
      simpa only [e.apply_symm_apply] using (Finset.mem_product.mp h).1
  have hh := congrArg Finset.card he
  simpa only [Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin] using hh

/-- In a fixed signed coordinate chart, every killed port of the
outward direction is located at the far end of its unique row. -/
theorem killedPort_row_end (Q : LongRootBox d B) (j : Fin d) (x : Grid d B)
    (hkill : (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move (x,(j,Q.sign j)) = none) :
    x = rowPoint Q.positive j
      ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).order j)
      (rowEquiv Q.positive j x).1 ⟨B-1,by have := Q.positive; omega⟩ := by
  have hlast : (x j).val = B-1 := by
    by_contra! h
    have hx : (x j).val+1 < B := by have := (x j).isLt; omega
    rw [gridExteriorLinks_interior Q.low Q.sign Q.exterior Q.keep Q.keepsInterior x j hx] at hkill
    cases hkill
  funext i
  by_cases hi : i = j
  · rw [hi]
    simpa [rowPoint,routedPhysicalGrid] using (show x j = (⟨B-1,by have := Q.positive; omega⟩ : Fin B)
      from Fin.ext hlast)
  · simp [rowPoint,rowEquiv,Function.update_of_ne hi]

/-- Distinct physical killed ports pointing in one signed direction
give equally many distinct grounded rows and B sites per row. -/
theorem physicalKilledFace_rows (Q : LongRootBox d B) (j : Fin d)
    (sites : Finset ↥(gridRegion Q.low Q.sign B))
    (hkill : ∀ x ∈ sites,
      physicalRouteWithin (gridRegion Q.low Q.sign B) Q.exterior Q.keep (x,(j,Q.sign j)) = none) :
    ∃ arms : Finset (Row Q.positive j), arms.card = sites.card ∧
      (∀ r ∈ arms, (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move
        (rowPoint Q.positive j
          ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).order j)
          r ⟨B-1,by have := Q.positive; omega⟩,
          ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).port j).opposite)
          = none) ∧ (RoutedRows.groundSites Q.positive j arms).card = sites.card*B := by
  let e := gridSiteEquiv (B := B) Q.low Q.sign
  let f (x : ↥(gridRegion Q.low Q.sign B)) := (rowEquiv Q.positive j (e.symm x)).1
  let arms := sites.image f
  have hk (x : ↥(gridRegion Q.low Q.sign B)) (hx : x ∈ sites) :
      (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move (e.symm x,(j,Q.sign j)) = none := by
    change (physicalRouteWithin _ Q.exterior Q.keep (e (e.symm x),(j,Q.sign j))).map _ = _
    rw [e.apply_symm_apply,hkill x hx]
    rfl
  have hend (x : ↥(gridRegion Q.low Q.sign B)) (hx : x ∈ sites) :=
    killedPort_row_end Q j (e.symm x) (hk x hx)
  have hc : arms.card = sites.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    apply e.symm.injective
    rw [hend x hx,hend y hy]
    exact congrArg (fun r => rowPoint Q.positive j
      ((routedPhysicalGrid Q.positive Q.low Q.sign Q.exterior Q.keep Q.keepsInterior).order j)
      r ⟨B-1,by have := Q.positive; omega⟩) he
  refine ⟨arms,hc,?_,by rw [groundSites_card_eq,hc]⟩
  intro r hr
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
  have hh := hk x hx
  change (gridExteriorLinks Q.low Q.sign Q.exterior Q.keep).move
    (rowPoint Q.positive j (Equiv.refl _) (f x) ⟨B-1,_⟩,(j,!!Q.sign j)) = _
  rw [Bool.not_not]
  have he := hend x hx
  change e.symm x = rowPoint Q.positive j (Equiv.refl _) (f x) ⟨B-1,_⟩ at he
  rw [← he]
  exact hh

private theorem physicalRouteWithin_none_of_same_region {r r' : Finset (Site d)}
    (he : r = r') (ω : Environment d) (keep : Set (Site d))
    (a : GridState r) (b : GridState r') (ha : outState r a = outState r' b)
    (hn : physicalRouteWithin r ω keep a = none) : physicalRouteWithin r' ω keep b = none := by
  subst r'
  have hab : a = b := Prod.ext (Subtype.ext (congrArg Prod.fst ha))
    (congrArg (fun q : State d => q.2) ha)
  rwa [← hab]

/-- Counting all killed ports costs only the number of signed faces.
The chosen chart is reoriented to put the selected face at its far
end, with no change to its physical exterior, root, or cell. -/
theorem killedPorts_choose_face (Q : LongRootBox d B) (hd : 0 < d) :
    let r := gridRegion Q.low Q.sign B
    let all := Finset.univ.filter
      (fun a : GridState r => physicalRouteWithin r Q.exterior Q.keep a = none)
    ∃ v : Port d, ∃ arms : Finset (Row Q.positive v.1),
      let sign := Function.update Q.sign v.1 v.2
      let Q' := Q.reorient sign
      all.card ≤ Fintype.card (Port d)*arms.card ∧
      (∀ u ∈ arms, (gridExteriorLinks Q'.low Q'.sign Q'.exterior Q'.keep).move
        (rowPoint Q'.positive v.1
          ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).order v.1)
          u ⟨B-1,by have := Q.positive; omega⟩,
          ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).port v.1).opposite)
          = none) ∧ (RoutedRows.groundSites Q'.positive v.1 arms).card = arms.card*B := by
  intro r all
  let family (v : Port d) := all.filter fun a => a.2 = v
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image (Finset.univ : Finset (Port d))
    (fun v => (family v).card) ⟨Port.first hd,Finset.mem_univ _⟩
  let sign := Function.update Q.sign v.1 v.2
  let Q' := Q.reorient sign
  let r' := gridRegion Q'.low Q'.sign B
  have hr : r = r' := gridRegion_orientation_eq Q.low Q.sign sign B
  let g : GridState r → ↥r' := fun a => ⟨a.1.val,hr ▸ a.1.property⟩
  let sites := (family v).image g
  have hp : (v.1,Q'.sign v.1) = v := by
    change (v.1,Function.update Q.sign v.1 v.2 v.1) = v
    rw [Function.update_self]
  have hsites : sites.card = (family v).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact Prod.ext (Subtype.ext (congrArg (fun z : ↥r' => z.val) he))
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hk (x : ↥r') (hx : x ∈ sites) :
      physicalRouteWithin r' Q'.exterior Q'.keep (x,(v.1,Q'.sign v.1)) = none := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hport := (Finset.mem_filter.mp ha).2
    apply physicalRouteWithin_none_of_same_region hr Q.exterior Q.keep a _
    · rw [hp]
      exact Prod.ext rfl hport
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  obtain ⟨arms,hcard,hkill,hground⟩ := physicalKilledFace_rows Q' v.1 sites hk
  refine ⟨v,arms,?_,hkill,by rw [hground,hcard]⟩
  calc
    all.card = ∑ u : Port d, (family u).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _u : Port d, (family v).card := Finset.sum_le_sum hv
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,hsites,Nat.cast_id]

/-- The number of distinct actual paths at the kinetic scale provides
exactly the killed-row lower bound used by the fixed-exterior lemma. -/
theorem killedRows_density_of_terminals (Q : LongRootBox d B) (hd : 0 < d)
    (outer : Finset (Site d)) (ω : Environment d) (hkeep : Q.keep = (↑outer : Set (Site d)))
    (hagree : ∀ z ∉ gridRegion Q.low Q.sign B, Q.exterior z = ω z)
    {I : Type*} [Fintype I] (s : I ↪ BoxTerminal outer ∅)
    (hvisit : ∀ i, ∃ m ≤ terminalLength ω (keptBonds_finite outer ∅) (s i).val,
      (stateAt ω (s i).val.val m).1 ∈ gridRegion Q.low Q.sign B)
    (p κ : ℝ) (hp : 0 < p)
    (hcount : (Fintype.card (Port d):ℝ)*κ*(B:ℝ)^(d-1)/(p*B) ≤ Fintype.card I) :
    ∃ v : Port d, ∃ arms : Finset (Row Q.positive v.1),
      let Q' := Q.reorient (Function.update Q.sign v.1 v.2)
      (∀ u ∈ arms, (gridExteriorLinks Q'.low Q'.sign Q'.exterior Q'.keep).move
        (rowPoint Q'.positive v.1
          ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).order v.1)
          u ⟨B-1,by have := Q.positive; omega⟩,
          ((routedPhysicalGrid Q'.positive Q'.low Q'.sign Q'.exterior Q'.keep Q'.keepsInterior).port v.1).opposite)
          = none) ∧
      (κ/(p*B))*Fintype.card (Grid d B) ≤ (RoutedRows.groundSites Q'.positive v.1 arms).card := by
  have hbox : gridRegion Q.low Q.sign B ⊆ outer := by
    intro z hz
    have hh := Q.keepsInterior z hz
    rw [hkeep] at hh
    exact hh
  have hports := boxTerminals_killedPorts_card (gridRegion Q.low Q.sign B) outer ω Q.exterior s
    hagree hbox hvisit
  rw [← hkeep] at hports
  obtain ⟨v,arms,hface,hkill,hground⟩ := killedPorts_choose_face Q hd
  refine ⟨v,arms,hkill,?_⟩
  rw [hground,Nat.cast_mul]
  have hc : (Fintype.card I : ℝ) ≤ (Fintype.card (Port d):ℝ)*arms.card := by
    exact_mod_cast hports.trans hface
  have hv : (0:ℝ) < Fintype.card (Port d) := by
    haveI : Nonempty (Port d) := ⟨Port.first hd⟩
    exact_mod_cast Fintype.card_pos (α := Port d)
  have hA : κ*(B:ℝ)^(d-1)/(p*B) ≤ arms.card := by
    apply le_of_mul_le_mul_left _ hv
    calc
      _ = (Fintype.card (Port d):ℝ)*κ*(B:ℝ)^(d-1)/(p*B) := by ring
      _ ≤ _ := hcount.trans hc
  have hb : 0 < (B:ℝ) := by exact_mod_cast Q.positive
  have hd' : d-1+1 = d := by omega
  have hcard : (Fintype.card (Grid d B):ℝ) = (B:ℝ)^d := by simp [Grid]
  rw [hcard,show (B:ℝ)^d = (B:ℝ)^(d-1)*B by rw [← pow_succ,hd']]
  have hx := mul_le_mul_of_nonneg_right hA hb.le
  rwa [show κ*(B:ℝ)^(d-1)/(p*B)*B = κ/(p*B)*((B:ℝ)^(d-1)*B) by ring] at hx

end LorentzMirror.Escape.RootLate
