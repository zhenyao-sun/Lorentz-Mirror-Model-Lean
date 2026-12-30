import LorentzMirror.Escape.RootLate.PhysicalRouting

namespace LorentzMirror.Escape.RootLate

open Retention
open scoped Classical

variable {d B : ℕ}

def gridSite (low : Site d) (forward : Fin d → Bool) (x : Grid d B) : Site d :=
  fun i => low i + if forward i then ((x i).val : ℤ) else (B-1:ℤ)-(x i).val

private theorem gridSite_injective (low : Site d) (forward : Fin d → Bool) :
    Function.Injective (gridSite (B := B) low forward) := by
  intro x y h
  funext i
  have hh := congrFun h i
  apply Fin.ext
  change low i + (if forward i then ((x i).val:ℤ) else (B-1:ℤ)-(x i).val) =
    low i + (if forward i then ((y i).val:ℤ) else (B-1:ℤ)-(y i).val) at hh
  by_cases hsign : forward i = true
  · rw [ite_eq_left hsign,ite_eq_left hsign] at hh
    omega
  · rw [ite_eq_right hsign,ite_eq_right hsign] at hh
    omega

noncomputable def gridRegion (low : Site d) (forward : Fin d → Bool) (B : ℕ) : Finset (Site d) :=
  Finset.univ.image (gridSite (B := B) low forward)

noncomputable def gridSiteEquiv (low : Site d) (forward : Fin d → Bool) :
    Grid d B ≃ ↥(gridRegion low forward B) :=
  Equiv.ofBijective (fun x => ⟨gridSite low forward x,Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ⟨fun a b h => gridSite_injective low forward (congrArg Subtype.val h),
      by
        intro x
        obtain ⟨y,_,h⟩ := Finset.mem_image.mp x.property
        exact ⟨y,Subtype.ext h⟩⟩

@[simp] theorem gridSiteEquiv_val (low : Site d) (forward : Fin d → Bool) (x : Grid d B) :
    ((gridSiteEquiv low forward) x).val = gridSite low forward x := rfl

/-- Transfer the concrete physical exterior links to oriented coordinate
indices, without altering any of the port labels. -/
noncomputable def gridExteriorLinks (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) : ExteriorLinks (Grid d B) d where
  move x :=
    (physicalRouteWithin (gridRegion low forward B) ω keep ((gridSiteEquiv low forward) x.1,x.2)).map
      (fun y => ((gridSiteEquiv low forward).symm y.1,y.2))
  injective_on_live := by
    intro a b z ha hb
    let e := Equiv.prodCongr (gridSiteEquiv (B := B) low forward) (Equiv.refl (Port d))
    change Option.map e.symm (physicalRouteWithin _ ω keep (e a)) = some z at ha
    change Option.map e.symm (physicalRouteWithin _ ω keep (e b)) = some z at hb
    have he₁ := congrArg (Option.map e) ha
    have he₂ := congrArg (Option.map e) hb
    rw [Option.map_map,Equiv.self_comp_symm,Option.map_id_fun] at he₁ he₂
    exact e.injective (physicalRouteWithin_injective_live _ _ keep he₁ he₂)

/-- Adjacent sites in the oriented grid are exactly the original unit
physical bond. This works for either sign of the coordinate row. -/
theorem gridSite_step (low : Site d) (forward : Fin d → Bool)
    (x : Grid d B) (j : Fin d) (h : (x j).val+1 < B) :
    gridSite low forward (Function.update x j ⟨(x j).val+1,h⟩) =
      gridSite low forward x + (Port.displacement (j,forward j)) := by
  funext i
  by_cases hi : i = j
  · subst i
    by_cases hb : forward j = true
    · simp [gridSite,Port.displacement,hb]
      <;> ring
    · have hb' := Bool.eq_false_of_not_eq_true hb
      simp [gridSite,Port.displacement,hb']
      <;> ring
  · simp [gridSite,Port.displacement,Function.update_of_ne hi,hi]

theorem gridExteriorLinks_interior (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (x : Grid d B) (j : Fin d) (h : (x j).val+1 < B) :
    (gridExteriorLinks low forward ω keep).move (x,(j,forward j)) =
      some (Function.update x j ⟨(x j).val+1,h⟩,(j,!(forward j))) := by
  let e := gridSiteEquiv (B := B) low forward
  let x' : Grid d B := Function.update x j ⟨(x j).val+1,h⟩
  let a : ↥(gridRegion low forward B) × Port d := (e x,(j,forward j))
  have he : nextIncoming ω (a.1.val,a.2) 0 = ((e x').val,(j,!(forward j))) := by
    exact Prod.ext (gridSite_step low forward x j h).symm rfl
  have hx : (nextIncoming ω (a.1.val,a.2) 0).1 ∈ gridRegion low forward B := by
    rw [he]
    exact (e x').property
  have hr := physicalRouteWithin_interior (gridRegion low forward B) ω keep hkeep a hx
  have hr' : physicalRouteWithin (gridRegion low forward B) ω keep a =
      some (e x',(j,!(forward j))) := by
    rw [hr]
    apply congrArg some
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (congrArg (fun z : State d => z.2) he)
  change Option.map (fun y => (e.symm y.1,y.2)) (physicalRouteWithin _ ω keep a) = _
  rw [hr']
  simp [x']

/-- The signed row hypotheses used by the verified fresh survival bound
hold for the actual physical routing of the finite box. -/
noncomputable def routedPhysicalGrid (hB : 0 < B) (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep) :
    RoutedRows (gridExteriorLinks low forward ω keep) hB where
  order _ := Equiv.refl _
  port j := (j,!(forward j))
  live j r k hk := by
    change (gridExteriorLinks low forward ω keep).move
      (Function.update r.val j k,(j,!!(forward j))) =
      some (Function.update r.val j ⟨k.val+1,hk⟩,(j,!(forward j)))
    simp only [Bool.not_not]
    have hh : ((Function.update r.val j k) j).val+1 < B := by simpa using hk
    simpa [Function.update_idem] using gridExteriorLinks_interior low forward ω keep hkeep
      (Function.update r.val j k) j hh

/-- An actual terminal arm on the box face gives a grounded row in
the oriented representation used by the fresh survival estimate. -/
theorem gridExteriorLinks_arm (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (x : Grid d B) (j : Fin d) (t : ℕ)
    (hout : (nextIncoming ω (gridSite low forward x,(j,forward j)) t).1 ∉ keep)
    (hnot : ∀ k < t, (nextIncoming ω (gridSite low forward x,(j,forward j)) k).1 ∉ gridRegion low forward B) :
    (gridExteriorLinks low forward ω keep).move (x,(j,forward j)) = none := by
  let a : ↥(gridRegion low forward B) × Port d := (gridSiteEquiv low forward x,(j,forward j))
  have hk := physicalRouteWithin_kill (gridRegion low forward B) ω keep a t hout hnot
  change Option.map (fun y => ((gridSiteEquiv low forward).symm y.1,y.2))
    (physicalRouteWithin (gridRegion low forward B) ω keep a) = none
  rw [hk]
  rfl

end LorentzMirror.Escape.RootLate
