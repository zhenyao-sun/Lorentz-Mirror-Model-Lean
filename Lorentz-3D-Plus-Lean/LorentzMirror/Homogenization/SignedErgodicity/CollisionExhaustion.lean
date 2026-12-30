import LorentzMirror.Affine.PhysicalFaceCount
import LorentzMirror.Homogenization.ZeroCutJointSigns

open Filter MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open Moments Retention Affine.Raw

variable {d : ℕ}

/-- A common frozen trajectory has the same undirected terminal-path
label in every sufficiently large uncut chart, whenever both queried
incidences are active. The finite connecting arc gives the witness. -/
theorem eventually_same_trajectory_fullPath (ω : Environment d)
    (a b : State d) (hab : trajectoryBonds ω a = trajectoryBonds ω b)
    (boxes : ℕ → Finset (Site d)) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (boxes n) (cuts n)
      ∀ (x y : V.ActiveDart ω),
        finiteDartName V x.val = .inl a → finiteDartName V y.val = .inl b →
        activePathLabel x = activePathLabel y := by
  have hbond := (trajectoryBonds_eq_iff_mem ω a b).mp hab
  obtain ⟨m,hm⟩ := hbond
  rcases physicalBond_eq_iff.mp hm with hs | hs
  · have he : b = stateAtInt ω a m := hs
    subst b
    filter_upwards [eventually_pathEntry_shift ω boxes cuts hex hcuts a m] with n hn
    dsimp only
    intro x y hx hy
    exact (activePathLabel_of_entry_eq (hn x y hx hy)).symm
  · let c := stateAtInt ω a m
    have he : b = reverseState c := hs
    subst b
    filter_upwards [eventually_pathEntry_shift ω boxes cuts hex hcuts a m,
      eventually_pathEntry_reverse ω boxes cuts hex hcuts c,
      eventual_finiteBoxCut_eq_false boxes cuts hex hcuts c] with n hshift hreverse hcut
    dsimp only
    intro x y hx hy
    let V := CutVolume.mk (boxes n) (cuts n)
    let z := (V.alternating ω ∅).cross y
    have hz : finiteDartName V z.val = .inl c := by
      change finiteDartName V (V.cross y.val) = _
      rw [finiteDartName_cross_boxCut,hy]
      have hc : finiteBoxCut V (physicalBond (stateAtInt ω a m)) = false := hcut
      simp [namedCross,hc,c]
    exact (activePathLabel_of_entry_eq (hshift x z hx hz)).symm.trans
      (activePathLabel_of_entry_reverse (hreverse z y hz hy))

/-- A finite incidence window's actual common-trajectory count.
Finite circuits are excluded from this core count. -/
noncomputable def zeroCoreCollisionCount (ω : Environment d) (core : Set (Site d))
    (S : Finset (State d)) : ℕ :=
  ((S ×ˢ S).filter (fun xy => xy.1.1 ∈ core ∧ xy.2.1 ∈ core ∧
    Nonreturning ω xy.1 ∧ Nonreturning ω xy.2 ∧ trajectoryBonds ω xy.1 = trajectoryBonds ω xy.2)).card

/-- The actual limiting core-incidence count is dominated by the
finite physical count at every sufficiently large chart. All selected
incidences retain their named jump, so diagonal pairs and parallel
labels are carried through the same injection. -/
theorem eventually_zeroCoreCollisionCount_le (ω : Environment d) (core : Set (Site d))
    (S : Finset (State d)) (region : Finset (Site d)) (hregion : ∀ a ∈ S, a.1 ∈ region)
    (boxes : ℕ → Finset (Site d)) (cuts : ℕ → PhysicalBond d → Bool)
    (cores : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hcore : ∀ x ∈ core, ∀ᶠ n in atTop, x ∈ cores n) :
    ∀ᶠ n in atTop, zeroCoreCollisionCount ω core S ≤
      (selectedSamePathPairs (CutVolume.mk (boxes n) (cuts n)) ω (cores n) region).card := by
  let R := S.filter (fun a => a.1 ∈ core ∧ Nonreturning ω a)
  let P := (R ×ˢ R).filter (fun xy => trajectoryBonds ω xy.1 = trajectoryBonds ω xy.2)
  have hP : P.card = zeroCoreCollisionCount ω core S := by
    unfold zeroCoreCollisionCount
    congr 1
    ext xy
    simp only [P,R,Finset.mem_filter,Finset.mem_product]
    tauto
  have hbox (a : R) := hex a.val.1
  have hret (a : R) := hcore a.val.1 ((Finset.mem_filter.mp a.property).2.1)
  have hpair (xy : P) := eventually_same_trajectory_fullPath ω xy.val.1 xy.val.2
    ((Finset.mem_filter.mp xy.property).2) boxes cuts hex hcuts
  filter_upwards [eventually_all.mpr hbox,eventually_all.mpr hret,eventually_all.mpr hpair] with n hbox hret hpair
  let V := CutVolume.mk (boxes n) (cuts n)
  let Jumps := selectedFaceJumps (V := V) (ω := ω) (core := cores n) region
  have hj (a : R) : ∃ j : V.Jump ω (cores n), finiteDartName V j.val.val = .inl a.val :=
    active_siteJump_name V ω (cores n) a.val (hbox a) (hret a)
      (active_of_nonreturning ω (keptBonds_finite _ _) ((Finset.mem_filter.mp a.property).2.2))
  choose j hj using hj
  have hjMem (a : R) : j a ∈ Jumps := by
    unfold Jumps selectedFaceJumps
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases he : (j a).val.val with
    | inr t =>
      have hs := hj a
      rw [he] at hs
      cases hs
    | inl x =>
      have hs := hj a
      rw [he] at hs
      have hh : x.state = a.val := Sum.inl.inj hs
      have hxsite : x.1.val = a.val.1 := congrArg Prod.fst hh
      exact ⟨x,rfl,by rw [hxsite]; exact hregion a.val (Finset.mem_filter.mp a.property).1⟩
  let mapR (a : R) : Jumps := ⟨j a,hjMem a⟩
  have hmapR : Function.Injective mapR := by
    intro a b he
    have h := congrArg (fun x : Jumps => finiteDartName V x.val.val.val) he
    dsimp [mapR] at h
    rw [hj a,hj b] at h
    exact Subtype.ext (Sum.inl.inj h)
  let i₁ (xy : P) : R := ⟨xy.val.1,(Finset.mem_product.mp (Finset.mem_filter.mp xy.property).1).1⟩
  let i₂ (xy : P) : R := ⟨xy.val.2,(Finset.mem_product.mp (Finset.mem_filter.mp xy.property).1).2⟩
  let f (xy : P) := (mapR (i₁ xy),mapR (i₂ xy))
  have hf : Function.Injective f := by
    intro i j' he
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (hmapR (congrArg Prod.fst he)))
      (congrArg Subtype.val (hmapR (congrArg Prod.snd he)))
  have hfMem (xy : P) : f xy ∈ selectedSamePathPairs V ω (cores n) region := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_⟩
    exact hpair xy (j (i₁ xy)).val (j (i₂ xy)).val (hj (i₁ xy)) (hj (i₂ xy))
  let f' (xy : P) : ↥(selectedSamePathPairs V ω (cores n) region) := ⟨f xy,hfMem xy⟩
  have hcount := Fintype.card_le_of_injective f' (fun _ _ he => hf (congrArg Subtype.val he))
  rw [Fintype.card_coe,Fintype.card_coe,hP] at hcount
  exact hcount

end LorentzMirror.Homogenization
