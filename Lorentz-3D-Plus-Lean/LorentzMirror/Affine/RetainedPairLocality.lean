import LorentzMirror.Affine.RetainedPairAverage
import LorentzMirror.Affine.FinitePathLocality

open MeasureTheory
open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments Retention

universe u

private noncomputable def rankedRepresentative (T : Type u) [Fintype T]
    (r : T → T) (a : T) : T :=
  if (Fintype.equivFin T a).val < (Fintype.equivFin T (r a)).val then a else r a

private theorem rankedRepresentative_heq {T U : Type u} [t : Fintype T] [u : Fintype U]
    (hT : T = U) {r : T → T} {s : U → U} (hr : HEq r s) {a : T} {b : U} (ha : HEq a b) :
    HEq (@rankedRepresentative T t r a) (@rankedRepresentative U u s b) := by
  subst U
  cases hr
  cases ha
  have hh : t = u := Subsingleton.elim t u
  cases hh
  rfl

variable {d : ℕ} (V : CutVolume d) {ω ξ : Environment d}

private theorem fullPathLabel_val_heq {core : Finset (Site d)} (hs : V.scatter ω = V.scatter ξ)
    {a : V.Jump ω core} {b : V.Jump ξ core} (hab : HEq a b) :
    HEq (Affine.CutVolume.fullPathLabel V ω core a).val (Affine.CutVolume.fullPathLabel V ξ core b).val := by
  have hentry := V.pathEntry_heq_of_scatter_eq hs (V.jump_raw_eq_of_heq hs core hab)
  have hlabel (η : Environment d) (j : V.Jump η core) :
      (Affine.CutVolume.fullPathLabel V η core j).val =
        rankedRepresentative (V.Jump η ∅) (V.reverseJump η ∅) (V.pathEntry η j.val) := by
    by_cases h : V.IsRepresentative η (V.pathEntry η j.val)
    · have hh : (Fintype.equivFin (V.Jump η ∅) (V.pathEntry η j.val)).val <
          (Fintype.equivFin (V.Jump η ∅) (V.reverseJump η ∅ (V.pathEntry η j.val))).val := h
      simp only [Affine.CutVolume.fullPathLabel,rankedRepresentative,dif_pos h,if_pos hh]
    · have hh : ¬ (Fintype.equivFin (V.Jump η ∅) (V.pathEntry η j.val)).val <
          (Fintype.equivFin (V.Jump η ∅) (V.reverseJump η ∅ (V.pathEntry η j.val))).val := h
      simp only [Affine.CutVolume.fullPathLabel,rankedRepresentative,dif_neg h,if_neg hh]
  rw [hlabel, hlabel]
  exact rankedRepresentative_heq (V.jump_eq_of_scatter_eq hs ∅) (V.reverseJump_heq_of_scatter_eq hs ∅) hentry

/-- Extending the box field has no effect on which selected physical
jumps belong to the same unoriented terminal path. -/
theorem selectedSamePathPairs_card_scatter_congr
    (hs : V.scatter ω = V.scatter ξ) (core region : Finset (Site d)) :
    (selectedSamePathPairs V ω core region).card = (selectedSamePathPairs V ξ core region).card := by
  let e := Equiv.cast (V.jump_eq_of_scatter_eq hs core)
  have he (a : V.Jump ω core) : HEq a (e a) := (cast_heq _ _).symm
  have hm (a : V.Jump ω core) :
      a ∈ selectedFaceJumps (V := V) (ω := ω) (core := core) region ↔
      e a ∈ selectedFaceJumps (V := V) (ω := ξ) (core := core) region := by
    simp only [selectedFaceJumps, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [V.jump_raw_eq_of_heq hs core (he a)]
  let e' := e.subtypeEquiv hm
  apply Finset.card_bijective (Equiv.prodCongr e' e') (Equiv.prodCongr e' e').bijective
  rintro ⟨a,b⟩
  simp only [selectedSamePathPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  have ha := fullPathLabel_val_heq V hs (he a.val)
  have hb := fullPathLabel_val_heq V hs (he b.val)
  constructor
  · intro h
    apply Subtype.ext
    exact eq_of_heq (ha.symm.trans ((heq_of_eq (congrArg Subtype.val h)).trans hb))
  · intro h
    apply Subtype.ext
    exact eq_of_heq (ha.trans ((heq_of_eq (congrArg Subtype.val h)).trans hb.symm))

/-- The count in the fair posterior and the count in the original
physical graph have exactly the same expectation. Only box matchings
are used by the physical cut graph; the large exterior field stays
available to the adaptive selection. -/
theorem integral_profilePairCount_physical (keep : RetainedCoreRule V)
    (region : Finset (Site d)) (p : ℝ) :
    let F (η : Site d → Bool × Matching d) : ℝ :=
      let ω := fun x => (η x).2
      (selectedSamePathPairs V ω
        (keep (fun x => (η x.val).1) (fun x => x.1 ∈ V.sites ∧ Active ω (keptBonds V.sites V.cuts) x))
        region).card
    (∫ a, profilePairCount V keep region a ∂fairProfileLaw V.sites V.cuts p) =
      ∫ η, F η ∂markedEnvironmentLaw d p := by
  intro F
  rw [integral_profilePairCount_markedEnvironment]
  apply integral_congr_ae
  filter_upwards [] with η
  let ω := fun x => (η x).2
  let ξ := profileEnvironment V.sites (V.sites.restrict η)
  have h (x : Site d) (hx : x ∈ V.sites) : ξ x = ω x := by
    simp [ξ,ω,profileEnvironment,hx]
  have hs : V.scatter ξ = V.scatter ω := by
    funext x
    cases x with
    | inl x => simp [CutVolume.scatter, h _ x.1.property]
    | inr x => rfl
  have he : (fun x : State d => x.1 ∈ V.sites ∧ Active ξ (keptBonds V.sites V.cuts) x) =
      (fun x : State d => x.1 ∈ V.sites ∧ Active ω (keptBonds V.sites V.cuts) x) := by
    funext x
    apply propext
    apply and_congr_right
    intro hx
    exact V.activity_congr_box ω ξ h ⟨⟨x.1,hx⟩,x.2⟩
  change ((selectedSamePathPairs V ξ (keep _ (fun x => x.1 ∈ V.sites ∧
    Active ξ (keptBonds V.sites V.cuts) x)) region).card : ℝ) =
    ((selectedSamePathPairs V ω (keep _ (fun x => x.1 ∈ V.sites ∧
      Active ω (keptBonds V.sites V.cuts) x)) region).card : ℝ)
  rw [he, selectedSamePathPairs_card_scatter_congr V hs]
  rfl

end LorentzMirror.Affine.Raw
