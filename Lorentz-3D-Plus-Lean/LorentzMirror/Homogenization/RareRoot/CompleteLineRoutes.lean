import LorentzMirror.Homogenization.RareRoot.AnchorExistence
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments CutVolume

variable {d B : ℕ} [NeZero B]

/-- Complete coordinate lines are joined at their actual marked
intersection sites in the base cell. -/
noncomputable def completeMarkedLineGraph (corner : Site d) (mark : Site d → Bool)
    (activity : State d → Prop) : SimpleGraph (completeMarkedLines B corner activity) where
  Adj u v := u ≠ v ∧ ∃ e ∈ markedCellContacts B corner mark,
    (CellLine.fullContactTail e = u.val ∧ CellLine.fullContactHead e = v.val) ∨
    (CellLine.fullContactTail e = v.val ∧ CellLine.fullContactHead e = u.val)
  symm := ⟨by
    intro u v
    rintro ⟨hne,e,he,h⟩
    exact ⟨hne.symm,e,he,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The source's actual marked-contact expansion makes the
complete-line graph preconnected. -/
theorem completeMarkedLineGraph_preconnected
    (L M K slope : ℝ) (hslope : 0 < slope) (mark : Site d → Bool) (box : Finset (Site d))
    (corner : Site d) (activity : State d → Prop)
    (hg : MarkedCellGood B L M K slope mark box corner activity) :
    (completeMarkedLineGraph (B := B) corner mark activity).Preconnected := by
  let U := completeMarkedLines B corner activity
  let G := completeMarkedLineGraph (B := B) corner mark activity
  intro a b
  by_contra hab
  let S := U.filter fun x => ∃ hx : x ∈ U, G.Reachable a ⟨x,hx⟩
  let T := SDiff.sdiff U S
  have hS : S ⊆ U := Finset.filter_subset _ _
  have hT : T ⊆ U := Finset.sdiff_subset
  have hm (u : U) : u.val ∈ S ↔ G.Reachable a u := by
    simp only [S,Finset.mem_filter]
    exact ⟨fun h => by obtain ⟨_,hu,hu'⟩ := h; exact hu',
      fun h => ⟨u.property,u.property,h⟩⟩
  have ha : a.val ∈ S := (hm a).mpr (SimpleGraph.Reachable.refl a)
  have hb : b.val ∈ T := Finset.mem_sdiff.mpr ⟨b.property,fun h => hab ((hm b).mp h)⟩
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨_,ha⟩
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨_,hb⟩
  have hcontacts (e : CellLine.FullContact d B) (he : e ∈ markedCellContacts B corner mark)
      (ht : CellLine.fullContactTail e ∈ U) (hh : CellLine.fullContactHead e ∈ U) :
      CellLine.fullContactTail e ∈ S ↔ CellLine.fullContactHead e ∈ S := by
    let x : U := ⟨_,ht⟩
    let y : U := ⟨_,hh⟩
    change x.val ∈ S ↔ y.val ∈ S
    rw [hm,hm]
    by_cases hxy : x = y
    · rw [hxy]
    · have hG : G.Adj x y := ⟨hxy,e,he,Or.inl ⟨rfl,rfl⟩⟩
      exact ⟨fun h => h.trans hG.reachable,fun h => h.trans hG.symm.reachable⟩
  have noCrossS : contactsCut (markedCellContacts B corner mark) CellLine.fullContactTail
      CellLine.fullContactHead U S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,ht,hh,hn⟩ := Finset.mem_filter.mp he
    exact hn (hcontacts e he ht hh)
  have noCrossT : contactsCut (markedCellContacts B corner mark) CellLine.fullContactTail
      CellLine.fullContactHead U T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,ht,hh,hn⟩ := Finset.mem_filter.mp he
    apply hn
    simpa only [T,Finset.mem_sdiff,ht,hh,true_and] using not_congr (hcontacts e he ht hh)
  by_cases hsmall : 2*S.card ≤ U.card
  · have he := hg.2.2.2 U (subset_refl _) S hS hsmall
    rw [noCrossS,Finset.card_empty,Nat.cast_zero] at he
    exact (not_le_of_gt (mul_pos hslope (by exact_mod_cast hSpos))) he
  · have hcard : T.card + S.card = U.card := by
      rw [Finset.card_sdiff_of_subset hS,Nat.sub_add_cancel (Finset.card_le_card hS)]
    have hsmall' : 2*T.card ≤ U.card := by omega
    have he := hg.2.2.2 U (subset_refl _) T hT hsmall'
    rw [noCrossT,Finset.card_empty,Nat.cast_zero] at he
    exact (not_le_of_gt (mul_pos hslope (by exact_mod_cast hTpos))) he

/-- A complete-line comparison can be chosen simple, with fewer
line contacts than the number of complete lines in its base cell. -/
theorem completeMarkedLineGraph_simple_walk
    (L M K slope : ℝ) (hslope : 0 < slope) (mark : Site d → Bool) (box : Finset (Site d))
    (corner : Site d) (activity : State d → Prop)
    (hg : MarkedCellGood B L M K slope mark box corner activity)
    (a b : completeMarkedLines B corner activity) :
    ∃ w : (completeMarkedLineGraph (B := B) corner mark activity).Walk a b,
      w.IsPath ∧ w.length < (completeMarkedLines B corner activity).card := by
  obtain ⟨walk⟩ := completeMarkedLineGraph_preconnected L M K slope hslope mark box corner activity hg a b
  exact ⟨walk.toPath.val,walk.toPath.property,by simpa using walk.toPath.property.length_lt⟩

end LorentzMirror.Homogenization
