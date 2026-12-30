import LorentzMirror.Affine.DanglingSelector
import LorentzMirror.Affine.SignedResidual
import LorentzMirror.Affine.CrossTreeCount

open scoped BigOperators

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} {V : CutVolume d} {ω : Environment d}

/-- Canonical representative of the unoriented terminal path containing an
active dart. The same representative labels all compressed jump midpoints
on the path. -/
noncomputable def entryPathLabel (e : V.Jump ω ∅) : V.PathRepresentative ω := by
  classical
  exact if h : V.IsRepresentative ω e then ⟨e, h⟩
    else ⟨V.reverseJump ω ∅ e, (V.representative_reverse_iff ω e).2 h⟩

noncomputable def activePathLabel (a : V.ActiveDart ω) : V.PathRepresentative ω :=
  entryPathLabel (V.pathEntry ω a)

theorem activePathLabel_of_entry_eq {a b : V.ActiveDart ω}
    (h : V.pathEntry ω a = V.pathEntry ω b) :
    activePathLabel a = activePathLabel b := by
  unfold activePathLabel
  rw [h]

theorem activePathLabel_of_entry_reverse {a b : V.ActiveDart ω}
    (h : V.pathEntry ω b = V.reverseJump ω ∅ (V.pathEntry ω a)) :
    activePathLabel a = activePathLabel b := by
  classical
  unfold activePathLabel
  rw [h]
  let e := V.pathEntry ω a
  change entryPathLabel e = entryPathLabel (V.reverseJump ω ∅ e)
  unfold entryPathLabel
  by_cases he : V.IsRepresentative ω e
  · have hb : ¬V.IsRepresentative ω (V.reverseJump ω ∅ e) :=
      fun hb => (V.representative_reverse_iff ω e).1 hb he
    rw [dite_eq_left he, dite_eq_right hb]
    exact Subtype.ext (V.reverseJump_reverseJump ω ∅ e).symm
  · rw [dite_eq_right he, dite_eq_left ((V.representative_reverse_iff ω e).2 he)]

theorem activePathLabel_joined {a b : V.ActiveDart ω} (h : V.Joined ω a.val b.val) :
    activePathLabel a = activePathLabel b := by
  rcases h with h | h
  · have hb : (V.alternating ω ∅).cross a = b := Subtype.ext h
    rw [← hb]
    exact activePathLabel_of_entry_reverse (V.pathEntry_cross ω a)
  · cases he : a.val with
    | inr t =>
      have hb : a = b := Subtype.ext (he.trans (by simpa [he, CutVolume.scatter] using h))
      rw [hb]
    | inl x =>
      have ha : a = ⟨.inl x, he ▸ a.property⟩ := Subtype.ext he
      have hb : (V.alternating ω ∅).turn a = b := by
        apply Subtype.ext
        change V.exposedTurn ω ∅ a.val = b.val
        simpa [he, CutVolume.exposedTurn] using h
      rw [← hb, ha]
      exact activePathLabel_of_entry_reverse (V.pathEntry_scatter_site ω x _)

theorem activePathLabel_connected {a b : V.Dart} (ha : V.Active ω a) (hb : V.Active ω b)
    (h : Relation.ReflTransGen (V.Joined ω) a b) :
    activePathLabel (⟨a, ha⟩ : V.ActiveDart ω) = activePathLabel (⟨b, hb⟩ : V.ActiveDart ω) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    have hv := V.active_of_joined ω hstep hb
    exact (ih hv).trans (activePathLabel_joined hstep)

theorem active_connected {a b : V.Dart} (ha : V.Active ω a)
    (h : Relation.ReflTransGen (V.Joined ω) a b) : V.Active ω b := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact V.active_of_joined ω (V.joined_symm ω hstep) ih

noncomputable def coreJumpAt (core : Finset (Site d)) (x : V.PortAt)
    (hc : x.1.val ∈ core) (ha : V.Active ω (.inl x)) : V.Jump ω core :=
  ⟨⟨.inl x, ha⟩, Subtype.ext (by simp [CutVolume.alternating, CutVolume.exposedTurn, hc])⟩

/-- An exterior link between active core incidences selects two actual
labelled jumps on the same terminal path. Their oriented labels are kept
even if both ends happen to witness the same unoriented jump. -/
theorem erased_route_core_jump_witness {erased core : Finset (Site d)} {x y : V.PortAt}
    (h : ErasedRoute V ω erased x y) (hx : x.1.val ∈ core) (hy : y.1.val ∈ core)
    (ha : V.Active ω (.inl x)) :
    ∃ j k : V.Jump ω core, j.val.val = .inl x ∧ k.val.val = .inl y ∧
      Affine.CutVolume.fullPathLabel V ω core j = Affine.CutVolume.fullPathLabel V ω core k := by
  obtain ⟨e, he, he'⟩ := h
  have hreach := Affine.CutVolume.erased_link_connected V ω ω erased (fun _ _ _ => rfl) e
  rw [he, he'] at hreach
  have hb := active_connected ha hreach
  exact ⟨coreJumpAt _ _ hx ha, coreJumpAt _ _ hy hb, rfl, rfl,
    activePathLabel_connected ha hb hreach⟩

end LorentzMirror.Affine.Raw
