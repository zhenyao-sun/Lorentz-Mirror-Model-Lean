import LorentzMirror.Moments.TerminalBridge
import LorentzMirror.Moments.RetainedCell
import LorentzMirror.Escape.Retention.ActivityMask
import LorentzMirror.Escape.Retention.Box

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention
open scoped Classical

variable {d : ℕ} (V : CutVolume d)

theorem terminated_iff_not_kept_uncut (hcut : ∀ b, V.cut b = false) (a : V.PortAt) :
    V.IsTerminated a ↔ physicalBond a.state ∉ keptBonds V.sites ∅ := by
  have hcuts : V.cuts = ∅ := by
    ext b
    simp [cuts, hcut]
  simpa only [hcuts] using V.terminated_iff_not_kept a

/-- Every terminal-connected cut-volume incidence lies in the actual
activity mask of the oriented report graph in the uncut box. -/
theorem report_active_of_cutVolume_active (ω : Environment d) (hcut : ∀ b, V.cut b = false)
    (a : V.PortAt) (ha : V.Active ω (.inl a)) :
    Retention.Active ω (keptBonds V.sites ∅) a.state := by
  let Good : V.Dart → Prop
    | .inl x => Retention.Active ω (keptBonds V.sites ∅) x.state
    | .inr _ => True
  have hcross (x : V.Dart) : Good (V.cross x) → Good x := by
    cases x with
    | inr _ => exact fun _ => trivial
    | inl x =>
      by_cases h : V.IsTerminated x
      · exact fun _ => Or.inl ⟨0,by simpa using (V.terminated_iff_not_kept_uncut hcut x).mp h⟩
      · intro hp
        have hp' : Retention.Active ω (keptBonds V.sites ∅) (reverseState x.state) := by
          simpa only [cross,dite_eq_right h,Good,PortAt.state,PortAt.neighbor,reverseState] using hp
        exact (active_reverseState _ _ _).mp hp'
  have hscatter (x : V.Dart) : Good (V.scatter ω x) → Good x := by
    cases x with
    | inr _ => exact fun _ => trivial
    | inl x =>
      intro hx
      change Retention.Active ω (keptBonds V.sites ∅) (localMate ω x.state) at hx
      rw [← step_reverseState_eq_localMate,active_step_iff _ (keptBonds_finite _ _),
        active_reverseState] at hx
      exact hx
  have hb {x y : V.Dart} (h : Relation.ReflTransGen (V.Joined ω) x y) :
      Good y → Good x := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | @head x z hxy _ ih =>
      intro hy
      have hz := ih hy
      rcases hxy with h | h
      · exact hcross x (h.symm ▸ hz)
      · exact hscatter x (h.symm ▸ hz)
  obtain ⟨t,ht⟩ := ha
  exact hb ht trivial

/-- Following a report-active state up to its forward exit gives the
terminal connection in the uncut physical volume. -/
theorem cutVolume_active_of_report_active (ω : Environment d) (hcut : ∀ b, V.cut b = false)
    (a : V.PortAt) (ha : Retention.Active ω (keptBonds V.sites ∅) a.state) :
    V.Active ω (.inl a) := by
  obtain ⟨n, hn⟩ := (active_iff_forward_exit ω (keptBonds_finite _ _) _).mp ha
  clear ha
  induction n generalizing a with
  | zero =>
    have ht := (V.terminated_iff_not_kept_uncut hcut a).mpr hn
    apply V.active_of_joined ω (b := .inr ⟨a, ht⟩)
    · exact Or.inl (by simp [cross, ht])
    · exact V.terminal_active ω _
  | succ n ih =>
    by_cases ht : V.IsTerminated a
    · exact V.active_of_joined ω (Or.inl (by simp [cross, ht]))
        (V.terminal_active ω ⟨a, ht⟩)
    · have hm : a.neighbor ∈ V.sites := by
        by_contra hnmem
        exact ht (Or.inl hnmem)
      let b : V.PortAt := (⟨a.neighbor, hm⟩, a.2.opposite)
      let c : V.PortAt := (b.1, ω b.1.val b.2)
      have hcross : V.cross (.inl a) = .inl b := by simp [cross, ht, b]
      have hscatter : V.scatter ω (.inl b) = .inl c := rfl
      apply V.active_of_joined ω (Or.inl hcross)
      apply V.active_of_joined ω (Or.inr hscatter)
      apply ih c
      change physicalBond (stateAt ω (stateAt ω a.state 1) n) ∉ keptBonds V.sites ∅
      rwa [← stateAt_add, Nat.add_comm]

theorem cutVolume_active_iff_report_active (ω : Environment d) (hcut : ∀ b, V.cut b = false)
    (a : V.PortAt) : V.Active ω (.inl a) ↔ Retention.Active ω (keptBonds V.sites ∅) a.state :=
  ⟨V.report_active_of_cutVolume_active ω hcut a, V.cutVolume_active_of_report_active ω hcut a⟩

/-- A physical complete line is determined by the positive bonds and
the lower face bond in the original activity report. -/
theorem completeLine_iff_report_forward_and_lower {width : ℕ} [NeZero width]
    {corner : Site d} (hc : cellSites corner width ⊆ V.sites) (L : CellLine d width)
    (ω : Environment d) (hcut : ∀ b, V.cut b = false) :
    V.CompleteLine ω hc L ↔
      (∀ k : Fin width, Retention.Active ω (keptBonds V.sites ∅) (L.site corner k, L.axis, true)) ∧
      Retention.Active ω (keptBonds V.sites ∅) (L.site corner 0, L.axis, false) := by
  simp only [CompleteLine, V.cutVolume_active_iff_report_active ω hcut]
  constructor
  · exact fun h => ⟨fun k => h k true, h 0 false⟩
  · rintro ⟨hpos, hlo⟩ k side
    cases side with
    | true => exact hpos k
    | false =>
      by_cases hk : k.val = 0
      · have hz : k = 0 := Fin.ext hk
        subst k
        exact hlo
      · let j : Fin width := ⟨k.val-1, by have := k.isLt; omega⟩
        have hj : k.val = j.val+1 := by dsimp [j]; omega
        have hr : reverseState (L.site corner j, L.axis, true) = (L.site corner k, L.axis, false) :=
          Prod.ext (L.succ_site corner j k hj) rfl
        rw [← show reverseState (L.site corner j, L.axis, true) =
          (V.lineDart hc L k false).state from hr]
        exact (active_reverseState _ _ _).mpr (hpos j)

end LorentzMirror.Moments.CutVolume
