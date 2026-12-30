import LorentzMirror.Affine.TrailCoinTransport
import LorentzMirror.Moments.PathChronology
import LorentzMirror.Moments.ActualAssignment
import LorentzMirror.Affine.SelectedJumpLabels

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (window : Finset (Site d))

local notation "J" => V.Jump ω window
local notation "rev" => V.reverseJump ω window
local notation "next" => V.corePartner ω window
local notation "step" => WindowSuccessor V ω window

theorem windowSuccessor_of_port (j : J) (x : V.PortAt) (hx : (rev j).val.val = .inl x) :
    step j (next (rev j)) := by
  refine ⟨x, hx, ?_⟩
  change V.scatter ω (.inl x) = V.exposedTurn ω ∅ (rev j).val.val
  rw [hx]
  simp [CutVolume.exposedTurn]

theorem windowSuccessor_eq {j k : J} (h : step j k) : k = next (rev j) := by
  obtain ⟨x, hx, hk⟩ := h
  apply Subtype.ext
  apply Subtype.ext
  change k.val.val = V.exposedTurn ω ∅ (rev j).val.val
  rw [hx, ← hk]
  simp [CutVolume.exposedTurn]

theorem windowSuccessor_reverse {j k : J} (h : step j k) :
    step (rev k) (rev j) := by
  obtain ⟨x, hx, hk⟩ := h
  refine ⟨(x.1, ω x.1.val x.2), ?_, ?_⟩
  · rw [V.reverseJump_reverseJump]
    exact hk.symm
  · change V.scatter ω (V.scatter ω (.inl x)) = (rev j).val.val
    rw [V.scatter_involutive, hx]

theorem windowTrail_reverse {j k : J} (h : Relation.ReflTransGen step j k) :
    Relation.ReflTransGen step (rev k) (rev j) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (windowSuccessor_reverse V ω window hs)

theorem windowSuccessor_phase_lt {j k : J} (h : step j k) :
    V.pathPhase ω j.val < V.pathPhase ω k.val := by
  have he := windowSuccessor_eq V ω window h
  obtain ⟨x, hx, _⟩ := h
  have ht : V.tail ω window (rev j) = .inl x.1 := by
    simp [CutVolume.tail, CutVolume.endpoint, hx]
  cases hpos : V.activeTail ω window (rev j) with
  | inl z => rw [he]; exact V.pathPhase_lt_partner_reverse ω window j z hpos
  | inr t =>
    have hh := (V.activeTail_eq_inr_iff ω window _ t).mp hpos
    rw [hh] at hx
    cases hx

/-- Follow every restored pairing until an actual terminal. The full-path
clock strictly grows, including when a compressed jump traverses many
elementary steps or returns to another port of the same window site. -/
theorem windowTrail_reaches_terminal (j : J) :
    ∃ k : J, Relation.ReflTransGen step j k ∧ ∃ t : V.Terminal, (rev k).val.val = .inr t := by
  let rank (k : J) := (V.alternating ω ∅).length (V.pathEntry ω k.val) - V.pathPhase ω k.val
  have h (n : ℕ) (k : J) (hn : rank k = n) :
      ∃ e : J, Relation.ReflTransGen step k e ∧ ∃ t : V.Terminal, (rev e).val.val = .inr t := by
    induction n using Nat.strong_induction_on generalizing k with
    | h n ih =>
      cases ht : (rev k).val.val with
      | inr t => exact ⟨k, .refl, t, ht⟩
      | inl x =>
        have hs := windowSuccessor_of_port V ω window k x ht
        have hp := windowSuccessor_phase_lt V ω window hs
        have hentry := pathEntry_of_windowSuccessor V ω window hs
        have hbound := (V.pathPhase_spec ω (next (rev k)).val).1
        have hlt : rank (next (rev k)) < n := by
          rw [← hn]
          dsimp [rank]
          rw [← hentry] at hbound ⊢
          omega
        obtain ⟨e, he, hterm⟩ := ih _ hlt _ rfl
        exact ⟨e, he.head hs, hterm⟩
  exact h (rank j) j rfl

private theorem windowSuccessor_not_terminal {j k : J} {t : V.Terminal}
    (ht : (rev j).val.val = .inr t) : ¬step j k := by
  rintro ⟨x, hx, _⟩
  rw [ht] at hx
  cases hx

private theorem windowTrail_from_terminal {j k : J} {t : V.Terminal}
    (ht : (rev j).val.val = .inr t) (h : Relation.ReflTransGen step j k) : j = k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hs _ _ => exact (windowSuccessor_not_terminal V ω window ht hs).elim

/-- Restored pairings give exactly one final terminal-facing jump.
The argument is deterministic even when window sites recur. -/
theorem windowTrail_terminal_unique {j k l : J} {t u : V.Terminal}
    (hk : Relation.ReflTransGen step j k) (hl : Relation.ReflTransGen step j l)
    (ht : (rev k).val.val = .inr t) (hu : (rev l).val.val = .inr u) : k = l := by
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl => exact windowTrail_from_terminal V ω window ht hl
  | head hfirst htail ih =>
    rcases Relation.ReflTransGen.cases_head hl with he | ⟨m, hfirst', htail'⟩
    · subst l
      exact (windowSuccessor_not_terminal V ω window hu hfirst).elim
    ·
      have he := (windowSuccessor_eq V ω window hfirst).trans
        (windowSuccessor_eq V ω window hfirst').symm
      exact ih (he.symm ▸ htail')

/-- The absence of a forbidden exterior link forces every physical
continuation out of a window site to use a registered port pair. -/
theorem windowSuccessor_registered {j k : J} {a : V.PortAt} (ha : j.val.val = .inl a)
    (registered : V.PortAt → V.PortAt → Prop)
    (hreport : selectedExteriorPorts V ω window (fun x y => ¬ registered x y) = none)
    (hs : step j k) :
    ∃ b : V.PortAt, (rev j).val.val = .inl b ∧ registered a b ∧
      V.scatter ω (.inl b) = k.val.val := by
  obtain ⟨b, hb, hscatter⟩ := hs
  refine ⟨b, hb, ?_, hscatter⟩
  by_contra hr
  exact (selectedExteriorPorts_none_iff V ω window _).mp hreport a b hr
    (erasedRoute_of_activeJump V ω window j a b ha hb)

/-- Every active actual jump belongs to a terminal-ended window trail. -/
theorem exists_physicalTrail_of_jump (j : J) :
    ∃ P : PhysicalTrail V ω window,
      Relation.ReflTransGen step (rev P.left) j ∧ Relation.ReflTransGen step j P.right := by
  obtain ⟨right, hr, hrt⟩ := windowTrail_reaches_terminal V ω window j
  obtain ⟨left, hl, hlt⟩ := windowTrail_reaches_terminal V ω window (rev j)
  have hback := windowTrail_reverse V ω window hl
  rw [V.reverseJump_reverseJump] at hback
  exact ⟨⟨left, right, hback.trans hr, hlt, hrt⟩, hback, hr⟩

/-- Enumerate physical window trails by the actual full-path representative
labels. The canonical entrance is a labelled terminal, and the complete
traversal from it has a unique labelled exit. -/
noncomputable def physicalTrailFor (r : V.PathRepresentative ω) : PhysicalTrail V ω window :=
  let t := (V.terminalPathEquiv ω).symm r.val
  let j := V.terminalJump ω window t
  let h := windowTrail_reaches_terminal V ω window j
  ⟨rev j, h.choose, by rw [V.reverseJump_reverseJump]; exact h.choose_spec.1,
    ⟨t, by rw [V.reverseJump_reverseJump]; rfl⟩, h.choose_spec.2⟩

theorem physicalTrailFor_entry (r : V.PathRepresentative ω) :
    V.pathEntry ω (rev (physicalTrailFor V ω window r).left).val = r.val := by
  simp [physicalTrailFor, V.pathEntry_terminalJump]

theorem physicalTrailFor_coinLabel (r : V.PathRepresentative ω) :
    (physicalTrailFor V ω window r).coinLabel V ω window = r := by
  let P := physicalTrailFor V ω window r
  have he := P.label_of_directed_scan V ω window (rev P.left) .refl
  rw [← he]
  unfold Affine.CutVolume.fullPathLabel
  rw [dite_eq_left (by simpa only [P, physicalTrailFor_entry] using r.property)]
  exact Subtype.ext (physicalTrailFor_entry V ω window r)

theorem physicalTrailFor_end_label (r : V.PathRepresentative ω) (e : J)
    (he : e = (physicalTrailFor V ω window r).left ∨ e = (physicalTrailFor V ω window r).right) :
    Affine.CutVolume.fullPathLabel V ω window e = r := by
  let P := physicalTrailFor V ω window r
  rcases he with he | he
  · rw [he]
    exact (fullPathLabel_reverse V ω window P.left).symm.trans
      ((P.label_of_directed_scan V ω window (rev P.left) .refl).trans
        (physicalTrailFor_coinLabel V ω window r))
  · rw [he]
    exact (P.label_of_directed_scan V ω window P.right P.connects).trans
      (physicalTrailFor_coinLabel V ω window r)

/-- Different enumerated trails cannot consume either endpoint incidence
of one another. Terminal-to-terminal jumps are included. -/
theorem physicalTrailFor_disjoint_endpoints (r s : V.PathRepresentative ω) (hrs : r ≠ s)
    (e : J) (hr : e = (physicalTrailFor V ω window r).left ∨ e = (physicalTrailFor V ω window r).right) :
    ¬(e = (physicalTrailFor V ω window s).left ∨ e = (physicalTrailFor V ω window s).right) := by
  intro hs
  exact hrs ((physicalTrailFor_end_label V ω window r e hr).symm.trans
    (physicalTrailFor_end_label V ω window s e hs))

theorem physicalTrailFor_exhausts_directed (j : J) (r : V.PathRepresentative ω)
    (he : V.pathEntry ω j.val = r.val) :
    let P := physicalTrailFor V ω window r
    Relation.ReflTransGen step (rev P.left) j ∧ Relation.ReflTransGen step j P.right := by
  intro P
  obtain ⟨Q, hleft, hright⟩ := exists_physicalTrail_of_jump V ω window j
  obtain ⟨t, ht⟩ := Q.leftTerminal
  have hstart := V.terminalJump_unique ω window t _ ht
  have hentry := pathEntry_of_windowTrail V ω window hleft
  rw [hstart, V.pathEntry_terminalJump, he] at hentry
  have hleft_eq : rev Q.left = rev P.left := by
    rw [hstart]
    change V.terminalJump ω window t = rev (rev (V.terminalJump ω window ((V.terminalPathEquiv ω).symm r.val)))
    rw [V.reverseJump_reverseJump, ← hentry, Equiv.symm_apply_apply]
  rw [hleft_eq] at hleft
  obtain ⟨u, hu⟩ := Q.rightTerminal
  obtain ⟨v, hv⟩ := P.rightTerminal
  have hend := windowTrail_terminal_unique V ω window (hleft.trans hright) P.connects hu hv
  exact ⟨hleft, hend ▸ hright⟩

/-- Each jump occurs on its named enumerated trail in one of its two
orientations. The reference orientation only chooses which dart to read. -/
theorem physicalTrailFor_exhausts (j : J) :
    let r := Affine.CutVolume.fullPathLabel V ω window j
    let P := physicalTrailFor V ω window r
    ∃ k : J, (k = j ∨ k = rev j) ∧
      Relation.ReflTransGen step (rev P.left) k ∧ Relation.ReflTransGen step k P.right := by
  intro r P
  classical
  by_cases h : V.IsRepresentative ω (V.pathEntry ω j.val)
  · refine ⟨j, Or.inl rfl, physicalTrailFor_exhausts_directed V ω window j r ?_⟩
    simp [r, Affine.CutVolume.fullPathLabel, h]
  · refine ⟨rev j, Or.inr rfl, physicalTrailFor_exhausts_directed V ω window (rev j) r ?_⟩
    simp [r, Affine.CutVolume.fullPathLabel, h, V.pathEntry_reverseJump]

end LorentzMirror.Affine.Raw
