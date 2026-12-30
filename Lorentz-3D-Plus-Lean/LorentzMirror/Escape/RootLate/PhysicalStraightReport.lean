import LorentzMirror.Escape.RootLate.PhysicalBlankContactRoutes
import LorentzMirror.Escape.RootLate.ContactCellGeometry

namespace LorentzMirror.Retention.BoxOrientation

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))

private theorem straight_stateAt_of_coordinates (ω : Environment d) (x : ℕ → Site d)
    (v : Port d) (n : ℕ)
    (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hstraight : ∀ j, 0 < j → j ≤ n → ω (x j) = Matching.straight d) :
    ∀ j, j ≤ n → stateAt ω (x 0,v) j = (x j,v) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [stateAt_succ,ih (Nat.le_of_succ_le hj)]
    change (x j + v.displacement, ω (x j + v.displacement) v.opposite) = (x (j+1),v)
    rw [← hstep j hj,hstraight _ (Nat.succ_pos j) hj]
    exact Prod.ext rfl (Port.opposite_opposite v)

/-- A straight physical axial interval supplies the exact oriented
label of every bond and every report pin in its interior. The
starting label can be either a departure or an entering terminal. -/
theorem straight_physical_report_trace {ω : Environment d} {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P) (x : ℕ → Site d) (v : Port d) (s : B.Label) (n : ℕ)
    (hstart : B.travel s = (x 0,v))
    (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hkeep : ∀ j, 0 < j → j < n → physicalBond (x j,v) ∈ keptBonds region cuts)
    (hhead : n = 0 ∨ B.graph.head s ≠ none)
    (hinside : ∀ j, 0 < j → j ≤ n → x j ∈ region)
    (hfalse : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hinside j hj hk⟩ = false)
    (hblank : ∀ i : region, flags i = false → ω i.val = Matching.straight d) :
    ∃ a : Fin (n+1) → B.Label, a 0 = s ∧
      (∀ k, B.travel (a k) = (x k.val,v)) ∧
      (List.ofFn a).IsChain (B.graph.PinnedNext (B.physicalReports flags known)) := by
  have htrace (j : ℕ) (hj : j ≤ n) : stateAt ω (B.travel s) j = (x j,v) := by
    rw [hstart]
    exact straight_stateAt_of_coordinates ω x v n hstep
      (fun j hj hk => hblank ⟨x j,hinside j hj hk⟩ (hfalse j hj hk)) j hj
  obtain ⟨a,ha,hphys,hnext⟩ := B.physicalLabelTrace hP s n
    (fun j hj hk => (htrace j hk.le).symm ▸ hkeep j hj hk) hhead
  have ht (k : Fin (n+1)) : B.travel (a k) = (x k.val,v) :=
    (hphys k).trans (htrace k.val (Nat.le_of_lt_succ k.isLt))
  refine ⟨a,ha,ht,B.physicalLabelTrace_reports flags known hP hblank a hnext ?_⟩
  intro k hh
  have he : (B.arrivalPort ⟨a k.castSucc,hh⟩).val.1 = x (k.val+1) := by
    rw [B.arrival_reverse_travel,ht]
    exact (hstep k.val k.isLt).symm
  have hx : (⟨(B.arrivalPort ⟨a k.castSucc,hh⟩).val.1,
      (B.arrivalPort ⟨a k.castSucc,hh⟩).property.1⟩ : ↥region) =
      ⟨x (k.val+1),hinside _ (Nat.succ_pos _) k.isLt⟩ := Subtype.ext he
  rw [hx]
  exact hfalse _ (Nat.succ_pos _) k.isLt

/-- Along an uncut bond and the subsequent compatible site switch,
outwardness is preserved in the actual oriented physical assignment. -/
theorem outward_step_iff_of_realized_direction
    (m : ∀ i : region, CompatibleMatching (B.portMask i))
    (hdir : B.RespectsDirection m) (s : State d)
    (hkeep : physicalBond s ∈ keptBonds region cuts)
    (hact : B.active s) :
    B.outward (step (B.extendField m) s) ↔ B.outward s := by
  rw [← reverseState_reverseState s,step_reverseState_eq_localMate,reverseState_reverseState]
  have ha : B.active (reverseState s) := (B.active_bond s hkeep).mpr hact
  rw [hdir _ (physicalBond_mem_keptBonds.mp hkeep).2.2 ha,B.flip s hkeep hact,not_not]

theorem reportHead_ne_none_of_travel_kept (s : B.Label)
    (h : physicalBond (B.travel s) ∈ keptBonds region cuts) : B.graph.head s ≠ none := by
  intro hn
  obtain ⟨o,rfl,ho⟩ := B.head_eq_none_iff.mp hn
  exact ho h

theorem reportTail_ne_none_of_travel_kept (s : B.Label)
    (h : physicalBond (B.travel s) ∈ keptBonds region cuts) : B.graph.tail s ≠ none := by
  cases s with
  | inl _ => exact Option.some_ne_none _
  | inr e =>
    change physicalBond (reverseState e.val.val) ∈ keptBonds region cuts at h
    rw [physicalBond_reverseState] at h
    exact False.elim (e.property h)

end LorentzMirror.Retention.BoxOrientation
