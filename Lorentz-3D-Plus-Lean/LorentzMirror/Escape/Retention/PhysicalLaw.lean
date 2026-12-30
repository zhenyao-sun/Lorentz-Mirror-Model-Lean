import LorentzMirror.Escape.Retention.PhysicalExposure
import LorentzMirror.Escape.Retention.UniformExposure
import LorentzMirror.Escape.Retention.ResidualPrefix

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts)


/-- An additional revealed pairing may prescribe the partners of any finite
collection of active or inactive ports. A blank site prescribes every partner
to be the straight one on its respective half of the mask. -/
def ActiveReport (flags : (↥region) → Bool)
    (known : (↥region) → Port d → Option (Port d)) (P : B.graph.DirectedAssignment) : Prop :=
  ∀ (i : (↥region)) (v : B.portMask i),
    let u := ((B.localAssignmentEquiv.symm P).activePairing i).val v
    (flags i = false → u.val = Matching.straight d v.val) ∧
    ∀ w, known i v.val = some w → u.val = w

def InactiveReport (flags : (↥region) → Bool)
    (known : (↥region) → Port d → Option (Port d)) (I : B.InactiveField) : Prop :=
  ∀ (i : (↥region)) (v : ↥((B.portMask i)ᶜ : Set (Port d))),
    (flags i = false → ((I i).val v).val = Matching.straight d v.val) ∧
    ∀ w, known i v.val = some w → ((I i).val v).val = w

abbrev ActiveCompletions (flags : (↥region) → Bool)
    (known : (↥region) → Port d → Option (Port d)) :=
  {P : B.graph.DirectedAssignment // P.Acyclic B.graph ∧ B.ActiveReport flags known P}

abbrev InactiveCompletions (flags : (↥region) → Bool)
    (known : (↥region) → Port d → Option (Port d)) :=
  {I : B.InactiveField // B.InactiveReport flags known I}

noncomputable instance : Fintype B.graph.DirectedAssignment :=
  Fintype.ofInjective (fun P => P.pair) (fun _ _ h => ArrowGraph.DirectedAssignment.ext_pair B.graph h)

private noncomputable def completedProfile (flags : (↥region) → Bool) :
    B.graph.DirectedAssignment × B.InactiveField → MarkedProfile (↥region) d :=
  fun PI i => (flags i, (B.complete PI.1 PI.2 i).val)

theorem completedProfile_injective (flags : (↥region) → Bool) :
    Function.Injective (B.completedProfile flags) := by
  intro X Y h
  apply B.complete_injective
  funext i
  apply Subtype.ext
  exact congrArg (fun w => (w i).2) h

variable (flags : (↥region) → Bool) (known : (↥region) → Port d → Option (Port d))

/-- Each observed assignment and inactive completion encodes its exact
profile of marks and physical matchings. -/
noncomputable def physicalProfile (B : BoxOrientation region cuts)
    (flags : ↥region → Bool) (known : ↥region → Port d → Option (Port d)) :
    Function.Embedding ((ActiveCompletions B flags known) × (InactiveCompletions B flags known))
      (MarkedProfile (↥region) d) :=
  (Function.Embedding.prodMap
    (Function.Embedding.subtype (fun P : B.graph.DirectedAssignment => P.Acyclic B.graph ∧
      B.ActiveReport flags known P))
    (Function.Embedding.subtype (B.InactiveReport flags known))).trans
      ⟨completedProfile B flags, completedProfile_injective B flags⟩

theorem physicalProfile_respectsMarks (x : B.ActiveCompletions flags known ×
    B.InactiveCompletions flags known) :
    RespectsMarks flags (B.physicalProfile flags known x) := by
  intro i
  refine ⟨rfl, fun hblank => ?_⟩
  apply Subtype.ext
  funext v
  have hr := congrArg (fun q => (q.1 i,q.2 i))
    ((compatibleFieldEquiv B.portMask).apply_symm_apply
      (fun i => (B.localAssignmentEquiv.symm x.1.val).activePairing i,x.2.val))
  change ((B.complete x.1.val x.2.val i).val : Port d → Port d) v = Matching.straight d v
  by_cases hv : v ∈ B.portMask i
  · have h := compatibleMatching_active_apply (B.complete x.1.val x.2.val i) ⟨v,hv⟩
    rw [← h]
    rw [show (compatibleMatchingEquiv (B.portMask i) (B.complete x.1.val x.2.val i)).1 = _
      from congrArg Prod.fst hr]
    exact (x.1.property.2 i ⟨v,hv⟩).1 hblank
  · have h := compatibleMatching_inactive_apply (B.complete x.1.val x.2.val i) ⟨v,hv⟩
    rw [← h]
    rw [show (compatibleMatchingEquiv (B.portMask i) (B.complete x.1.val x.2.val i)).2 = _
      from congrArg Prod.snd hr]
    exact (x.2.property i ⟨v,hv⟩).1 hblank

/-- The actual marked finite profile, restricted to the oriented box
exposure, is uniform in the active directed assignment. Blank sites and
revealed pairings are enforced on the respective halves of the mask.
The completion count of the inactive half cancels exactly. -/
theorem physicalProfile_cond (p : ℝ)
    (W : Finset (B.ActiveCompletions flags known))
    (hpos : markedProfileLaw (↥region) d p
      (Finset.univ.map (B.physicalProfile flags known)) ≠ 0) :
    (markedProfileLaw (↥region) d p)[
      (↑((W ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.physicalProfile flags known)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.physicalProfile flags known)) : Set (MarkedProfile (↥region) d))] =
      (W.card : ℝ≥0∞) / (Fintype.card (B.ActiveCompletions flags known) : ℝ≥0∞) :=
  markedProfileLaw_cond_product p (B.physicalProfile flags known)
    (B.physicalProfile_respectsMarks flags known) W hpos


/-- The observed finite-box event, expressed only in terms of the physical
marked field, its exact activity mask, signs, and the reported pairings. -/
def ObservedProfile (w : MarkedProfile (↥region) d) : Prop :=
  RespectsMarks flags w ∧
    (∀ i v u, known i v = some u → (w i).2 v = u) ∧
    ∃ m : ∀ i : (↥region), CompatibleMatching (B.portMask i),
      (∀ i, (m i).val = (w i).2) ∧ RespectsDirection m ∧
        ∀ a : State d, a.1 ∈ region → (B.active a ↔
          Active (B.extendField m) (keptBonds region cuts) a)

theorem mem_physicalProfile_iff (w : MarkedProfile (↥region) d) :
    w ∈ Finset.univ.map (B.physicalProfile flags known) ↔ B.ObservedProfile flags known w := by
  constructor
  · intro hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hw
    refine ⟨B.physicalProfile_respectsMarks flags known x, ?_, B.complete x.1.val x.2.val,
      fun _ => rfl, B.complete_respectsDirection _ _, (B.complete_activity_iff _ _).mpr x.1.property.1⟩
    intro i v u hu
    change (B.complete x.1.val x.2.val i).val v = u
    by_cases hv : v ∈ B.portMask i
    · rw [B.complete_active_apply _ _ i ⟨v,hv⟩]
      exact (x.1.property.2 i ⟨v,hv⟩).2 u hu
    · rw [B.complete_inactive_apply _ _ i ⟨v,hv⟩]
      exact (x.2.property i ⟨v,hv⟩).2 u hu
  · rintro ⟨hmarks,hknown,m,hw,hd,ha⟩
    let P := B.localAssignmentEquiv (readLocalPairing m hd)
    let I : B.InactiveField := fun i => (compatibleMatchingEquiv (B.portMask i) (m i)).2
    have hc : B.complete P I = m := complete_readLocalPairing m hd
    have hpa := (B.complete_activity_iff P I).mp (hc.symm ▸ ha)
    have hA : B.ActiveReport flags known P := by
      intro i v
      have h := B.complete_active_apply P I i v
      rw [hc, hw i] at h
      exact ⟨fun hb => h.symm.trans (congrArg (fun f : Matching d => f v.val) ((hmarks i).2 hb)),
        fun u hu => h.symm.trans (hknown i v.val u hu)⟩
    have hI : B.InactiveReport flags known I := by
      intro i v
      have h := B.complete_inactive_apply P I i v
      rw [hc, hw i] at h
      exact ⟨fun hb => h.symm.trans (congrArg (fun f : Matching d => f v.val) ((hmarks i).2 hb)),
        fun u hu => h.symm.trans (hknown i v.val u hu)⟩
    refine Finset.mem_map.mpr ⟨(⟨P,hpa,hA⟩,⟨I,hI⟩),Finset.mem_univ _,?_⟩
    funext i
    exact Prod.ext (hmarks i).1.symm ((congrArg (fun q => (q i).val) hc).trans (hw i))

end LorentzMirror.Retention.BoxOrientation
