import LorentzMirror.Escape.RootLate.ContactPathTail
import LorentzMirror.Escape.Retention.FirstEntry

namespace LorentzMirror.Retention.BoxOrientation

open ArrowGraph
open scoped Classical BigOperators

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  (origin : Site d) (width : ℕ)

/-- Distinct weighted terminals of the refined report give distinct first
entries on the original physical arrows. Loads may be on outer terminal bonds. -/
theorem physicalFaceContact_firstEntries_of_path_hit
    {I : Type*} [Fintype I] (label : I → ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (inside : Set B.Label)
    (hinside : ∀ (P : B.ActiveCompletions flags known) i, ∃ hit ∈ inside,
      P.val.Follows B.graph hit (label i).val)
    (Q : (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments) :
    let C := B.physicalContactCompression flags known hW origin width
    let T := Finset.univ.filter fun z => C.graph.terminalPathMass Q.val Q.property
      (fun i => ContactCompression.depart (B.physicalContactFeasible flags known hW) (label i)) w z ≠ 0
    let P := (B.physicalContactAssignments flags known hW origin width).symm Q
    ∃ source : ↥T ↪ B.graph.Source, ∃ first : ↥T ↪ inside,
      ∀ z, EndsAt (eraseAt (P.val.next B.graph) inside) (source z).val (first z).val := by
  intro C T P
  let hR := B.physicalContactFeasible flags known hW
  let R := B.activeReportsEquiv flags known hW P
  let A := B.graph.contactAssignmentEquiv (B.physicalReports flags known)
    (B.physicalFaceContacts origin width) R
  have hQ : C.completions A = Q :=
    (B.physicalContactAssignments flags known hW origin width).apply_symm_apply Q
  let depart := fun i => ContactCompression.depart hR (label i)
  let L := ContactCompression.contraction
    (contacts := B.physicalFaceContacts origin width) hR
  have ha (z : ↥T) : ∃ i, C.graph.terminalOf Q.val Q.property (depart i) = z.val := by
    have hz := (Finset.mem_filter.mp z.property).2
    by_contra! h
    exact hz (by simp [terminalPathMass,h,depart])
  choose i hi using ha
  let hit (z : ↥T) := (label (i z)).val
  have hinj : Function.Injective (fun z : ↥T =>
      B.graph.terminalOf P.val P.property.1 (hit z)) := by
    intro z z' hz
    have he (a : ↥T) : a.val =
        L.label (.inr (B.graph.terminalOf P.val P.property.1 (hit a))) := by
      have h := ContactCompression.terminalOf_depart hR R (label (i a))
      change C.graph.terminalOf (C.completions A).val (C.completions A).property (depart (i a)) = _ at h
      rw [hQ] at h
      exact (hi a).symm.trans h
    exact Subtype.ext ((he z).trans ((congrArg (fun z => L.label (.inr z)) hz).trans (he z').symm))
  choose entry hent hpath using fun z : ↥T => hinside P (i z)
  have he (z : ↥T) : B.graph.terminalOf P.val P.property.1 (entry z) =
      B.graph.terminalOf P.val P.property.1 (hit z) :=
    (B.graph.terminalOf_eq_iff P.val P.property.1).mpr (Or.inl (hpath z))
  choose start hs using fun z : ↥T => B.graph.exists_source_follows P.val P.property.1 (entry z)
  have ht (z : ↥T) : B.graph.terminalOf P.val P.property.1 (start z).val =
      B.graph.terminalOf P.val P.property.1 (hit z) :=
    ((B.graph.terminalOf_eq_iff P.val P.property.1).mpr (Or.inl (hs z))).trans (he z)
  have htInj : Function.Injective (fun z : ↥T =>
      B.graph.terminalOf P.val P.property.1 (start z).val) := by
    intro a b he
    exact hinj ((ht a).symm.trans (he.trans (ht b)))
  have hsInj : Function.Injective start := by
    intro a b he
    exact htInj (congrArg (fun z : B.graph.Source =>
      B.graph.terminalOf P.val P.property.1 z.val) he)
  obtain ⟨first,hfirst⟩ := B.graph.firstEntry_embedding P.val P.property.1 inside
    (fun z => (start z).val) entry hs hent htInj
  exact ⟨⟨start,hsInj⟩,first,hfirst⟩

/-- Distinct weighted terminals of the refined report give distinct first
entries on the original physical arrows. Loads may be on outer terminal bonds. -/
theorem physicalFaceContact_firstEntries
    {I : Type*} [Fintype I] (label : I → ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (inside : Set B.Label) (hinside : ∀ i, (label i).val ∈ inside)
    (Q : (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments) :
    let C := B.physicalContactCompression flags known hW origin width
    let T := Finset.univ.filter fun z => C.graph.terminalPathMass Q.val Q.property
      (fun i => ContactCompression.depart (B.physicalContactFeasible flags known hW) (label i)) w z ≠ 0
    let P := (B.physicalContactAssignments flags known hW origin width).symm Q
    ∃ source : ↥T ↪ B.graph.Source, ∃ first : ↥T ↪ inside,
      ∀ z, EndsAt (eraseAt (P.val.next B.graph) inside) (source z).val (first z).val :=
  B.physicalFaceContact_firstEntries_of_path_hit flags known hW origin width label w inside
    (fun _ i => ⟨(label i).val,hinside i,.refl⟩) Q

end LorentzMirror.Retention.BoxOrientation

namespace LorentzMirror.Retention.BoxOrientation

open ArrowGraph MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  (origin : Site d) (width : ℕ)

/-- The original inactive-slice law gives the exact shortfall bound for
distinct first-entry paths through selected physical contacts. -/
theorem inactiveSlice_few_contact_firstEntries_of_path_hit
    (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (inside : Set B.Label)
    (hinside : ∀ (P : B.ActiveCompletions flags known) i, ∃ hit ∈ inside,
      P.val.Follows B.graph hit (label i).val) :
    let H := (B.physicalContactCompression flags known hW origin width).graph
    let bad := Finset.univ.filter fun Q : H.AcyclicAssignments =>
      let P := (B.physicalContactAssignments flags known hW origin width).symm Q
      ¬ ∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ inside,
        ∀ z, EndsAt (eraseAt (P.val.next B.graph) inside) (source z).val (first z).val
    let event : Set (FairProfile region cuts) :=
      (bad ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)
    ((fairProfileLaw region cuts p)[event |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      4*K*k/(∑ i, w i)^2 := by
  intro H bad event
  let hR := B.physicalContactFeasible flags known hW
  let D := Finset.univ.filter fun Q : H.AcyclicAssignments =>
    (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property
      (fun i => ContactCompression.depart hR (label i)) w z ≠ 0).card ≤ k
  have hsub : bad ⊆ D := by
    intro Q hQ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! hcard
    have hbad := (Finset.mem_filter.mp hQ).2
    obtain ⟨source,first,hfirst⟩ := B.physicalFaceContact_firstEntries_of_path_hit flags known hW
      origin width label w inside hinside Q
    let T := Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property
      (fun i => ContactCompression.depart hR (label i)) w z ≠ 0
    let sub : Fin (k+1) ↪ ↥T := (Fin.castLEEmb hcard).trans T.equivFin.symm.toEmbedding
    exact hbad ⟨sub.trans source,sub.trans first,fun z => hfirst (sub z)⟩
  have he := B.inactiveSlice_cond_contact flags known hW origin width p J bad hpos
  change _ ≤ _
  rw [show event = ↑((bad ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)) from rfl,
    he, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Nat.cast_nonneg _)).trans
    (B.graph.contact_few_terminal_paths_ratio hR label w K k hw hK hWpos hdual)

/-- The original inactive-slice law gives the exact shortfall bound for
distinct first-entry paths through selected physical contacts. -/
theorem inactiveSlice_few_contact_firstEntries
    (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (inside : Set B.Label) (hinside : ∀ i, (label i).val ∈ inside) :
    let H := (B.physicalContactCompression flags known hW origin width).graph
    let bad := Finset.univ.filter fun Q : H.AcyclicAssignments =>
      let P := (B.physicalContactAssignments flags known hW origin width).symm Q
      ¬ ∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ inside,
        ∀ z, EndsAt (eraseAt (P.val.next B.graph) inside) (source z).val (first z).val
    let event : Set (FairProfile region cuts) :=
      (bad ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)
    ((fairProfileLaw region cuts p)[event |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      4*K*k/(∑ i, w i)^2 :=
  B.inactiveSlice_few_contact_firstEntries_of_path_hit flags known hW origin width p J hpos
    label w K k hw hK hWpos hdual inside (fun _ i => ⟨(label i).val,hinside i,.refl⟩)

end LorentzMirror.Retention.BoxOrientation
