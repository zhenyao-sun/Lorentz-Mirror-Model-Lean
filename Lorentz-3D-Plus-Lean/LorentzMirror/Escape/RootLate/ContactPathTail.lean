import LorentzMirror.Escape.RootLate.ContactPosterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Retention.ArrowGraph

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

theorem support_terminalOf_eq (G : ArrowGraph V E) (P : G.DirectedAssignment)
    (Q : G.AcyclicAssignments) (a : E) :
    let q := G.supportAcyclicEquiv P Q
    G.supportGraph.terminalOf q.val q.property a = G.terminalOf Q.val Q.property a := by
  intro q
  apply (G.supportGraph.terminalOf_spec q.val q.property a).unique
  change EndsAt ((G.supportAcyclicEquiv P Q).val.next G.supportGraph) a _
  rw [G.supportAcyclic_next P Q]
  exact G.terminalOf_spec Q.val Q.property a

variable (G : ArrowGraph V E) {R : G.Reports} {contacts : Finset E}
  (hR : Nonempty (G.ReportCompletions R))

/-- The fraction of refined assignments having at most k nonzero
terminal weights at the actual degree-two midpoint contacts. -/
theorem contact_few_terminal_paths_ratio {I : Type*} [Fintype I] (label : I ↪ ↥contacts)
    (w : I → ℝ) (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (ContactCompression.site hR (label i)))^2 ≤ K *
      (G.contactCompression R contacts hR).graph.supportGraph.edgeEnergy u) :
    let H := (G.contactCompression R contacts hR).graph
    let D := Finset.univ.filter fun Q : H.AcyclicAssignments =>
      (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property
        (fun i => ContactCompression.depart hR (label i)) w z ≠ 0).card ≤ k
    (D.card : ℝ)/(Fintype.card H.AcyclicAssignments : ℝ) ≤ 4*K*k/(∑ i, w i)^2 := by
  intro H D
  let S := H.supportGraph
  let P : H.AcyclicAssignments := (G.contactCompression R contacts hR).completions
    (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  let e := H.supportAcyclicEquiv P.val
  letI : Fintype S.AcyclicAssignments := Fintype.ofEquiv _ e
  let depart := fun i => ContactCompression.depart hR (label i)
  let W := ∑ i, w i
  let mass (Q : H.AcyclicAssignments) := H.terminalPathMass Q.val Q.property depart w
  let energy (Q : H.AcyclicAssignments) := ∑ z, (mass Q z)^2
  let E (Q : S.AcyclicAssignments) := ∑ z, (S.terminalPathMass Q.val Q.property depart w z)^2
  have heq (Q : H.AcyclicAssignments) : E (e Q) = energy Q := by
    dsimp only [E,energy,mass]
    unfold terminalPathMass
    simp only [e,S,support_terminalOf_eq]
  have hX : (0:ℝ) < Fintype.card H.AcyclicAssignments := by
    haveI : Nonempty H.AcyclicAssignments := ⟨P⟩
    exact_mod_cast Fintype.card_pos
  have henergy : (∑ Q, energy Q)/(Fintype.card H.AcyclicAssignments : ℝ) ≤ 4*K := by
    have hs : (∑ Q, E Q)/(Fintype.card S.AcyclicAssignments : ℝ) ≤ 4*K :=
      S.expected_path_mass_sq_le_four_dual (label.trans (ContactCompression.site hR))
        (fun i => ContactCompression.arrive hR (label i)) depart w K hw
        (fun i => ContactCompression.support_head_contact hR (label i))
        (fun i => ContactCompression.support_tail_contact hR (label i))
        (fun i => ContactCompression.support_head_unique hR (label i))
        (fun i => ContactCompression.support_tail_unique hR (label i))
        (fun i => ContactCompression.support_contact_exit_card hR (label i))
        H.support_has_exit (S.balanced_of_assignment (e P).val) ⟨e P⟩ hdual hK
    have hsum : (∑ Q, energy Q) = ∑ Q, E Q := by
      rw [← Fintype.sum_equiv e]
      intro Q
      exact (heq Q).symm
    rwa [hsum,Fintype.card_congr e]
  have hpoint (Q : H.AcyclicAssignments) (hQ : Q ∈ D) : W^2 ≤ (k:ℝ)*energy Q := by
    have ht := totalMass_sq_le_pathCount (mass Q)
    rw [show ∑ z, mass Q z = W from H.sum_terminalPathMass_eq Q.val Q.property depart w] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hQ).2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum : (D.card:ℝ)*W^2 ≤ k*∑ Q : H.AcyclicAssignments, energy Q := by
    calc
      _ = ∑ _ ∈ D, W^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ Q ∈ D, (k:ℝ)*energy Q := Finset.sum_le_sum hpoint
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun Q _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply (le_div_iff₀ (sq_pos_of_pos hWpos)).mpr
  calc
    _ = ((D.card:ℝ)*W^2)/(Fintype.card H.AcyclicAssignments : ℝ) := by ring
    _ ≤ (k:ℝ)*((∑ Q : H.AcyclicAssignments, energy Q)/(Fintype.card H.AcyclicAssignments : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum hX.le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      linarith only [hh]

end LorentzMirror.Retention.ArrowGraph

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Retention.ArrowGraph
open LorentzMirror.Escape.RootLate

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  (origin : Site d) (width : ℕ)

theorem contactFairProfile_environment
    (q : (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments)
    (J : B.InactiveCompletions flags known) :
    profileEnvironment region ((B.contactFairProfile flags known hW origin width) (q,J)).1 =
      B.extendField (B.complete ((B.physicalContactAssignments flags known hW origin width).symm q).val J.val) := by
  let e := B.compressedCompletionsEquiv flags known hW
  let f := B.physicalContactAssignments flags known hW origin width
  change B.extendField (B.complete (e.symm (e (f.symm q))).val J.val) = _
  rw [e.symm_apply_apply]

/-- A good event guaranteed at every assignment with enough distinct
weighted terminals inherits the finite contact-graph tail. -/
private theorem inactiveSlice_contact_event_tail (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (K : ℝ) (k : ℕ) (T : Set (FairProfile region cuts))
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (hcert : let H := (B.physicalContactCompression flags known hW origin width).graph
      ∀ Q : H.AcyclicAssignments,
        k < (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property
          (fun i => ContactCompression.depart (B.physicalContactFeasible flags known hW) (label i)) w z ≠ 0).card →
        (B.contactFairProfile flags known hW origin width) (Q,J) ∉ T) :
    ((fairProfileLaw region cuts p)[T |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      4*K*k/(∑ i, w i)^2 := by
  let H := (B.physicalContactCompression flags known hW origin width).graph
  let hR := B.physicalContactFeasible flags known hW
  let e := B.contactChoiceEquiv flags known hW origin width
  let D := Finset.univ.filter fun Q : H.AcyclicAssignments =>
    (Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property
      (fun i => ContactCompression.depart hR (label i)) w z ≠ 0).card ≤ k
  let μ := fairProfileLaw region cuts p
  let S : Set (FairProfile region cuts) := B.inactiveSlice flags known hW J
  let Y : Set (FairProfile region cuts) :=
    (D ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)
  have hsub : S ∩ T ⊆ S ∩ Y := by
    intro v hv
    obtain ⟨⟨q,j⟩,hpair,rfl⟩ := Finset.mem_map.mp hv.1
    have hj : j = J := Finset.mem_singleton.mp (Finset.mem_product.mp hpair).2
    subst j
    let Q := e.symm q
    have henv : (B.contactFairProfile flags known hW origin width) (Q,J) =
        (B.compressedFairProfile flags known hW) (q,J) := by
      change (B.compressedFairProfile flags known hW) (e Q,J) = _
      rw [e.apply_symm_apply]
    have hcard : Q ∈ D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_contra! hn
      exact hcert Q hn (henv.symm ▸ hv.2)
    exact ⟨hv.1,Finset.mem_map.mpr ⟨(Q,J),Finset.mem_product.mpr
      ⟨hcard,Finset.mem_singleton_self _⟩,henv⟩⟩
  have hmS : MeasurableSet S := MeasurableSet.of_discrete
  have hcond : μ[T | S] ≤ μ[Y | S] := by
    rw [cond_apply hmS,cond_apply hmS]
    exact mul_le_mul' le_rfl (measure_mono hsub)
  have hY : μ[Y | S] = (D.card : ℝ≥0∞)/(Fintype.card H.AcyclicAssignments : ℝ≥0∞) :=
    B.inactiveSlice_cond_contact flags known hW origin width p J D hpos
  have hfinite : μ[Y | S] ≠ ∞ := by
    rw [hY]
    haveI : Nonempty H.AcyclicAssignments := ⟨B.physicalContactAssignments flags known hW origin width
      (Classical.choice hW)⟩
    exact ENNReal.div_ne_top (by simp) (by simp [Fintype.card_ne_zero])
  refine (ENNReal.toReal_mono hfinite hcond).trans ?_
  rw [hY,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  exact B.graph.contact_few_terminal_paths_ratio hR label w K k hw hK hWpos hdual


/-- The refined dual budget controls the literal shortfall in the
number of physical paths on the original fair inactive slice. -/
theorem inactiveSlice_few_face_contact_paths (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (obs : Finset (State d)) (K : ℝ) (k : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (hkept : ∀ i, physicalBond (B.travel (label i).val) ∈ keptBonds region cuts)
    (hobs : ∀ i, B.travel (label i).val ∈ obs) :
    ((fairProfileLaw region cuts p)[
      {v | ¬ ObservesPaths (profileEnvironment region v.1) (keptBonds region cuts) obs (k+1)} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      4*K*k/(∑ i, w i)^2 := by
  apply B.inactiveSlice_contact_event_tail flags known hW origin width p J hpos label w K k _
    hw hK hWpos hdual
  intro H Q hn
  change ¬ ¬ ObservesPaths _ _ _ _
  rw [B.contactFairProfile_environment flags known hW origin width Q J]
  apply not_not_intro
  obtain ⟨s,hs,hconn⟩ := (B.physicalFaceContact_terminalMass_observations flags known hW origin width
    J label w obs hkept hobs Q).2
  let A := Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property
    (fun i => ContactCompression.depart (B.physicalContactFeasible flags known hW) (label i)) w z ≠ 0
  let sub : Fin (k+1) ↪ Fin A.card :=
    ⟨fun i => ⟨i.val,i.isLt.trans_le hn⟩,fun _ _ h =>
      Fin.ext (congrArg (fun x : Fin A.card => x.val) h)⟩
  exact ⟨s ∘ sub,fun i => hs (sub i),fun _ _ h => hconn (sub.injective.ne h)⟩

/-- Enough literal box terminals through the selected face contacts
certify the original good exterior report. -/
theorem inactiveSlice_bad_exterior_face_contacts (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) {side : ℕ} (box : LongRootBox d side)
    (hdim : 0 < d) (hcut : cuts = ∅) (hbox : box.keep = (↑region : Set (Site d)))
    (κ : ℝ) (hp : 0 < p) (K : ℝ) (k : ℕ)
    (hthreshold : (Fintype.card (Port d) : ℝ)*κ*(side:ℝ)^(d-1)/(p*side) ≤ (k+1:ℕ))
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (hkept : ∀ i, physicalBond (B.travel (label i).val) ∈ keptBonds region cuts)
    (hobs : ∀ i, (B.travel (label i).val).1 ∈ gridRegion box.low box.sign side ∨
      (reverseState (B.travel (label i).val)).1 ∈ gridRegion box.low box.sign side) :
    let outside := region \ gridRegion box.low box.sign side
    ((fairProfileLaw region cuts p)[
      {v | outside.restrict (profileEnvironment region v.1) ∉ goodRootExteriorReports box region p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))]).toReal ≤
      4*K*k/(∑ i, w i)^2 := by
  intro outside
  subst cuts
  apply B.inactiveSlice_contact_event_tail flags known hW origin width p J hpos label w K k _
    hw hK hWpos hdual
  intro H Q hn
  change ¬ ¬ (outside.restrict (profileEnvironment region
    ((B.contactFairProfile flags known hW origin width) (Q,J)).1) ∈ _)
  rw [B.contactFairProfile_environment flags known hW origin width Q J]
  apply not_not_intro
  let obs := Finset.univ.image (fun i => B.travel (label i).val)
  obtain ⟨term,hterm⟩ := (B.physicalFaceContact_terminalMass_observations flags known hW origin width
    J label w obs hkept (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) Q).1
  refine exteriorReport_good_of_boxTerminals box hdim region _ hbox term ?_ p κ hp ?_
  · intro z
    obtain ⟨m,hm,ho⟩ := hterm z
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ho
    rcases hobs i with hi | hi
    · exact ⟨m, hm.le, he ▸ hi⟩
    · refine ⟨m+1, hm, ?_⟩
      rw [stateAt_succ, ← he]
      exact hi
  · refine hthreshold.trans ?_
    rw [Fintype.card_coe]
    exact_mod_cast hn

/-- A sufficiently small refined dual budget gives the half-mass
comparison for the actual good exterior on this fair slice. -/
theorem inactiveSlice_good_exterior_face_contacts_half (p : ℝ) (J : B.InactiveCompletions flags known)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0)
    {I : Type*} [Fintype I] (label : I ↪ ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) {side : ℕ} (box : LongRootBox d side)
    (hdim : 0 < d) (hcut : cuts = ∅) (hbox : box.keep = (↑region : Set (Site d)))
    (κ : ℝ) (hp : 0 < p) (K : ℝ) (k : ℕ)
    (hthreshold : (Fintype.card (Port d) : ℝ)*κ*(side:ℝ)^(d-1)/(p*side) ≤ (k+1:ℕ))
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hWpos : 0 < ∑ i, w i)
    (hdual : ∀ u, (∑ i, w i * u (B.physicalContactSite flags known hW origin width (label i)))^2 ≤ K *
      (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u)
    (hkept : ∀ i, physicalBond (B.travel (label i).val) ∈ keptBonds region cuts)
    (hobs : ∀ i, (B.travel (label i).val).1 ∈ gridRegion box.low box.sign side ∨
      (reverseState (B.travel (label i).val)).1 ∈ gridRegion box.low box.sign side)
    (hratio : (4*K*k)/(∑ i, w i)^2 ≤ 1/2) :
    let outside := region \ gridRegion box.low box.sign side
    (1/2 : ℝ≥0∞) ≤ (fairProfileLaw region cuts p)[
      {v | outside.restrict (profileEnvironment region v.1) ∈ goodRootExteriorReports box region p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))] := by
  intro outside
  let μ := fairProfileLaw region cuts p
  let S : Set (FairProfile region cuts) := B.inactiveSlice flags known hW J
  let G : Set (FairProfile region cuts) :=
    {u | outside.restrict (profileEnvironment region u.1) ∈ goodRootExteriorReports box region p κ}
  haveI : IsProbabilityMeasure μ := by
    constructor
    have h := Measure.map_apply (μ := μ)
      (show Measurable (Sigma.fst : FairProfile region cuts → MarkedProfile region d) from
        Measurable.of_discrete) MeasurableSet.univ
    rwa [fairProfileLaw_map_fst,Set.preimage_univ,measure_univ,eq_comm] at h
  haveI : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hpos
  have hb := (B.inactiveSlice_bad_exterior_face_contacts flags known hW origin width p J hpos
    label w box hdim hcut hbox κ hp K k hthreshold hw hK hWpos hdual hkept hobs).trans hratio
  change (μ[|S] Gᶜ).toReal ≤ 1/2 at hb
  have hmass : (μ[|S] G).toReal + (μ[|S] Gᶜ).toReal = 1 := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ[|S])
      (show MeasurableSet G from MeasurableSet.of_discrete))
    simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_univ,ENNReal.toReal_one] using h
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_div,ENNReal.toReal_one]
  norm_num
  linarith

end LorentzMirror.Retention.BoxOrientation
