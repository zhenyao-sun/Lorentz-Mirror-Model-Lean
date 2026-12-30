import LorentzMirror.Escape.Retention.PhysicalCompression
import LorentzMirror.Escape.Retention.PhysicalSigns

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

variable {d : ℕ} (region : Finset (Site d)) (cuts : Set (PhysicalBond d))

/-- Any finite profile defines the same physical box experiment when
extended by straight matchings outside the box. -/
noncomputable def profileEnvironment (w : MarkedProfile (↥region) d) : Environment d :=
  fun x => if hx : x ∈ region then (w ⟨x,hx⟩).2 else Matching.straight d

namespace HalfSigns

noncomputable instance (ω : Environment d) : Fintype (HalfSigns ω region cuts) :=
  Fintype.ofEquiv _ (terminalSignEquiv ω region cuts).symm

theorem card_eq_pow (ω : Environment d) :
    Fintype.card (HalfSigns ω region cuts) =
      2 ^ (Nat.card (BoxTerminal region cuts) / 2) := by
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (terminalSignEquiv ω region cuts)]
  exact box_path_orientation_count ω region cuts

@[ext] theorem ext {ω : Environment d} {s t : HalfSigns ω region cuts}
    (h : s.sign = t.sign) : s = t := by
  cases s
  cases t
  cases h
  rfl

end HalfSigns

/-- A marked field together with the signs obtained by independent fair
orientation of each actual terminal path. -/
abbrev FairProfile := Σ w : MarkedProfile (↥region) d, HalfSigns (profileEnvironment region w) region cuts

instance : MeasurableSpace (FairProfile region cuts) := ⊤

instance : MeasurableSingletonClass (FairProfile region cuts) := ⟨fun _ => trivial⟩

/-- An atom in the joint law has the original marked-field mass times the
probability of its unique list of fair path coins. The number of such
lists depends only on the fixed boundary and cut data. -/
noncomputable def fairProfileAtom (p : ℝ) (a : FairProfile region cuts) : ℝ≥0∞ :=
  markedProfileLaw (↥region) d p {a.1} *
    (Fintype.card (HalfSigns (profileEnvironment region a.1) region cuts) : ℝ≥0∞)⁻¹

noncomputable def fairProfileLaw (p : ℝ) : Measure (FairProfile region cuts) :=
  Measure.sum (fun a => fairProfileAtom region cuts p a • Measure.dirac a)

private theorem fairProfileLaw_finset (p : ℝ) (F : Finset (FairProfile region cuts)) :
    fairProfileLaw region cuts p F = ∑ a ∈ F, fairProfileAtom region cuts p a := by
  rw [fairProfileLaw,Measure.sum_apply _ (show MeasurableSet (F : Set (FairProfile region cuts)) from trivial)]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (show MeasurableSet
    (F : Set (FairProfile region cuts)) from trivial), smul_eq_mul, Set.indicator_apply,
    Finset.mem_coe, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_sum (s := F)]
  · exact Finset.sum_congr rfl fun a ha => if_pos ha
  · intro a ha
    exact if_neg ha

/-- Forgetting the fair coins recovers exactly the original marked-profile
measure. This verifies the normalization of the augmented experiment. -/
theorem fairProfileLaw_map_fst (p : ℝ) :
    (fairProfileLaw region cuts p).map Sigma.fst = markedProfileLaw (↥region) d p := by
  have hm : Measurable (Sigma.fst : FairProfile region cuts → MarkedProfile (↥region) d) :=
    fun _ _ => trivial
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  let F : Finset (FairProfile region cuts) :=
    Finset.univ.filter fun a => a.1 = w
  have hF : Sigma.fst ⁻¹' ({w} : Set (MarkedProfile (↥region) d)) =
      (F : Set (FairProfile region cuts)) := by ext a; simp [F]
  rw [hF,fairProfileLaw_finset]
  let f : HalfSigns (profileEnvironment region w) region cuts ↪ FairProfile region cuts :=
    ⟨fun x => ⟨w,x⟩,fun x y h => by
      change (⟨w,x⟩ : FairProfile region cuts) = ⟨w,y⟩ at h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hf : F = Finset.univ.map f := by
    apply Finset.ext
    rintro ⟨u,s⟩
    constructor
    · intro h
      have he : u = w := (Finset.mem_filter.mp h).2
      subst u
      exact Finset.mem_map.mpr ⟨s,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨t,_,ht⟩ := Finset.mem_map.mp h
      have he : w = u := congrArg Sigma.fst ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩
  rw [hf,Finset.sum_map]
  change (∑ _ : HalfSigns (profileEnvironment region w) region cuts,
    markedProfileLaw (↥region) d p {w} *
      (Fintype.card (HalfSigns (profileEnvironment region w) region cuts) : ℝ≥0∞)⁻¹) = _
  have hn : (Fintype.card (HalfSigns (profileEnvironment region w) region cuts) : ℝ≥0∞) ≠ 0 := by
    have hp : 0 < Fintype.card (HalfSigns (profileEnvironment region w) region cuts) := by
      rw [HalfSigns.card_eq_pow]
      positivity
    exact_mod_cast hp.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm (↑(Fintype.card _) : ℝ≥0∞),mul_assoc,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),mul_one]

/-- At fixed flags every decorated profile has the same atom mass. -/
theorem fairProfileAtom_eq_of_flags (p : ℝ) {flags : ↥region → Bool}
    {a : FairProfile region cuts} (h : RespectsMarks flags a.1) :
    fairProfileAtom region cuts p a =
      flagProfileWeight d p flags * ((2 ^ (Nat.card (BoxTerminal region cuts) / 2) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [fairProfileAtom,markedProfileLaw_atom p h,HalfSigns.card_eq_pow]


/-- In a finite positive-probability decorated exposure fixing the marks,
all joint counts can be taken uniformly. -/
theorem fairProfileLaw_cond_of_flags (p : ℝ) {flags : ↥region → Bool}
    (F D : Finset (FairProfile region cuts)) (hD : D ⊆ F)
    (hF : ∀ a ∈ F, RespectsMarks flags a.1)
    (hpos : fairProfileLaw region cuts p F ≠ 0) :
    (fairProfileLaw region cuts p)[(D : Set (FairProfile region cuts)) | (F : Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) / (F.card : ℝ≥0∞) := by
  let c := flagProfileWeight d p flags *
    ((2 ^ (Nat.card (BoxTerminal region cuts) / 2) : ℕ) : ℝ≥0∞)⁻¹
  have count (T : Finset (FairProfile region cuts)) (hT : T ⊆ F) :
      fairProfileLaw region cuts p T = (T.card : ℝ≥0∞) * c := by
    rw [fairProfileLaw_finset]
    exact (Finset.sum_congr rfl (fun a ha =>
      fairProfileAtom_eq_of_flags region cuts p (hF a (hT ha)))).trans (by simp only [Finset.sum_const,nsmul_eq_mul,c])
  have hDF : (D : Set (FairProfile region cuts)) ⊆ F := hD
  have hfin : fairProfileLaw region cuts p F ≠ ∞ := by
    have hle : fairProfileLaw region cuts p F ≤ fairProfileLaw region cuts p Set.univ :=
      measure_mono (Set.subset_univ _)
    have ht := Measure.map_apply (μ := fairProfileLaw region cuts p)
      (show Measurable (Sigma.fst : FairProfile region cuts → MarkedProfile (↥region) d) from
        fun _ _ => trivial) MeasurableSet.univ
    rw [Set.preimage_univ,fairProfileLaw_map_fst] at ht
    rw [← ht] at hle
    exact ne_top_of_le_ne_top (measure_ne_top _ _) hle
  rw [cond_apply (show MeasurableSet (F : Set (FairProfile region cuts)) from trivial),
    Set.inter_eq_right.mpr hDF,count F (Finset.Subset.refl _),count D hD]
  rw [count F (Finset.Subset.refl _)] at hpos hfin
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hpos
  have hcard0 : (F.card : ℝ≥0∞) ≠ 0 := left_ne_zero_of_mul hpos
  have hct : c ≠ ∞ := by
    intro ht
    rw [ht,ENNReal.mul_top hcard0] at hfin
    exact hfin rfl
  rw [ENNReal.mul_inv (Or.inl hcard0) (Or.inr hc0), div_eq_mul_inv]
  calc
    _ = (↑D.card * (↑F.card)⁻¹) * (c⁻¹ * c) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hct,mul_one]

end LorentzMirror.Retention

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))

/-- Agreement between the observed arrow directions and actual full-path
signs, tested on each physical active half-incidence. -/
def SignsAgree (a : FairProfile region cuts) : Prop :=
  ∀ v : ActiveHalf (profileEnvironment region a.1) region cuts,
    a.2.sign v = decide (B.outward v.val)

private noncomputable def signsOfCompatible
    (m : ∀ i : ↥region, CompatibleMatching (B.portMask i))
    (hdir : RespectsDirection m)
    (hmask : ∀ a : State d, a.1 ∈ region →
      (B.active a ↔ Active (B.extendField m) (keptBonds region cuts) a)) :
    HalfSigns (B.extendField m) region cuts where
  sign a := decide (B.outward a.val)
  reverse_sign a h := by
    have hf := B.flip a.val h ((hmask a.val a.property.1).mpr a.property.2)
    change decide (B.outward (reverseState a.val)) = !decide (B.outward a.val)
    by_cases ha : B.outward a.val
    · have hrev : ¬ B.outward (reverseState a.val) := fun h => (hf.mp h) ha
      simp [ha,hrev]
    · simp [ha,hf.mpr ha]
  scatter_sign a := by
    have hf := hdir a.val a.property.1 ((hmask a.val a.property.1).mpr a.property.2)
    change decide (B.outward (localMate (B.extendField m) a.val)) = !decide (B.outward a.val)
    by_cases ha : B.outward a.val
    · have hrev : ¬ B.outward (localMate (B.extendField m) a.val) := fun h => (hf.mp h) ha
      simp [ha,hrev]
    · simp [ha,hf.mpr ha]

private theorem signsOfCompatible_spec
    (m : ∀ i : ↥region, CompatibleMatching (B.portMask i))
    (hdir : RespectsDirection m)
    (hmask : ∀ a : State d, a.1 ∈ region →
      (B.active a ↔ Active (B.extendField m) (keptBonds region cuts) a))
    {ω : Environment d} (h : B.extendField m = ω) :
    ∀ v : ActiveHalf ω region cuts,
      (h ▸ signsOfCompatible B m hdir hmask).sign v = decide (B.outward v.val) := by
  cases h
  intro v
  rfl

/-- Given a compatible marked field, the observed arrow directions
specify exactly one outcome of the fair path signs. -/
theorem existsUnique_signs_of_observed {w : MarkedProfile (↥region) d}
    (h : B.ObservedProfile flags known w) :
    ∃! s : HalfSigns (profileEnvironment region w) region cuts,
      B.SignsAgree ⟨w,s⟩ := by
  obtain ⟨_,_,m,hm,hdir,hmask⟩ := h
  have henv : B.extendField m = profileEnvironment region w := by
    funext x
    by_cases hx : x ∈ region
    · simpa only [extendField,profileEnvironment,dite_eq_left hx] using hm ⟨x,hx⟩
    · simp [extendField,profileEnvironment,hx]
  let s : HalfSigns (profileEnvironment region w) region cuts :=
    henv ▸ signsOfCompatible B m hdir hmask
  have hs : B.SignsAgree ⟨w,s⟩ := signsOfCompatible_spec B m hdir hmask henv
  refine ⟨s,hs,?_⟩
  intro t ht
  ext1
  funext v
  exact (ht v).trans (hs v).symm

variable (hW : Nonempty (B.ActiveCompletions flags known))


/-- The field plus its unique fair sign outcome on the observed arrow
event, parametrized by every compressed assignment and inactive completion. -/
noncomputable def compressedFairProfile :
    ((B.physicalCompression flags known hW).graph.AcyclicAssignments × B.InactiveCompletions flags known) ↪ FairProfile region cuts where
  toFun X :=
    let w := B.compressedPhysicalProfile flags known hW X
    let h : B.ObservedProfile flags known w :=
      (B.mem_compressedPhysicalProfile_iff flags known hW w).mp
        (Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩)
    ⟨w,(B.existsUnique_signs_of_observed flags known h).exists.choose⟩
  inj' X Y h := (B.compressedPhysicalProfile flags known hW).injective (congrArg Sigma.fst h)

private theorem compressedFairProfile_signs (X : (B.physicalCompression flags known hW).graph.AcyclicAssignments × B.InactiveCompletions flags known) :
    B.SignsAgree (B.compressedFairProfile flags known hW X) :=
  (B.existsUnique_signs_of_observed flags known
    ((B.mem_compressedPhysicalProfile_iff flags known hW _).mp
      (Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩))).exists.choose_spec

private theorem fairProfile_eq_of_agrees {a b : FairProfile region cuts}
    (h : a.1 = b.1) (ha : B.SignsAgree a) (hb : B.SignsAgree b) : a = b := by
  rcases a with ⟨w,s⟩
  rcases b with ⟨u,t⟩
  change w = u at h
  subst u
  congr 1
  apply HalfSigns.ext
  funext v
  exact (ha v).trans (hb v).symm

/-- The decorated exposure is exactly the physical event together with
the specified signs, in both directions. -/
theorem mem_compressedFairProfile_iff (a : FairProfile region cuts) :
    a ∈ Finset.univ.map (B.compressedFairProfile flags known hW) ↔
      B.ObservedProfile flags known a.1 ∧ B.SignsAgree a := by
  constructor
  · intro ha
    obtain ⟨X,_,rfl⟩ := Finset.mem_map.mp ha
    have h : B.compressedPhysicalProfile flags known hW X ∈
        Finset.univ.map (B.compressedPhysicalProfile flags known hW) :=
      Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩
    exact ⟨(B.mem_compressedPhysicalProfile_iff flags known hW _).mp h,
      (B.existsUnique_signs_of_observed flags known
        ((B.mem_compressedPhysicalProfile_iff flags known hW _).mp h)).exists.choose_spec⟩
  · rintro ⟨h,hs⟩
    obtain ⟨X,_,hX⟩ := Finset.mem_map.mp ((B.mem_compressedPhysicalProfile_iff flags known hW _).mpr h)
    refine Finset.mem_map.mpr ⟨X,Finset.mem_univ _,?_⟩
    exact B.fairProfile_eq_of_agrees hX (B.compressedFairProfile_signs flags known hW X) hs


/-- Conditional on the actual marks, physical reports, and observed
signs in the independent fair-sign experiment, every acyclic compressed
assignment and compatible inactive completion have the same weight. -/
theorem compressedFairProfile_cond (p : ℝ)
    (D : Finset ((B.physicalCompression flags known hW).graph.AcyclicAssignments ×
      B.InactiveCompletions flags known))
    (hpos : fairProfileLaw region cuts p (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0) :
    (fairProfileLaw region cuts p)[(↑(D.map (B.compressedFairProfile flags known hW)) :
      Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) /
        (Fintype.card ((B.physicalCompression flags known hW).graph.AcyclicAssignments ×
          B.InactiveCompletions flags known) : ℝ≥0∞) := by
  rw [fairProfileLaw_cond_of_flags region cuts p _ _
    (Finset.map_subset_map.mpr (Finset.subset_univ _)) (flags := flags) _ hpos,
    Finset.card_map,Finset.card_map,Finset.card_univ]
  intro a ha
  exact ((B.mem_compressedFairProfile_iff flags known hW a).mp ha).1.1


/-- Marginalizing the inactive pairings gives the exact posterior on
acyclic compressed assignments, even in the fair-sign augmented law. -/
theorem compressedFairProfile_cond_active (p : ℝ)
    (D : Finset (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (hpos : fairProfileLaw region cuts p (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0) :
    (fairProfileLaw region cuts p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) |
      (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) /
        (Fintype.card (B.physicalCompression flags known hW).graph.AcyclicAssignments : ℝ≥0∞) := by
  let I := B.InactiveCompletions flags known
  have hI : (Fintype.card I : ℝ≥0∞) ≠ 0 := by
    intro hz
    have hi : IsEmpty I := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hz)
    have hz' : (Finset.univ : Finset
        ((B.physicalCompression flags known hW).graph.AcyclicAssignments × I)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun x _ => hi.false x.2
    exact hpos (by simp only [hz',Finset.map_empty,Finset.coe_empty,measure_empty])
  rw [B.compressedFairProfile_cond flags known hW p _ hpos,Finset.card_product,
    Fintype.card_prod,Finset.card_univ,Nat.cast_mul,Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ hI (ENNReal.natCast_ne_top _)

end LorentzMirror.Retention.BoxOrientation
