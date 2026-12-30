import LorentzMirror.Homogenization.FiniteBoxAssigned
import LorentzMirror.Homogenization.RootedGraphStability

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

theorem physicalDartSite_namedCross_boxCut_mem (V : CutVolume d) (a : PhysicalDart d)
    (ha : physicalDartSite a ∈ V.sites) :
    physicalDartSite (namedCross (finiteBoxCut V) a) ∈ V.sites := by
  cases a with
  | inr a => exact ha
  | inl a =>
    by_cases h : finiteBoxCut V (physicalBond a) = true
    · rw [namedCross,ite_eq_left h]
      change a.1 ∈ V.sites
      exact ha
    · have hInside : ∀ x ∈ physicalBond a, x ∈ V.sites := by
        by_contra hn
        exact h (by simp [finiteBoxCut,hn])
      rw [namedCross,ite_eq_right h]
      change (reverseState a).1 ∈ V.sites
      exact hInside _ (Sym2.mem_mk_right _ _)

theorem physicalDartSite_namedTurn_eq (ω : Environment d) (K : Set (Site d))
    (a : PhysicalDart d) : physicalDartSite (namedTurn ω K a) = physicalDartSite a := by
  cases a with
  | inr a => rfl
  | inl a =>
    by_cases h : a.1 ∈ K <;> simp [namedTurn,physicalDartSite,h]

private theorem namedTurn_eq_of_inside (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (K : Set (Site d)) (a : PhysicalDart d)
    (ha : physicalDartSite a ∈ V.sites) :
    namedTurn ω K a = namedTurn η K a := by
  cases a with
  | inr a => rfl
  | inl a =>
    change a.1 ∈ V.sites at ha
    simp only [namedTurn,he a.1 ha]

theorem namedIterate_boxCut_mem (V : CutVolume d) (ω : Environment d)
    (K : Set (Site d)) (a : PhysicalDart d) (ha : physicalDartSite a ∈ V.sites) (n : ℕ) :
    physicalDartSite ((namedStep ω (finiteBoxCut V) K)^[n] a) ∈ V.sites := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change physicalDartSite (namedTurn ω K (namedCross (finiteBoxCut V)
      ((namedStep ω (finiteBoxCut V) K)^[n] a))) ∈ V.sites
    rw [physicalDartSite_namedTurn_eq]
    exact physicalDartSite_namedCross_boxCut_mem V _ ih

/-- A route in the boundary-killed box depends only on the matching
field inside that box. -/
theorem namedIterate_boxCut_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (K : Set (Site d)) (a : PhysicalDart d)
    (ha : physicalDartSite a ∈ V.sites) (n : ℕ) :
    (namedStep ω (finiteBoxCut V) K)^[n] a = (namedStep η (finiteBoxCut V) K)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact namedTurn_eq_of_inside V ω η he K _
      (physicalDartSite_namedCross_boxCut_mem V _ (namedIterate_boxCut_mem V η K a ha n))

/-- The finite named return is unchanged by replacing all the matchings
outside the box, including first returns to artificial terminals. -/
theorem namedReturn_boxCut_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (K : Set (Site d)) (a : PhysicalDart d)
    (ha : physicalDartSite a ∈ V.sites) :
    namedReturn ω (finiteBoxCut V) K a = namedReturn η (finiteBoxCut V) K a := by
  have ht (n : ℕ) : namedTurn ω K ((namedStep η (finiteBoxCut V) K)^[n] a) =
      namedTurn η K ((namedStep η (finiteBoxCut V) K)^[n] a) :=
    namedTurn_eq_of_inside V ω η he K _ (namedIterate_boxCut_mem V η K a ha n)
  unfold namedReturn
  simp only [namedIterate_boxCut_congr V ω η he K a ha,ht]

private theorem namedReturn_boxCut_head_mem (V : CutVolume d) (ω : Environment d)
    (K : Set (Site d)) (a : PhysicalDart d) (ha : physicalDartSite a ∈ V.sites)
    (n : ℕ) (b : PhysicalDart d) (h : namedReturn ω (finiteBoxCut V) K a = some (n,b)) :
    physicalDartSite b ∈ V.sites := by
  unfold namedReturn at h
  split at h
  · have hb : _ = b := congrArg Prod.snd (Option.some.inj h)
    exact hb ▸ namedIterate_boxCut_mem V ω K a ha _
  · contradiction

private theorem namedAssignedNext_boxCut_mem (V : CutVolume d) (ω : Environment d)
    (K : Set (Site d)) (a : PhysicalDart d) (ha : physicalDartSite a ∈ V.sites)
    (b : PhysicalDart d) (h : namedFirstReturnAssignedNext ω (finiteBoxCut V) K a = some b) :
    physicalDartSite b ∈ V.sites := by
  unfold namedFirstReturnAssignedNext at h
  cases hh : namedReturn ω (finiteBoxCut V) K a with
  | none => simp [hh] at h
  | some y =>
    rcases y with ⟨n,y⟩
    cases y with
    | inr y => simp [hh] at h
    | inl y =>
      simp only [hh,Option.some.injEq] at h
      rw [← h,physicalDartSite_namedTurn_eq]
      exact namedReturn_boxCut_head_mem V ω K a ha n (.inl y) hh

theorem namedAssignedNext_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (K : Set (Site d)) (a : PhysicalDart d)
    (ha : physicalDartSite a ∈ V.sites) :
    namedFirstReturnAssignedNext ω (finiteBoxCut V) K a =
      namedFirstReturnAssignedNext η (finiteBoxCut V) K a := by
  unfold namedFirstReturnAssignedNext
  rw [← namedReturn_boxCut_congr V ω η he K a ha]
  cases hh : namedReturn ω (finiteBoxCut V) K a with
  | none => rfl
  | some y =>
    rcases y with ⟨n,y⟩
    cases y with
    | inr y => rfl
    | inl y =>
      exact congrArg some (namedTurn_eq_of_inside V ω η he ∅ (.inl y)
        (namedReturn_boxCut_head_mem V ω K a ha n (.inl y) hh))

/-- The bounded first-route test only reads sampled matchings inside
the finite physical box, including its termination markers. -/
theorem namedAssignedPrefix_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (K : Set (Site d)) (a : PhysicalDart d)
    (ha : physicalDartSite a ∈ V.sites) (n : ℕ) :
    tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V) K) a n =
      tracePrefix (namedFirstReturnAssignedNext η (finiteBoxCut V) K) a n := by
  let P := namedFirstReturnAssignedNext ω (finiteBoxCut V) K
  let Q := namedFirstReturnAssignedNext η (finiteBoxCut V) K
  have hl (j : ℕ) : traceLabel P a j = traceLabel Q a j ∧
      ∀ b, traceLabel P a j = some b → physicalDartSite b ∈ V.sites := by
    induction j with
    | zero => exact ⟨rfl,fun b hb => Option.some.inj hb ▸ ha⟩
    | succ j ih =>
      rcases ih with ⟨heq,hin⟩
      cases hb : traceLabel P a j with
      | none =>
        have hc : traceLabel Q a j = none := heq.symm.trans hb
        simp [traceLabel,hb,hc]
      | some b =>
        have hc : traceLabel Q a j = some b := heq.symm.trans hb
        simp only [traceLabel,hb,hc,Option.bind_some]
        exact ⟨namedAssignedNext_boxMatching_congr V ω η he K b (hin b hb),fun c hc =>
          namedAssignedNext_boxCut_mem V ω K b (hin b hb) c hc⟩
  change tracePrefix P a n = tracePrefix Q a n
  induction n with
  | zero => rfl
  | succ j ih => simp only [tracePrefix,ih,(hl (j+1)).1]

/-- Activity in a finite physical graph is unchanged by matchings
outside the box. -/
theorem finiteBoxActive_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) : V.Active ω = V.Active η := by
  have hs : V.scatter ω = V.scatter η := by
    funext a
    cases a with
    | inl x => simp [CutVolume.scatter,he x.1.val x.1.property]
    | inr x => rfl
  unfold CutVolume.Active CutVolume.Joined
  rw [hs]

/-- Physically corresponding jumps get the same fair bit when a
matching field is replaced by its finite box restriction. -/
theorem sharedPhysicalForward_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (core : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : V.Jump ω core) (b : V.Jump η core)
    (hab : finiteDartName V a.val.val = finiteDartName V b.val.val) :
    (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)).forward a =
      (V.orientationFromSigns η core (sharedPhysicalPathSigns V η rank hr bits)).forward b := by
  let start₁ := V.pathEntry ω a.val
  let m := (V.alternating ω ∅).length start₁
  obtain ⟨k,hkm,htrace⟩ := V.pathEntry_spec ω a.val
  obtain ⟨s₀,hs₀⟩ := V.emptyCore_jump_is_terminal ω start₁
  obtain ⟨t₀,ht₀⟩ := V.emptyCore_jump_is_terminal ω (V.reverseJump ω ∅ start₁)
  let s := s₀.val.state
  let t := t₀.val.state
  let start₂ := V.terminalJump η ∅ s₀
  have hs : finiteDartName V start₁.val.val = .inr s :=
    congrArg (fun e : V.Jump ω ∅ => finiteDartName V e.val.val) hs₀
  have ht : finiteDartName V (V.reverseJump ω ∅ start₁).val.val = .inr t :=
    congrArg (fun e : V.Jump ω ∅ => finiteDartName V e.val.val) ht₀
  have hsite : physicalDartSite (.inr s) ∈ V.sites := s₀.val.1.property
  have hreturn := namedReturn_finiteBoxCut V ω ∅ start₁
  rw [Finset.coe_empty,hs,ht] at hreturn
  have hreturn₂ := hreturn
  rw [namedReturn_boxCut_congr V ω η he ∅ (.inr s) hsite] at hreturn₂
  have h1 := finiteDartName_iterate_boxCut V ω ∅ start₁.val k
  rw [Finset.coe_empty,hs,htrace] at h1
  have h2 := h1.symm
  rw [namedIterate_boxCut_congr V ω η he ∅ (.inr s) hsite k,hab] at h2
  exact (sharedPathForward_eq_of_namedBoxRoute V ω core rank hr bits a start₁ s t k m
    hkm hs hreturn h1.symm).trans
      (sharedPathForward_eq_of_namedBoxRoute V η core rank hr bits b start₂ s t k m
        hkm rfl hreturn₂ h2).symm

/-- A signed observed port depends only on the matching field inside
the finite box. -/
theorem finiteRootedGraphAt_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (hωη : ∀ x ∈ V.sites, ω x = η x) (core : Finset (Site d)) (mark : Site d → Bool)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : State d) :
    finiteRootedGraphAt V ω (sharedPhysicalPathSigns V ω rank hr bits) core mark a =
      finiteRootedGraphAt V η (sharedPhysicalPathSigns V η rank hr bits) core mark a := by
  let s₁ := sharedPhysicalPathSigns V ω rank hr bits
  let s₂ := sharedPhysicalPathSigns V η rank hr bits
  let H₁ := V.exposureBoxOrientation ω s₁
  let H₂ := V.exposureBoxOrientation η s₂
  change finiteRootedGraphAt V ω s₁ core mark a = finiteRootedGraphAt V η s₂ core mark a
  unfold finiteRootedGraphAt
  by_cases hs : a.1 ∈ V.sites
  · rw [dite_eq_left hs,dite_eq_left hs]
    let p : V.PortAt := (⟨a.1,hs⟩,a.2)
    have h₀ : p.state = a := by cases a; rfl
    have hA : H₁.active a ↔ H₂.active a := by
      rw [← h₀, V.exposureBoxOrientation_active ω s₁ p,
        V.exposureBoxOrientation_active η s₂ p,finiteBoxActive_congr V ω η hωη]
    have hO : H₁.outward a ↔ H₂.outward a := by
      have hf (h₁ : H₁.active a) (h₂ : H₂.active a) :
          (V.orientationFromSigns ω V.sites s₁).forward
            (V.elementaryJump ω (V.activeHalfDart ω ⟨a,h₁⟩)) =
          (V.orientationFromSigns η V.sites s₂).forward
            (V.elementaryJump η (V.activeHalfDart η ⟨a,h₂⟩)) :=
        sharedPhysicalForward_boxMatching_congr V ω η hωη V.sites rank hr bits _ _ rfl
      constructor
      · rintro ⟨h,ho⟩
        exact ⟨hA.mp h,(hf h (hA.mp h)).symm.trans ho⟩
      · rintro ⟨h,ho⟩
        exact ⟨hA.mpr h,(hf (hA.mpr h) h).trans ho⟩
    have hK : V.exposureKnown ω core ⟨a.1,hs⟩ a.2 = V.exposureKnown η core ⟨a.1,hs⟩ a.2 := by
      simp only [CutVolume.exposureKnown,hωη a.1 hs]
    change (V.cut (physicalBond a),mark a.1,decide (H₁.active a),decide (H₁.outward a),_) =
      (V.cut (physicalBond a),mark a.1,decide (H₂.active a),decide (H₂.outward a),_)
    rw [hK,propext hA,propext hO]
  · rw [dite_eq_right hs,dite_eq_right hs]

private theorem finiteChartEnd_of_noArrow (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core) (a : State d)
    (h : ¬ ∃ e, physicalArrowName V ω core O e = .inl a) :
    (physicalPortWalkChart V ω core O).jumpEnd a = .inl a := by
  unfold physicalPortWalkChart
  exact dite_eq_right h

private theorem physicalChart_eq {A D : PortWalkChart d}
    (ho : A.outgoing = D.outgoing) (he : A.jumpEnd = D.jumpEnd) : A = D := by
  cases A
  cases D
  cases ho
  cases he
  rfl

set_option maxHeartbeats 600000 in
/-- The signed finite transition chart only reads the matching field
inside the box. All common tapes therefore use the same chart after
extending the sampled finite matching outside the box. -/
theorem physicalPortWalkChart_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (hωη : ∀ x ∈ V.sites, ω x = η x) (core : Finset (Site d)) (hcore : core ⊆ V.sites)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    physicalPortWalkChart V ω core
      (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)) =
    physicalPortWalkChart V η core
      (V.orientationFromSigns η core (sharedPhysicalPathSigns V η rank hr bits)) := by
  let O₁ := V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)
  let O₂ := V.orientationFromSigns η core (sharedPhysicalPathSigns V η rank hr bits)
  let name₁ := physicalArrowName V ω core O₁
  let name₂ := physicalArrowName V η core O₂
  have ha (a : State d) (hsite : a.1 ∈ V.sites) :
      Retention.Active ω (Retention.keptBonds V.sites V.cuts) a ↔
      Retention.Active η (Retention.keptBonds V.sites V.cuts) a := by
    let p : V.PortAt := (⟨a.1,hsite⟩,a.2)
    change Retention.Active ω (Retention.keptBonds V.sites V.cuts) p.state ↔ _
    rw [← V.active_iff_retention ω p,finiteBoxActive_congr V ω η hωη,V.active_iff_retention η p]
    cases a
    rfl
  have he (a : State d) : (∃ e, name₁ e = .inl a) ↔ ∃ e, name₂ e = .inl a := by
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨hk,hact⟩ := jump_name_site_facts V ω core e.val a he
      obtain ⟨f,hf⟩ := active_siteJump_name V η core a (hcore hk) hk ((ha a (hcore hk)).mp hact)
      have hs := sharedPhysicalForward_boxMatching_congr V ω η hωη core rank hr bits
        e.val f (he.trans hf.symm)
      exact ⟨⟨f,hs.symm.trans e.property⟩,hf⟩
    · rintro ⟨e,he⟩
      obtain ⟨hk,hact⟩ := jump_name_site_facts V η core e.val a he
      obtain ⟨f,hf⟩ := active_siteJump_name V ω core a (hcore hk) hk ((ha a (hcore hk)).mpr hact)
      have hs := sharedPhysicalForward_boxMatching_congr V ω η hωη core rank hr bits
        f e.val (hf.trans he.symm)
      exact ⟨⟨f,hs.trans e.property⟩,hf⟩
  change physicalPortWalkChart V ω core O₁ = physicalPortWalkChart V η core O₂
  apply physicalChart_eq
  · funext x
    ext p
    exact (mem_physicalOutgoingPorts_iff V ω core O₁ x p).trans
      ((he (x,p)).trans (mem_physicalOutgoingPorts_iff V η core O₂ x p).symm)
  · funext a
    by_cases h : ∃ e, name₁ e = .inl a
    · obtain ⟨e,he₁⟩ := h
      obtain ⟨f,he₂⟩ := (he a).mp ⟨e,he₁⟩
      rw [physicalPortWalkChart_jumpEnd V ω core O₁ e a he₁,
        physicalPortWalkChart_jumpEnd V η core O₂ f a he₂]
      have hsite : physicalDartSite (.inl a) ∈ V.sites :=
        hcore (jump_name_site_facts V ω core e.val a he₁).1
      have hret := namedReturn_boxCut_congr V ω η hωη (core : Set (Site d)) (.inl a) hsite
      have h₁ := namedReturn_finiteBoxCut V ω core e.val
      have h₂ := namedReturn_finiteBoxCut V η core f.val
      change finiteDartName V e.val.val.val = .inl a at he₁
      change finiteDartName V f.val.val.val = .inl a at he₂
      rw [he₁] at h₁
      rw [he₂] at h₂
      exact congrArg Prod.snd (Option.some.inj (h₁.symm.trans (hret.trans h₂)))
    · have h' : ¬ ∃ e, name₂ e = .inl a := fun hh => h ((he a).mpr hh)
      exact (finiteChartEnd_of_noArrow V ω core O₁ a h).trans
        (finiteChartEnd_of_noArrow V η core O₂ a h').symm

/-- The true endpoint observation depends on the matching field
inside the box once the starting terminal points into the box. -/
theorem terminalReadout_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (he : ∀ x ∈ V.sites, ω x = η x) (a : State d)
    (ha : (reverseState a).1 ∈ V.sites)
    (hcut : physicalBond a ∉ Retention.keptBonds V.sites V.cuts) :
    terminalReadout ω (Retention.keptBonds V.sites V.cuts) a =
      terminalReadout η (Retention.keptBonds V.sites V.cuts) a := by
  obtain ⟨n,hn⟩ := Retention.TerminalTraversal.exists_length
    (ω := ω) (Retention.keptBonds_finite V.sites V.cuts) hcut
  have hstate (k : ℕ) (hk : k ≤ n) : stateAt ω a k = stateAt η a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stateAt_succ,stateAt_succ,← ih (by omega)]
      have hsite : (reverseState (stateAt ω a k)).1 ∈ V.sites := by
        cases k with
        | zero => exact ha
        | succ m =>
          exact (Retention.physicalBond_mem_keptBonds.mp
            (hn.interior (m+1) (by omega) (by omega))).2.2
      exact congrArg (fun m : Matching d =>
        ((reverseState (stateAt ω a k)).1,m (stateAt ω a k).2.opposite)) (he _ hsite)
  have hn' : Retention.TerminalTraversal η (Retention.keptBonds V.sites V.cuts) a n := by
    refine ⟨hn.entry,hn.positive,?_,?_⟩
    · rw [← hstate n le_rfl]
      exact hn.exit
    · intro k hk hkn
      rw [← hstate k hkn.le]
      exact hn.interior k hk hkn
  have h₁ := terminalReadout_eq_some_iff.mpr ⟨hn,rfl⟩
  have h₂ := terminalReadout_eq_some_iff.mpr ⟨hn',rfl⟩
  exact h₁.trans (congrArg (fun q => some (n,q)) (hstate n le_rfl) |>.trans h₂.symm)

end LorentzMirror.Homogenization
