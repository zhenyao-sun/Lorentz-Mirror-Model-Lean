import LorentzMirror.Homogenization.RareRoot.SelectedRouteRetainedReplay
import LorentzMirror.Homogenization.RareRoot.RootedNamedReturnConvergence
import LorentzMirror.Homogenization.SpatialHarmonicSlots
import LorentzMirror.Homogenization.RareRoot.RootedPathReachability
import LorentzMirror.Homogenization.RareRoot.SelectedRouteGroundedComparison

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B]

/-- The actual positive representative of a bond on an original letter. -/
def OriginalRouteLetter.bondAt (a : OriginalRouteLetter d) (home : Site d) (j : ℕ) :
    PhysicalBond d := physicalBond (a.site home j,a.2.1,true)

private theorem OriginalRouteLetter.site_succ (a : OriginalRouteLetter d) (home : Site d) (j : ℕ) :
    a.site home (j+1) = a.site home j + Port.displacement (a.2.1,true) := by
  simp only [OriginalRouteLetter.site,Nat.cast_succ,add_zsmul,one_zsmul,add_assoc]

/-- A genuine interval certificate with no intervening cut reads the
other named port in the finite physical jump involution. -/
theorem originalRouteLetter_certificate_reverse (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {q : Site d} {R : ℕ} {a : OriginalRouteLetter d}
    (ha : originalRouteLetterValid (B := B) L M K h z q R a)
    (V : CutVolume d) (C : Finset (Site d))
    (cert : AxialIntervalInVolume V (fun x => (z.2 x).2) C (originalRouteLetterInterval L M K h ha))
    (hmark : ∀ x ∈ C, (z.2 x).1 = true)
    (hstraight : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d)
    (hcuts : ∀ j < a.2.2.1, V.cut (a.bondAt (gridCellCorner B q) j) = false) :
    V.reverseJump (fun x => (z.2 x).2) C cert.left = cert.right := by
  let home := gridCellCorner B q
  let ω (x : Site d) := (z.2 x).2
  let m := a.2.2.1 - 1
  have hm : m+1 = a.2.2.1 := Nat.sub_add_cancel ha.1
  have hfit (n : ℕ) (hn : n ≤ a.2.2.1) : a.site home n ∈ V.sites := by
    rw [← originalRouteLetterInterval_site L M K h ha n]
    exact cert.contained n hn
  let x (n : ℕ) : {u : Site d // u ∈ V.sites} := ⟨a.site home (min n a.2.2.1),hfit _ (min_le_right _ _)⟩
  have hx (n : ℕ) (hn : n ≤ a.2.2.1) : (x n).val = a.site home n := by
    simp [x,min_eq_left hn]
  have hl : finiteDartName V cert.left.val.val = .inl (a.firstPort home) :=
    cert.left_name.trans (congrArg Sum.inl (originalRouteLetterInterval_left L M K h ha))
  have hr : finiteDartName V cert.right.val.val = .inl (a.lastPort home) :=
    cert.right_name.trans (congrArg Sum.inl
      (Prod.ext (originalRouteLetterInterval_site L M K h ha _) rfl))
  apply V.axial_interval_uncut ω C cert.left cert.right x (a.2.1,true) m
  · apply finiteDartName_injective V
    rw [hl]
    change Sum.inl (a.firstPort home) = Sum.inl ((x 0).val,a.2.1,true)
    rw [hx 0 (Nat.zero_le _)]
    rfl
  · apply finiteDartName_injective V
    rw [hr]
    change Sum.inl (a.lastPort home) = Sum.inl ((x (m+1)).val,a.2.1,false)
    rw [hm,hx _ le_rfl]
    rfl
  · intro j hj
    rw [hx (j+1) (by omega),hx j (by omega),a.site_succ]
  · intro j hj ht
    have hsite := hfit (j+1) (by omega)
    have hc := hcuts j (by omega)
    change ((x j).val + Port.displacement (a.2.1,true) ∉ V.sites ∨
      V.cut (physicalBond ((x j).val,a.2.1,true)) = true) at ht
    rw [hx _ (by omega),← a.site_succ] at ht
    exact ht.elim (fun h => h hsite) (fun h => Bool.false_ne_true (hc.symm.trans h))
  · intro j hj
    rw [hx (j+1) (by omega)]
    have hblank := ha.2.2.2.2.1 (j+1) (by omega) (by omega)
    exact ⟨fun h => Bool.false_ne_true (hblank.symm.trans (hmark _ h)),hstraight _ hblank⟩

/-- Exactly one of the two reciprocal finite ports supplies the
oriented chart arrow. The other port remains its genuine head name. -/
theorem finiteReciprocalPorts_chart_orientation (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (O : V.Orientation ω C)
    (e e' : V.Jump ω C) (a t : State d)
    (ha : finiteDartName V e.val.val = .inl a) (ht : finiteDartName V e'.val.val = .inl t)
    (he : V.reverseJump ω C e = e') :
    let A := physicalPortWalkChart V ω C O
    (a.2 ∈ A.outgoing a.1 ∧ A.jumpEnd a = .inl t) ∨
      (t.2 ∈ A.outgoing t.1 ∧ A.jumpEnd t = .inl a) := by
  intro A
  have h (e₁ e₂ : V.Jump ω C) (x y : State d)
      (hx : finiteDartName V e₁.val.val = .inl x) (hy : finiteDartName V e₂.val.val = .inl y)
      (hr : V.reverseJump ω C e₁ = e₂) (hf : O.forward e₁ = true) :
      x.2 ∈ A.outgoing x.1 ∧ A.jumpEnd x = .inl y := by
    let arrow : V.Arrow ω C O := ⟨e₁,hf⟩
    refine ⟨(mem_physicalOutgoingPorts_iff V ω C O x.1 x.2).mpr ⟨arrow,hx⟩,?_⟩
    rw [physicalPortWalkChart_jumpEnd V ω C O arrow x hx]
    change finiteDartName V (V.reverseJump ω C e₁).val.val = _
    rw [hr,hy]
  cases hf : O.forward e with
  | true => exact Or.inl (h e e' a t ha ht he hf)
  | false =>
    have hr : V.reverseJump ω C e' = e := by rw [← he,reverseJump_reverseJump]
    have hf' : O.forward e' = true := by rw [← he,O.reverse_forward,hf]; rfl
    exact Or.inr (h e' e t a ht ha hr hf')

/-- Reuse the original, uncut route labels on the same signed
positive-cut graph. On the event that this particular letter is
unbroken, one of its two actual core ports reads the reciprocal head. -/
theorem ae_originalRouteLetter_infinite_orientation [NeZero b]
    (L M K h : ℝ) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (hb : 1 < b)
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let z₀ : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
      let A := rootedInfiniteChart (B := B) L M K h rank z
      ∀ (q : Site d) (R : ℕ) (a : OriginalRouteLetter d),
        originalRouteLetterValid (B := B) L M K h z₀ q R a →
        (∀ j < a.2.2.1, sampleCut z.1 (a.bondAt (gridCellCorner B q) j) = false) →
        let x := a.firstPort (gridCellCorner B q)
        let y := a.lastPort (gridCellCorner B q)
        (x.2 ∈ A.outgoing x.1 ∧ A.jumpEnd x = .inl y) ∨
          (y.2 ∈ A.outgoing y.1 ∧ A.jumpEnd y = .inl x) := by
  let γ := gridDigitLaw b d
  let ξ := markedCutSampleLaw d p rate
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hg : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod ξ) := measurePreserving_fst
  have hd : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1)
      (rootedSignedLaw b d p rate) γ := measurePreserving_fst.comp hg
  have hm : MeasurePreserving (fun z : RootedSignedSample b d => z.1.2.1)
      (rootedSignedLaw b d p rate) (markedEnvironmentLaw d p) :=
    (measurePreserving_fst (μ := markedEnvironmentLaw d p) (ν := latticeCutLaw d rate)).comp
      (measurePreserving_snd.comp hg)
  filter_upwards [hd.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    hm.quasiMeasurePreserving.ae (markedEnvironment_blank_ae d p),
    ae_rootedGroundedFiniteChart_stabilizes (B := B) L M K h rank hr hb p rate hpos]
    with z hex hs hstable
  intro z₀ A q R a ha hcut x y
  let Aₙ n := rootedGroundedFiniteChart (B := B) L M K h rank hr n z
  have hfit : ∀ᶠ n in atTop, ∀ j ≤ a.2.2.1,
      a.site (gridCellCorner B q) j ∈ digitRootBox B (anchorGeometryDigits z₀) n := by
    have hf := (eventually_all_finite (Finset.range (a.2.2.1+1)).finite_toSet).mpr
      (fun j _ => hex (a.site (gridCellCorner B q) j))
    exact hf.mono fun n hn j hj => hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hfinite : ∀ᶠ n in atTop,
      (x.2 ∈ (Aₙ n).outgoing x.1 ∧ (Aₙ n).jumpEnd x = .inl y) ∨
        (y.2 ∈ (Aₙ n).outgoing y.1 ∧ (Aₙ n).jumpEnd y = .inl x) := by
    filter_upwards [hfit] with n hn
    obtain ⟨cert⟩ := originalRouteLetter_cutCertificate_retained (Nat.zero_lt_of_lt hb)
      L M K h ha (sampleCut z.1) n hn
    let V := rootedCurrentVolume (B := B) n z
    let C := rootedCurrentCore (B := B) L M K h n z
    let ω := sampleMatching z.1
    let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
    have hmark (u : Site d) (hu : u ∈ C) : (z₀.2 u).1 = true := by
      unfold C rootedCurrentCore finiteMarkedGridCore CutVolume.retainedCore at hu
      simp only [Finset.mem_filter] at hu
      exact hu.2.1
    have hrev := originalRouteLetter_certificate_reverse L M K h ha V C cert hmark hs hcut
    have hl : finiteDartName V cert.left.val.val = .inl x :=
      cert.left_name.trans (congrArg Sum.inl (originalRouteLetterInterval_left L M K h ha))
    have hy : finiteDartName V cert.right.val.val = .inl y :=
      cert.right_name.trans (congrArg Sum.inl
        (Prod.ext (originalRouteLetterInterval_site L M K h ha _) rfl))
    exact finiteReciprocalPorts_chart_orientation V ω C O cert.left cert.right x y hl hy hrev
  have hx : ∀ᶠ n in atTop, x.2 ∈ (Aₙ n).outgoing x.1 →
      x.2 ∈ A.outgoing x.1 ∧ (Aₙ n).jumpEnd x = A.jumpEnd x := by
    by_cases he : x.2 ∈ A.outgoing x.1
    · exact (hstable.2 x.1 x.2 he).mono (fun _ hn _ => ⟨he,hn⟩)
    · exact (hstable.1 x.1).mono (fun _ hn hx => (he (hn ▸ hx)).elim)
  have hy : ∀ᶠ n in atTop, y.2 ∈ (Aₙ n).outgoing y.1 →
      y.2 ∈ A.outgoing y.1 ∧ (Aₙ n).jumpEnd y = A.jumpEnd y := by
    by_cases he : y.2 ∈ A.outgoing y.1
    · exact (hstable.2 y.1 y.2 he).mono (fun _ hn _ => ⟨he,hn⟩)
    · exact (hstable.1 y.1).mono (fun _ hn hy => (he (hn ▸ hy)).elim)
  obtain ⟨n,hf,hx,hy⟩ := (hfinite.and (hx.and hy)).exists
  rcases hf with ⟨ha,hh⟩ | ⟨ha,hh⟩
  · exact Or.inl ⟨(hx ha).1,(hx ha).2.symm.trans hh⟩
  · exact Or.inr ⟨(hy ha).1,(hy ha).2.symm.trans hh⟩

private theorem chartAbsorbs_outgoing_nonempty (A : PortWalkChart d) (x : Site d) (r : Port d)
    (ha : chartAbsorbs A (.inl (x,r))) : (A.outgoing x).Nonempty := by
  by_contra hn
  have he : A.outgoing x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨coins,m,t,ht⟩ := ha.exists
  have hfixed (n : ℕ) : A.headAt (.inl (x,r)) coins n = .inl (x,r) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [PortWalkChart.headAt,ih]
      simp [PortWalkChart.nextHead,he,selectPhysicalPort]
  rw [hfixed] at ht
  cases ht

/-- Original uncut core sites have nonempty stars in the actual
positive-cut infinite chart. The cut can add active ports and the
positive-rate walk absorbs from every retained core site. -/
theorem ae_zeroCutCore_infinite_live [NeZero b] (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (ref : Port d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ x ∈
      zeroCutMarkedGridCore (B := B) L M K h (sampleMark z.1)
        (sampleMatching z.1) (sampleDigits z.1),
      ((rootedInfiniteChart (B := B) L M K h rank z).outgoing x).Nonempty := by
  let γ := gridDigitLaw b d
  let ξ := markedCutSampleLaw d p rate
  let : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hg : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (rootedSignedLaw b d p rate) (γ.prod ξ) := measurePreserving_fst
  have hd : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1)
      (rootedSignedLaw b d p rate) γ := measurePreserving_fst.comp hg
  filter_upwards [hd.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)),
    hg.quasiMeasurePreserving.ae (markedGridCore_eventually_joint_ae (B := B) L M K h hb p rate hpos),
    ae_rootedWalk_absorbs_all_core_sites (B := B) L M K h rank hr hb p rate hpos]
    with z hex hc hs
  intro x hx
  have hm : x ∈ rootedInfiniteCore (B := B) L M K h z := by
    obtain ⟨n,hn,hstab⟩ := ((hex x).and (hc x)).exists
    exact hstab.mp (zeroCutMarkedGridCore_mem_finite_of_mem_box (Nat.zero_lt_of_lt hb)
      L M K h _ _ _ _ n x hx hn)
  exact chartAbsorbs_outgoing_nonempty _ x ref (hs x hm ref)

/-- Actual unbroken physical comparison words control the difference
of original grounded walk values by a finite sum of named gradients.
Both endpoints use the same reference port; the star is live there. -/
theorem ae_originalRoute_grounded_namedGradient_le [NeZero b] (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (ref : Port d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let z₀ : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
      let A := rootedInfiniteChart (B := B) L M K h rank z
      let u (x : Site d) := chartGroundedWalkMean A f (.inl (x,ref))
      let G (a : State d) := ‖rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z‖
      ∀ (q x y : Site d) (R : ℕ) (w : OriginalRouteWord d),
        originalRouteEligible (B := B) L M K h z₀ q R x y w →
        (∀ a ∈ w, ∀ j < a.2.2.1,
          sampleCut z.1 (a.bondAt (gridCellCorner B q) j) = false) →
        ‖u x - u y‖ ≤ (w.map fun a =>
          G (a.firstPort (gridCellCorner B q)) + G (a.lastPort (gridCellCorner B q))).sum := by
  filter_upwards [ae_originalRouteLetter_infinite_orientation (B := B) L M K h p rate hpos hb rank hr,
    ae_zeroCutCore_infinite_live (B := B) L M K h rank hr hb p rate hpos ref] with z ho hLive
  intro z₀ A u G q x y R w hw hcut
  let home := gridCellCorner B q
  change ∀ x ∈ zeroCutMarkedGridCore (B := B) L M K h
    (fun y => (z₀.2 y).1) (fun y => (z₀.2 y).2) (anchorGeometryDigits z₀),
    (A.outgoing x).Nonempty at hLive
  have hread : reportedWalkChart (rootedGraphReport (B := B) L M K h rank z) = A :=
    reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref
  have hstep (s t : State d) (hs : (A.outgoing s.1).Nonempty)
      (ht : (A.outgoing t.1).Nonempty) (he : s.2 ∈ A.outgoing s.1)
      (hj : A.jumpEnd s = .inl t) : G s = ‖u t.1 - u s.1‖ := by
    dsimp only [G,rootedGroundedWalkGradient]
    rw [hread,ite_eq_left he,hj]
    change ‖chartWalkMean A (.inl t) f - chartWalkMean A (.inl s) f‖ =
      ‖chartWalkMean A (.inl (t.1,ref)) f - chartWalkMean A (.inl (s.1,ref)) f‖
    rw [chartWalkMean_congr_incoming A t.1 t.2 ref f zero_le_one hf ht,
      chartWalkMean_congr_incoming A s.1 s.2 ref f zero_le_one hf hs]
  have hletter (a : OriginalRouteLetter d) (ha : a ∈ w) :
      ‖u (a.entry home) - u (a.exit home)‖ ≤ G (a.firstPort home) + G (a.lastPort home) := by
    let s := a.firstPort home
    let t := a.lastPort home
    have hv := hw.2.2 a ha
    have hfirst : (A.outgoing s.1).Nonempty := by
      cases hh : a.2.2.2
      · exact hLive _ (by simpa [s,home,OriginalRouteLetter.entry,OriginalRouteLetter.exit,hh,
          OriginalRouteLetter.firstPort] using hv.2.2.1)
      · exact hLive _ (by simpa [s,home,OriginalRouteLetter.entry,OriginalRouteLetter.firstPort,hh]
          using hv.2.1)
    have hlast : (A.outgoing t.1).Nonempty := by
      cases hh : a.2.2.2
      · exact hLive _ (by simpa [t,home,OriginalRouteLetter.entry,OriginalRouteLetter.lastPort,hh]
          using hv.2.1)
      · exact hLive _ (by simpa [t,home,OriginalRouteLetter.exit,OriginalRouteLetter.lastPort,hh]
          using hv.2.2.1)
    have hc : ‖u s.1 - u t.1‖ ≤ G s + G t := by
      rcases ho q R a hv (hcut a ha) with ⟨hs,he⟩ | ⟨ht,he⟩
      · rw [hstep s t hfirst hlast hs he,norm_sub_rev (u t.1) (u s.1)]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · rw [hstep t s hlast hfirst ht he]
        exact le_add_of_nonneg_left (norm_nonneg _)
    cases hh : a.2.2.2
    · simpa [s,t,OriginalRouteLetter.firstPort,OriginalRouteLetter.lastPort,
        OriginalRouteLetter.entry,OriginalRouteLetter.exit,hh,norm_sub_rev] using hc
    · simpa [s,t,OriginalRouteLetter.firstPort,OriginalRouteLetter.lastPort,
        OriginalRouteLetter.entry,OriginalRouteLetter.exit,hh] using hc
  exact (originalRouteJoins_norm_le home x y w hw.1 u).trans
    (List.sum_le_sum (fun a ha => hletter a ha))

end LorentzMirror.Homogenization
