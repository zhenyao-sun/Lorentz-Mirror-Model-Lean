import LorentzMirror.Homogenization.PositiveAnchorRouteReplay

open Filter MeasureTheory Set
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {b B d : ℕ} [NeZero B]

private theorem finiteReciprocalPorts_chart_orientation_exclusive
    (V : CutVolume d) (ω : Environment d) (C : Finset (Site d)) (O : V.Orientation ω C)
    (e e' : V.Jump ω C) (a t : State d)
    (ha : finiteDartName V e.val.val = .inl a) (ht : finiteDartName V e'.val.val = .inl t)
    (he : V.reverseJump ω C e = e') :
    let A := physicalPortWalkChart V ω C O
    (a.2 ∈ A.outgoing a.1 ∧ A.jumpEnd a = .inl t ∧ t.2 ∉ A.outgoing t.1) ∨
      (t.2 ∈ A.outgoing t.1 ∧ A.jumpEnd t = .inl a ∧ a.2 ∉ A.outgoing a.1) := by
  intro A
  have hforward (e₀ : V.Jump ω C) (u : State d)
      (hn : finiteDartName V e₀.val.val = .inl u) (hout : u.2 ∈ A.outgoing u.1) :
      O.forward e₀ = true := by
    obtain ⟨arrow,harrow⟩ := (mem_physicalOutgoingPorts_iff V ω C O u.1 u.2).mp hout
    have hval : arrow.val = e₀ := Subtype.ext (Subtype.ext
      (finiteDartName_injective V (harrow.trans hn.symm)))
    exact hval ▸ arrow.property
  have hnot : a.2 ∉ A.outgoing a.1 ∨ t.2 ∉ A.outgoing t.1 := by
    by_cases ha' : a.2 ∈ A.outgoing a.1
    · right
      intro ht'
      have hf := hforward e a ha ha'
      have hf' := hforward e' t ht ht'
      rw [← he,O.reverse_forward,hf] at hf'
      contradiction
    · exact Or.inl ha'
  rcases finiteReciprocalPorts_chart_orientation V ω C O e e' a t ha ht he with hh | hh
  · exact Or.inl ⟨hh.1,hh.2,hnot.resolve_left (not_not_intro hh.1)⟩
  · exact Or.inr ⟨hh.1,hh.2,hnot.resolve_right (not_not_intro hh.1)⟩

/-- An unbroken axial comparison interval has exactly one outgoing
physical end, and its reciprocal named head is the other end. -/
theorem ae_originalRouteLetter_infinite_exclusive [NeZero b]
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
        (x.2 ∈ A.outgoing x.1 ∧ A.jumpEnd x = .inl y ∧ y.2 ∉ A.outgoing y.1) ∨
          (y.2 ∈ A.outgoing y.1 ∧ A.jumpEnd y = .inl x ∧ x.2 ∉ A.outgoing x.1) := by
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
      (x.2 ∈ (Aₙ n).outgoing x.1 ∧ (Aₙ n).jumpEnd x = .inl y ∧ y.2 ∉ (Aₙ n).outgoing y.1) ∨
        (y.2 ∈ (Aₙ n).outgoing y.1 ∧ (Aₙ n).jumpEnd y = .inl x ∧ x.2 ∉ (Aₙ n).outgoing x.1) := by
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
    exact finiteReciprocalPorts_chart_orientation_exclusive V ω C O cert.left cert.right x y hl hy hrev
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
  obtain ⟨n,hf,hx,hy,houtX,houtY⟩ := (hfinite.and (hx.and (hy.and
    ((hstable.1 x.1).and (hstable.1 y.1))))).exists
  rcases hf with ⟨ha,hh,hn⟩ | ⟨ha,hh,hn⟩
  · exact Or.inl ⟨(hx ha).1,(hx ha).2.symm.trans hh,fun hm => hn (houtY.symm ▸ hm)⟩
  · exact Or.inr ⟨(hy ha).1,(hy ha).2.symm.trans hh,fun hm => hn (houtX.symm ▸ hm)⟩

end LorentzMirror.Homogenization
