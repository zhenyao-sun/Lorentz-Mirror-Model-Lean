import LorentzMirror.Homogenization.ZeroCutCurrentStencil

open Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B]

private theorem namedJump_forward_iff {V : CutVolume d} {ω : Environment d}
    {K : Finset (Site d)} (s : V.PathSigns ω) (e : V.Jump ω K) (q : State d)
    (he : finiteDartName V e.val.val = .inl q) :
    (V.orientationFromSigns ω K s).forward e = true ↔
      (V.exposureBoxOrientation ω s).outward q := by
  cases h : e.val.val with
  | inr t => simp [finiteDartName,h] at he
  | inl p =>
    have hp : p.state = q := Sum.inl.inj (show (.inl p.state : PhysicalDart d) = .inl q by
      simpa [finiteDartName,h] using he)
    subst q
    let a : ActiveHalf ω V.sites V.cuts :=
      ⟨p.state,p.1.property,(V.active_iff_retention ω p).mp (h ▸ e.val.property)⟩
    have ha : V.activeHalfDart ω a = e.val := Subtype.ext h.symm
    change s.forward (V.pathEntry ω e.val) = true ↔
      ∃ h : p.state.1 ∈ V.sites ∧ Active ω (keptBonds V.sites V.cuts) p.state,
        s.forward (V.pathEntry ω (V.activeHalfDart ω ⟨p.state,h⟩)) = true
    rw [← ha]
    exact ⟨fun hf => ⟨a.property,hf⟩,fun ⟨_,hf⟩ => hf⟩

private theorem finite_sign_integral_eq {X A : Type*} [MeasurableSpace X]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) (f g : X → A) (h : ∀ a, μ (f ⁻¹' {a}) = μ (g ⁻¹' {a}))
    (hf : Measurable f) (hg : Measurable g) (φ : A → ℝ) :
    (∫ x, φ (f x) ∂μ) = ∫ x, φ (g x) ∂μ := by
  have he : μ.map f = μ.map g := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply hf (measurableSet_singleton _),
      Measure.map_apply hg (measurableSet_singleton _),h]
  rw [← integral_map hf.aemeasurable (measurable_of_countable φ).aestronglyMeasurable,he,
    integral_map hg.aemeasurable (measurable_of_countable φ).aestronglyMeasurable]

noncomputable def finiteNamedWindow (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (core : Finset (Site d)) (potential : Bool)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) : ℝ :=
  if potential then finiteNamedPolynomialPotential V ω s core i N coeff a.1
  else if a.2 ∈ finiteCurrentPorts V ω s core a.1 then
    (finiteNamedPolynomialCurrent V ω s core i N coeff (.inl a)).getD 0 else 0

noncomputable def zeroNamedWindow (ω : Environment d) (K : Set (Site d))
    (sign : State d → Bool) (potential : Bool) (a : State d)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) : ℝ :=
  if potential then zeroPolynomialPotential ω K sign i N coeff a.1
  else zeroPolynomialCurrent ω K sign a i N coeff

set_option maxHeartbeats 850000 in
/-- Conditional on the original matching and hierarchy fields, the
actual signed current windows and finitely many retained outgoing-port
indicators have their joint uncut law once their witnesses are present. -/
theorem zeroCut_signedNamedWindows_joint_integral_eventually
    {I P : Type*} [Fintype I] [Fintype P] (hb : 0 < b)
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hfirst : ∀ a, Nonreturning ω a → ∃ m,
      (stateAt ω a (m+1)).1 ∈ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits ∧
      ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (potential : I → Bool) (a : I → State d) (axis : I → Fin d) (order : I → ℕ) (coeff : I → ℕ → ℝ)
    (probe : P → State d) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        mark ω digits (cuts n) n
      let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      ∀ test : (I → ℝ) → (P → Bool) → ℝ,
        (∫ bits, test (fun j => finiteNamedWindow V ω
          (sharedPhysicalPathSigns V ω rank hr bits) core (potential j)
          (a j) (axis j) (order j) (coeff j)) (fun k =>
            let s := sharedPhysicalPathSigns V ω rank hr bits
            decide ((probe k).2 ∈ finiteCurrentPorts V ω s core (probe k).1 ∧
              (V.exposureBoxOrientation ω s).outward (probe k))) ∂commonSignLaw d) =
        ∫ bits, test (fun j => zeroNamedWindow ω K (zeroPathForward rank bits ω)
          (potential j) (a j) (axis j) (order j) (coeff j)) (fun k =>
            decide ((probe k).2 ∈ zeroCurrentPorts ω K (probe k).1) &&
              zeroPathForward rank bits ω (probe k)) ∂commonSignLaw d := by
  let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
  let X₀ := Finset.univ.biUnion fun j : I => zeroStencilSites ω K (order j+1) (a j).1
  let X := X₀ ∪ Finset.univ.image (fun k : P => (probe k).1)
  have hX (j : I) (x : Site d) (hx : x ∈ zeroStencilSites ω K (order j+1) (a j).1) :
      x ∈ X := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
  have hProbe (k : P) : (probe k).1 ∈ X :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have hProbeS (k : P) : (probe k).2 ∈ zeroCurrentPorts ω K (probe k).1 →
      probe k ∈ X.biUnion (fun x => (zeroCurrentPorts ω K x).image fun p => (x,p)) := by
    intro hk
    exact Finset.mem_biUnion.mpr ⟨(probe k).1,hProbe k,
      Finset.mem_image.mpr ⟨(probe k).2,hk,rfl⟩⟩
  let S := X.biUnion fun x => (zeroCurrentPorts ω K x).image fun p => (x,p)
  have hSX (q : S) : q.val.1 ∈ X ∧ q.val.2 ∈ zeroCurrentPorts ω K q.val.1 := by
    obtain ⟨x,hx,p,hp,h⟩ := by simpa only [S,Finset.mem_biUnion,Finset.mem_image] using q.property
    rw [← h]
    exact ⟨hx,hp⟩
  have hRestrict (j : I) : zeroStencilPorts ω K (order j+1) (a j).1 ⊆ S := by
    intro q hq
    obtain ⟨x,hx,p,hp,rfl⟩ := by simpa only [zeroStencilPorts,Finset.mem_biUnion,Finset.mem_image] using hq
    exact Finset.mem_biUnion.mpr ⟨x,
      hX j x hx,
      Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  have hjoint := eventually_zeroCutMarkedCore_allPatterns hb lineCap trailCap incompleteCap
    expansion mark ω digits cuts hex hcuts rank hr (fun q : S => q.val)
    (fun q => (Finset.mem_filter.mp (hSX q).2).2.2)
    (fun q => (Finset.mem_filter.mp (hSX q).2).2.1)
  have hg (x : X) := zeroCut_portGeometry_eventually hb lineCap trailCap incompleteCap
    expansion mark ω digits cuts hex hcuts hfirst x.val
  filter_upwards [hjoint,eventually_all.mpr hg] with n hsign hgeometry
  intro V core K' test
  obtain ⟨e,he,hlaw⟩ := hsign
  let eval (v : S → Bool) (q : State d) : Bool := if h : q ∈ S then v ⟨q,h⟩ else false
  let F (bits : State d → Bool) (q : S) :=
    (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)).forward (e q)
  let G (bits : State d → Bool) (q : S) := zeroPathForward rank bits ω q.val
  let T (v : S → Bool) := test (fun j => zeroNamedWindow ω K (eval v)
    (potential j) (a j) (axis j) (order j) (coeff j)) (fun k => eval v (probe k))
  have hFinite (bits : State d → Bool) (j : I) :
      finiteNamedWindow V ω (sharedPhysicalPathSigns V ω rank hr bits) core
        (potential j) (a j) (axis j) (order j) (coeff j) =
      zeroNamedWindow ω K (eval (F bits)) (potential j) (a j) (axis j) (order j) (coeff j) := by
    let s := sharedPhysicalPathSigns V ω rank hr bits
    have hp y (hy : y ∈ zeroStencilSites ω K (order j+1) (a j).1) :=
      (hgeometry ⟨y,hX j y hy⟩).1 s
    have hend q (hq : q ∈ zeroStencilPorts ω K (order j+1) (a j).1) :=
      (hgeometry ⟨q.1,(hSX ⟨q,hRestrict j hq⟩).1⟩).2 q.2 (hSX ⟨q,hRestrict j hq⟩).2
    have hs q (hq : q ∈ zeroStencilPorts ω K (order j+1) (a j).1) :
        (V.exposureBoxOrientation ω s).outward q ↔ eval (F bits) q = true := by
      let qs : S := ⟨q,hRestrict j hq⟩
      have hh := namedJump_forward_iff s (e qs) q (he qs)
      simpa only [eval,dite_eq_left (hRestrict j hq),F] using hh.symm
    cases h : potential j
    · simp only [finiteNamedWindow,zeroNamedWindow,h,Bool.false_eq_true,if_false]
      exact finiteZeroPolynomialCurrent_eq V ω s core K (eval (F bits)) (a j)
        (axis j) (order j) (coeff j) hp hend hs
    · simp only [finiteNamedWindow,zeroNamedWindow,h,if_true]
      have hsub := zeroStencilSites_le ω K (Nat.le_succ (order j)) (a j).1
      exact finiteZeroPolynomialPotential_eq V ω s core K (eval (F bits)) (a j).1
        (axis j) (order j) (coeff j) (fun y hy => hp y (hsub hy))
        (fun q hq => hend q (zeroStencilPorts_mono ω K hsub hq))
        (fun q hq => hs q (zeroStencilPorts_mono ω K hsub hq))
  have hInfinite (bits : State d → Bool) (j : I) :
      zeroNamedWindow ω K (eval (G bits)) (potential j) (a j) (axis j) (order j) (coeff j) =
      zeroNamedWindow ω K (zeroPathForward rank bits ω) (potential j)
        (a j) (axis j) (order j) (coeff j) := by
    have hs q (hq : q ∈ zeroStencilPorts ω K (order j+1) (a j).1) :
        eval (G bits) q = zeroPathForward rank bits ω q := by
      simp only [eval,dite_eq_left (hRestrict j hq),G]
    cases h : potential j
    · simp only [zeroNamedWindow,h,Bool.false_eq_true,if_false]
      exact zeroPolynomialCurrent_congr_sign ω K _ _ (a j) (axis j) (order j) (coeff j) hs
    · simp only [zeroNamedWindow,h,if_true]
      apply zeroPolynomialPotential_congr_sign
      exact fun q hq => hs q (zeroStencilPorts_mono ω K
        (zeroStencilSites_le ω K (Nat.le_succ (order j)) (a j).1) hq)
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro q
    let signs := sharedPhysicalPathSigns V ω rank hr
    have hm : Measurable signs := measurable_to_countable'
      (measurableSet_sharedPhysicalPathSigns V ω rank hr)
    exact (measurable_of_countable (fun s : V.PathSigns ω =>
      (V.orientationFromSigns ω core s).forward (e q))).comp hm
  have hG : Measurable G := measurable_pi_iff.mpr fun q =>
    (measurable_zeroPathForward rank hr q.val).comp (measurable_const.prodMk measurable_id)
  have hmap (v : S → Bool) : commonSignLaw d (F ⁻¹' {v}) = commonSignLaw d (G ⁻¹' {v}) := by
    have hpre (H : (State d → Bool) → S → Bool) :
        H ⁻¹' {v} = {bits | ∀ q, H bits q = v q} := by
      ext bits
      exact funext_iff
    rw [hpre F,hpre G]
    exact hlaw v
  have hProbeFinite (bits : State d → Bool) (k : P) :
      let s := sharedPhysicalPathSigns V ω rank hr bits
      decide ((probe k).2 ∈ finiteCurrentPorts V ω s core (probe k).1 ∧
        (V.exposureBoxOrientation ω s).outward (probe k)) = eval (F bits) (probe k) := by
    intro signs
    rw [(hgeometry ⟨(probe k).1,hProbe k⟩).1 signs]
    change decide ((probe k).2 ∈ zeroCurrentPorts ω K (probe k).1 ∧
      (V.exposureBoxOrientation ω signs).outward (probe k)) = eval (F bits) (probe k)
    by_cases hk : (probe k).2 ∈ zeroCurrentPorts ω K (probe k).1
    · have hq : probe k ∈ S := hProbeS k hk
      let q : S := ⟨probe k,hq⟩
      have hh := namedJump_forward_iff signs (e q) (probe k) (he q)
      simp only [eval,dite_eq_left hq,F]
      apply Bool.eq_iff_iff.mpr
      exact decide_eq_true_iff.trans ((and_iff_right hk).trans hh.symm)
    · have hn : probe k ∉ S := fun hs => hk (hSX ⟨probe k,hs⟩).2
      simp only [hk,false_and,decide_false,eval,dite_eq_right hn]
  have hProbeInfinite (bits : State d → Bool) (k : P) :
      eval (G bits) (probe k) = (decide ((probe k).2 ∈ zeroCurrentPorts ω K (probe k).1) &&
        zeroPathForward rank bits ω (probe k)) := by
    by_cases hk : (probe k).2 ∈ zeroCurrentPorts ω K (probe k).1
    · have hq : probe k ∈ S := hProbeS k hk
      simp only [eval,dite_eq_left hq,hk,decide_true,Bool.true_and,G]
    · have hn : probe k ∉ S := fun hs => hk (hSX ⟨probe k,hs⟩).2
      simp only [eval,dite_eq_right hn,hk,decide_false,Bool.false_and]
  have hi := finite_sign_integral_eq (commonSignLaw d) F G hmap hF hG T
  simpa only [T,Function.comp_apply,hInfinite,hProbeInfinite,← hFinite,← hProbeFinite] using hi

set_option maxHeartbeats 850000 in
/-- Conditional on the original matching and hierarchy fields, the
actual finite signed current polynomial windows have the joint law
of their uncut counterparts once their finite witnesses are present. -/
theorem zeroCut_namedWindows_joint_integral_eventually
    {I : Type*} [Fintype I] (hb : 0 < b)
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hfirst : ∀ a, Nonreturning ω a → ∃ m,
      (stateAt ω a (m+1)).1 ∈ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits ∧
      ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (potential : I → Bool) (a : I → State d) (axis : I → Fin d) (order : I → ℕ) (coeff : I → ℕ → ℝ) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        mark ω digits (cuts n) n
      let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      ∀ test : (I → ℝ) → ℝ,
        (∫ bits, test (fun j => finiteNamedWindow V ω
          (sharedPhysicalPathSigns V ω rank hr bits) core (potential j)
          (a j) (axis j) (order j) (coeff j)) ∂commonSignLaw d) =
        ∫ bits, test (fun j => zeroNamedWindow ω K (zeroPathForward rank bits ω)
          (potential j) (a j) (axis j) (order j) (coeff j)) ∂commonSignLaw d := by
  filter_upwards [zeroCut_signedNamedWindows_joint_integral_eventually hb lineCap trailCap
    incompleteCap expansion mark ω digits cuts hex hcuts hfirst rank hr potential a axis order coeff
    (P := Fin 0) (fun k => Fin.elim0 k)] with n hn
  intro V core K test
  exact hn (fun x _ => test x)

/-- Conditional on the original matching and hierarchy fields, the
actual finite signed current polynomial windows have the joint law
of their uncut counterparts once their finite witnesses are present. -/
theorem zeroCut_polynomialWindows_joint_integral_eventually
    {I : Type*} [Fintype I] (hb : 0 < b)
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hfirst : ∀ a, Nonreturning ω a → ∃ m,
      (stateAt ω a (m+1)).1 ∈ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits ∧
      ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : I → State d) (axis : I → Fin d) (order : I → ℕ) (coeff : I → ℕ → ℝ) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        mark ω digits (cuts n) n
      let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      ∀ test : (I → ℝ) → ℝ,
        (∫ bits, test (fun j =>
          let s := sharedPhysicalPathSigns V ω rank hr bits
          if (a j).2 ∈ finiteCurrentPorts V ω s core (a j).1 then
            (finiteNamedPolynomialCurrent V ω s core (axis j) (order j) (coeff j)
              (.inl (a j))).getD 0 else 0) ∂commonSignLaw d) =
        ∫ bits, test (fun j => zeroPolynomialCurrent ω K (zeroPathForward rank bits ω)
          (a j) (axis j) (order j) (coeff j)) ∂commonSignLaw d := by
  simpa only [finiteNamedWindow,zeroNamedWindow,Bool.false_eq_true,if_false] using
    zeroCut_namedWindows_joint_integral_eventually hb lineCap trailCap incompleteCap expansion
      mark ω digits cuts hex hcuts hfirst rank hr (fun _ : I => false) a axis order coeff

end LorentzMirror.Homogenization
