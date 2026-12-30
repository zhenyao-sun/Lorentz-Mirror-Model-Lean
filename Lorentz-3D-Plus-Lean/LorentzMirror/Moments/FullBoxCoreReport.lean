import LorentzMirror.Moments.FullBoxWitnessTransfer
import LorentzMirror.Moments.RetainedCoreReport
import LorentzMirror.Moments.ReportJumpTransfer

namespace LorentzMirror.Moments
open CutVolume CutVolume.RouteSection LorentzMirror.Retention LorentzMirror.Homogenization MeasureTheory
open scoped Classical ENNReal unitInterval

variable {d B b top : ℕ} [NeZero B]

/-- Complete lines rebuilt using only the finite observed activity bits. -/
noncomputable def completeLinesOfBits (V : CutVolume d) (corner : Site d)
    (inside : cellSites corner B ⊆ V.sites) (bits : BoxBits V) : Finset (CellLine d B) :=
  Finset.univ.filter fun L =>
    ∀ k side, bits ⟨L.site corner k, inside (L.site_mem_cell corner k)⟩ (L.axis,side) = true

theorem completeLinesOfBits_observed (V : CutVolume d) (corner : Site d)
    (inside : cellSites corner B ⊆ V.sites) (u : FairProfile V.sites V.cuts) :
    completeLinesOfBits V corner inside (observedActiveBits V u) =
      V.actualCompleteLines corner inside (profileEnvironment V.sites u.1) := by
  ext L
  simp only [completeLinesOfBits, actualCompleteLines, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hb k side
    have h := of_decide_eq_true (hb k side)
    exact (V.active_iff_retention (profileEnvironment V.sites u.1) (V.lineDart inside L k side)).2 h.2
  · intro ha k side
    exact decide_eq_true ⟨inside (L.site_mem_cell corner k),
      (V.active_iff_retention (profileEnvironment V.sites u.1) (V.lineDart inside L k side)).1 (ha k side)⟩

private noncomputable def extendFlags (V : CutVolume d) (flags : BoxFlags V) (x : Site d) : Bool :=
  if hx : x ∈ V.sites then flags ⟨x,hx⟩ else false

private noncomputable def boxCellBaseOfBits (V : CutVolume d) (anchor : Site d)
    (B : ℕ) [NeZero B] (L K M : ℕ) (h : ℝ) (flags : BoxFlags V) (bits : BoxBits V)
    (x : Site d) : Prop :=
  ∃ inside : cellSites (tileLower anchor B x) B ⊆ V.sites,
    MomentCellGoodOnLines V.sites (extendFlags V flags) (tileLower anchor B x)
      (completeLinesOfBits V (tileLower anchor B x) inside bits) L K M h

private theorem boxCellBaseOfBits_observed (V : CutVolume d) (anchor : Site d)
    (L K M : ℕ) (h : ℝ) (u : FairProfile V.sites V.cuts) :
    boxCellBaseOfBits V anchor B L K M h (fun i => (u.1 i).1) (observedActiveBits V u) =
      momentCellBase V (profileEnvironment V.sites u.1) (sampleMark u.1) anchor B L K M h := by
  funext x
  unfold boxCellBaseOfBits momentCellBase
  simp only [completeLinesOfBits_observed]
  rfl

/-- The same actual physical hierarchy can be selected on the recorded
mark and activity tables, before any trajectory orientation is exposed. -/
noncomputable def fullBoxMomentCoreRule (anchor : Site d) (hb : 0 < b)
    (L K M : ℕ) (h : ℝ) (cut : CutSample (cellSites anchor (B*b^top))) :
    BoxFlags (sampleVolume (cellSites anchor (B*b^top)) cut) →
      BoxBits (sampleVolume (cellSites anchor (B*b^top)) cut) → Finset (Site d) :=
  let V := sampleVolume (cellSites anchor (B*b^top)) cut
  let base := boxCellBaseOfBits V anchor B L K M h
  V.retainedCellRule (fun f a => frontierCorners anchor B b top (base f a))
    (fun f a => frontierCorners_inside anchor hb (base f a))

theorem fullBoxMomentCoreRule_observed (anchor : Site d) (hb : 0 < b)
    (L K M : ℕ) (h : ℝ) (cut : CutSample (cellSites anchor (B*b^top))) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cut
    ∀ u : FairProfile V.sites V.cuts,
      let base := sampledCellBase sites anchor B L K M h true (u.1,cut)
      let corners := frontierCorners anchor B b top base
      fullBoxMomentCoreRule anchor hb L K M h cut (fun i => (u.1 i).1) (observedActiveBits V u) =
        V.retainedCore (profileEnvironment sites u.1) (sampleMark u.1) corners
          (frontierCorners_inside anchor hb base) := by
  intro sites V u base corners
  unfold fullBoxMomentCoreRule retainedCellRule
  have he : boxCellBaseOfBits V anchor B L K M h (fun i => (u.1 i).1) (observedActiveBits V u) = base :=
    boxCellBaseOfBits_observed V anchor L K M h u
  change V.retainedCoreOfTables (fun i => (u.1 i).1) (observedActiveBits V u)
    (frontierCorners anchor B b top (boxCellBaseOfBits V anchor B L K M h
      (fun i => (u.1 i).1) (observedActiveBits V u))) _ = _
  simp only [he]
  exact V.retainedCoreOfTables_eq u corners _ (sampleMark u.1)
    (fun i => by simp [sampleMark, i.property])

/-- The report selects only actual marked sites, as required when
averaging the finite stopped terminal payoff. -/
theorem fullBoxMomentCoreRule_isMarked (anchor : Site d) (hb : 0 < b)
    (L K M : ℕ) (h : ℝ) (cut : CutSample (cellSites anchor (B*b^top))) :
    let V := sampleVolume (cellSites anchor (B*b^top)) cut
    ∀ (f : BoxFlags V) (a : BoxBits V) (x : V.sites),
      x.val ∈ fullBoxMomentCoreRule anchor hb L K M h cut f a → f x = true := by
  intro V f a x hx
  exact V.retainedCellRule_isMarked _ _ f a x hx

/-- The full physical chart with the centered corner is the same
finite site set used in the approved uniform-moment statement. -/
theorem cube_eq_cellSites_centered (d side : ℕ) :
    cube d side = cellSites (fun _ => -((side / 2 : ℕ) : ℤ)) side := by
  unfold cube cellSites
  rw [Finset.map_eq_image]
  congr 1
  funext x i
  change (x i : ℤ) - ((side / 2 : ℕ) : ℤ) = -((side / 2 : ℕ) : ℤ) + (x i : ℤ)
  ring

/-- Uniform normalized coordinate jump powers on the very report
graphs used by the stopped-walk estimate. -/
theorem normalizedFullBox_jumpPower_of_uncut_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (power : ℕ) :
    let hb₀ : 0 < b := by
      have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
      omega
    ∃ R : ℝ, ∀ (anchor : Site d) (top : ℕ) (rate : I) (j : Fin d),
      FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      let selectCore := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L K M h
      (∑ z : PositiveMomentReport sites p selectCore,
        z.normalizedMass rate * ∑ e, |z.displacement j e|^power) ≤ R := by
  intro hb₀
  obtain ⟨R,hR⟩ := markedFiniteLaw_fullBox_jumpMoment_of_uncut_witness p hp hB hb hd
    transverse offAxis L K M N hbudget h c κ hc hκ hsmall hcost power
  refine ⟨(2 : ℝ)^power * R, ?_⟩
  intro anchor top rate j w sites selectCore
  apply (PositiveMomentReport.normalized_displacement_natPower_le sites p rate selectCore j power).trans
  let vol (z : MarkedSample sites × CutSample sites) := sampleVolume sites z.2
  let env (z : MarkedSample sites × CutSample sites) := profileEnvironment sites z.1
  let signs (z : MarkedSample sites × CutSample sites) := (vol z).markedProfileReferenceSigns z.1
  let polynomial (z : MarkedSample sites × CutSample sites) (core : Finset (Site d)) : ℝ :=
    let O := (vol z).orientationFromSigns (env z) core ((vol z).pathSignsOfHalfSigns (env z) (signs z))
    ∑ e : (vol z).Arrow (env z) core O, (((vol z).jumpSiteDiameter (env z) core e.val + 1 : ℕ) : ℝ)^power
  let actual (z : MarkedSample sites × CutSample sites) :=
    let base := sampledCellBase sites anchor B L K M h true z
    let corners := frontierCorners anchor B b top base
    (vol z).retainedCore (env z) (sampleMark z.1) corners (frontierCorners_inside anchor hb₀ base)
  have he (z : MarkedSample sites × CutSample sites) :
      selectCore z.2 (fun i => (z.1 i).1) (observedActiveBits (vol z) ⟨z.1,signs z⟩) = actual z :=
    fullBoxMomentCoreRule_observed anchor hb₀ L K M h z.2 ⟨z.1,signs z⟩
  have hjump : (∫ z, polynomial z (actual z) ∂markedFiniteLaw sites p rate) ≤ R * sites.card :=
    hR anchor top rate w (fun z =>
      (vol z).orientationFromSigns (env z) (actual z) ((vol z).pathSignsOfHalfSigns (env z) (signs z)))
  have hv : 0 < (sites.card : ℝ) := by
    have hlen : 0 < B * b^top := Nat.mul_pos (by omega) (pow_pos hb₀ _)
    have hx : anchor ∈ sites := Finset.mem_image.mpr ⟨fun _ => ⟨0,hlen⟩,Finset.mem_univ _,by simp⟩
    exact_mod_cast Finset.card_pos.mpr ⟨anchor,hx⟩
  change (∫ z, (2 : ℝ)^power * polynomial z
    (selectCore z.2 (fun i => (z.1 i).1) (observedActiveBits (vol z) ⟨z.1,signs z⟩))
      ∂markedFiniteLaw sites p rate) / sites.card ≤ _
  simp_rw [he]
  rw [integral_const_mul]
  exact (div_le_iff₀ hv).mpr (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hjump (by positivity))

end LorentzMirror.Moments
