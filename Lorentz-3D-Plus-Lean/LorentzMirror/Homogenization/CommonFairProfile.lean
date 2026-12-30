import LorentzMirror.Homogenization.CommonSignLaw
import LorentzMirror.Affine.FairPhysicalRealization

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

private theorem physicalHalfSigns_injective (V : CutVolume d) (ω : Environment d) :
    Function.Injective (V.physicalHalfSigns ω) := by
  intro s u h
  have hforward : s.forward = u.forward := by
    funext e
    obtain ⟨t,rfl⟩ := V.emptyCore_jump_is_terminal ω e
    let A := V.alternating ω (∅ : Finset (Site d))
    let e := V.terminalJump ω ∅ t
    let a := A.cross e.val
    have ha : a.val = .inl t.val := by rfl
    let z : ActiveHalf ω V.sites V.cuts :=
      ⟨t.val.state,t.val.1.property,(V.active_iff_retention ω t.val).mp (ha ▸ a.property)⟩
    have hz : V.activeHalfDart ω z = a := Subtype.ext ha.symm
    have he : V.pathEntry ω e.val = e :=
      V.pathEntry_eq_of_route ω _ _ (A.length_pos _) rfl
    have hs := congrArg (fun S : HalfSigns ω V.sites V.cuts => S.sign z) h
    change s.forward (V.pathEntry ω (V.activeHalfDart ω z)) =
      u.forward (V.pathEntry ω (V.activeHalfDart ω z)) at hs
    rw [hz,show a = A.cross e.val from rfl,V.pathEntry_cross,he,
      s.opposite_forward,u.opposite_forward] at hs
    simpa using congrArg Bool.not hs
  cases s
  cases u
  cases hforward
  rfl

private noncomputable def commonHalfSigns (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    HalfSigns ω V.sites V.cuts :=
  V.physicalHalfSigns ω (sharedPhysicalPathSigns V ω rank hr bits)

private theorem commonHalfSigns_preimage (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : HalfSigns ω V.sites V.cuts) :
    commonHalfSigns V ω rank hr ⁻¹' {s} =
      {bits | sharedPhysicalPathSigns V ω rank hr bits = V.pathSignsOfHalfSigns ω s} := by
  ext bits
  change V.physicalHalfSigns ω (sharedPhysicalPathSigns V ω rank hr bits) = s ↔ _
  change _ ↔ sharedPhysicalPathSigns V ω rank hr bits = V.pathSignsOfHalfSigns ω s
  constructor
  · intro he
    exact physicalHalfSigns_injective V ω (he.trans (V.physicalHalfSigns_pathSignsOfHalfSigns ω s).symm)
  · intro he
    rw [he,V.physicalHalfSigns_pathSignsOfHalfSigns]

private theorem measurableSet_commonHalfSigns (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : HalfSigns ω V.sites V.cuts) :
    MeasurableSet (commonHalfSigns V ω rank hr ⁻¹' {s}) := by
  rw [commonHalfSigns_preimage]
  exact measurableSet_sharedPhysicalPathSigns V ω rank hr _

/-- The finite half-incidence sign atom from the common bits has
precisely the reciprocal-cardinality mass of the fair physical law. -/
theorem commonHalfSigns_atom (V : CutVolume d) (ω : Environment d)
    (rank : State d → ℕ) (hr : Function.Injective rank) (s : HalfSigns ω V.sites V.cuts) :
    commonSignLaw d (commonHalfSigns V ω rank hr ⁻¹' {s}) =
      (Fintype.card (HalfSigns ω V.sites V.cuts) : ℝ≥0∞)⁻¹ := by
  let N := (Fintype.card (HalfSigns ω V.sites V.cuts) : ℝ≥0∞)
  let c := ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card (commonPathRep V ω rank)
  have hAtom (s : HalfSigns ω V.sites V.cuts) :
      commonSignLaw d (commonHalfSigns V ω rank hr ⁻¹' {s}) = c := by
    rw [commonHalfSigns_preimage,sharedPhysicalPathSigns_atom]
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have htotal := sum_measure_preimage_singleton (μ := commonSignLaw d)
    (Finset.univ : Finset (HalfSigns ω V.sites V.cuts))
    (f := commonHalfSigns V ω rank hr) (fun s _ => measurableSet_commonHalfSigns V ω rank hr s)
  simp only [hAtom, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.coe_univ, Set.preimage_univ, measure_univ] at htotal
  have hn : N ≠ 0 := by
    have hn : 0 < Fintype.card (HalfSigns ω V.sites V.cuts) := by
      rw [HalfSigns.card_eq_pow]; positivity
    dsimp [N]
    exact_mod_cast hn.ne'
  change N * c = 1 at htotal
  rw [hAtom]
  change c = N⁻¹
  calc
    c = N⁻¹ * (N * c) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
    _ = N⁻¹ := by rw [htotal,mul_one]

/-- The common lattice field and sign bits give the same finite
decorated sample as the fair marked box experiment. -/
noncomputable def sharedFairProfile (V : CutVolume d) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (z : (Site d → Bool × Matching d) × (State d → Bool)) : FairProfile V.sites V.cuts :=
  let w := V.sites.restrict z.1
  ⟨w,commonHalfSigns V (profileEnvironment V.sites w) rank hr z.2⟩

/-- The decorated finite profile recovers exactly the shared path
signs under its own finite matching reconstruction. -/
theorem sharedFairProfile_pathSigns (V : CutVolume d) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (z : (Site d → Bool × Matching d) × (State d → Bool)) :
    let w := sharedFairProfile V rank hr z
    let ω := profileEnvironment V.sites w.1
    V.pathSignsOfHalfSigns ω w.2 = sharedPhysicalPathSigns V ω rank hr z.2 := by
  intro w ω
  apply physicalHalfSigns_injective V ω
  rw [V.physicalHalfSigns_pathSignsOfHalfSigns]
  rfl

theorem sharedFairProfile_matching (V : CutVolume d) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (z : (Site d → Bool × Matching d) × (State d → Bool))
    (x : Site d) (hx : x ∈ V.sites) :
    profileEnvironment V.sites (sharedFairProfile V rank hr z).1 x = (z.1 x).2 := by
  simp only [sharedFairProfile,profileEnvironment,dite_eq_left hx]
  rfl

private theorem sharedFairProfile_preimage (V : CutVolume d) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : FairProfile V.sites V.cuts) :
    sharedFairProfile V rank hr ⁻¹' {a} =
      ((fun field : Site d → Bool × Matching d => V.sites.restrict field) ⁻¹'
        ({a.1} : Set (MarkedProfile V.sites d))) ×ˢ
        (commonHalfSigns V (profileEnvironment V.sites a.1) rank hr ⁻¹' {a.2}) := by
  rcases a with ⟨w,s⟩
  ext z
  change _ = (⟨w,s⟩ : FairProfile V.sites V.cuts) ↔ V.sites.restrict z.1 = w ∧ _
  by_cases h : V.sites.restrict z.1 = w
  · subst w
    simp [sharedFairProfile]
  · exact ⟨fun he => (h (congrArg Sigma.fst he)).elim,fun he => (h he.1).elim⟩

theorem measurable_sharedFairProfile (V : CutVolume d) (rank : State d → ℕ)
    (hr : Function.Injective rank) : Measurable (sharedFairProfile V rank hr) := by
  apply measurable_to_countable'
  intro a
  rw [sharedFairProfile_preimage]
  exact (V.sites.measurable_restrict (measurableSet_singleton _)).prod
    (measurableSet_commonHalfSigns V _ rank hr a.2)

theorem sharedFairProfile_map (V : CutVolume d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (p : ℝ) :
    ((markedEnvironmentLaw d p).prod (commonSignLaw d)).map (sharedFairProfile V rank hr) =
      fairProfileLaw V.sites V.cuts p := by
  haveI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_sharedFairProfile V rank hr) (measurableSet_singleton _),
    sharedFairProfile_preimage, Measure.prod_prod, commonHalfSigns_atom,
    ← Measure.map_apply V.sites.measurable_restrict (measurableSet_singleton _)]
  have hmarked : (markedEnvironmentLaw d p).map V.sites.restrict = markedProfileLaw V.sites d p :=
    Measure.infinitePi_map_restrict (fun _ : Site d => markedSiteLaw d p)
  rw [hmarked]
  change fairProfileAtom V.sites V.cuts p a = _
  rw [fairProfileLaw, Measure.sum_apply _ (measurableSet_singleton _)]
  simp [Measure.dirac_apply', measurableSet_singleton, Set.indicator_apply, eq_comm (a := a)]

end LorentzMirror.Homogenization
