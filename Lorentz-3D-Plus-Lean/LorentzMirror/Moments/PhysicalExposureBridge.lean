import LorentzMirror.Moments.ActivityBridge
import LorentzMirror.Moments.PathOrientation
import LorentzMirror.Moments.MarkedSampling
import LorentzMirror.Escape.Retention.PhysicalCompression
import LorentzMirror.Escape.Retention.PhysicalSigns

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d)

noncomputable section

/-- Both implementations use the same set of active site half-incidences. -/
def activeHalfDart (a : Retention.ActiveHalf ω V.sites V.cuts) : V.ActiveDart ω :=
  let x : V.PortAt := (⟨a.val.1, a.property.1⟩, a.val.2)
  ⟨.inl x, (V.active_iff_retention ω x).2 a.property.2⟩

/-- The cut volume's physical path signs furnish the half-incidence
signs in the retention exposure, with exactly the same physical flips. -/
def physicalHalfSigns (s : V.PathSigns ω) : Retention.HalfSigns ω V.sites V.cuts where
  sign a := s.forward (V.pathEntry ω (V.activeHalfDart ω a))
  reverse_sign a h := by
    have hc :
        V.activeHalfDart ω (Retention.ActiveHalf.reverseKept ω V.sites V.cuts a h) =
          (V.alternating ω ∅).cross (V.activeHalfDart ω a) := by
      apply Subtype.ext
      change (.inl (⟨(reverseState a.val).1, _⟩, (reverseState a.val).2) : V.Dart) =
        V.cross (.inl (⟨a.val.1, a.property.1⟩, a.val.2))
      have hn : ¬ V.IsTerminated (⟨a.val.1, a.property.1⟩, a.val.2) :=
        fun ht => ((V.terminated_iff_not_kept _).1 ht) h
      classical
      rw [cross, dite_eq_right hn]
      rfl
    rw [hc, V.pathEntry_cross, s.opposite_forward]
  scatter_sign a := by
    let x : V.PortAt := (⟨a.val.1, a.property.1⟩, a.val.2)
    have hx : V.Active ω (.inl x) := (V.active_iff_retention ω x).2 a.property.2
    have hs : V.activeHalfDart ω (Retention.ActiveHalf.scatter ω V.sites V.cuts a) =
        (V.alternating ω ∅).turn ⟨.inl x, hx⟩ := by
      apply Subtype.ext
      change (.inl (⟨(Retention.localMate ω a.val).1, _⟩, (Retention.localMate ω a.val).2) : V.Dart) =
        V.exposedTurn ω ∅ (.inl x)
      simp [exposedTurn, scatter, x, Retention.localMate]
    rw [hs, V.pathEntry_scatter_site, s.opposite_forward]
    rfl

def exposureBoxOrientation (s : V.PathSigns ω) : Retention.BoxOrientation V.sites V.cuts :=
  (V.physicalHalfSigns ω s).boxOrientation

theorem exposureBoxOrientation_active (s : V.PathSigns ω) (x : V.PortAt) :
    (V.exposureBoxOrientation ω s).active x.state ↔ V.Active ω (.inl x) := by
  change x.1.val ∈ V.sites ∧ _ ↔ _
  rw [← V.active_iff_retention ω x]
  exact ⟨And.right, fun h => ⟨x.1.property, h⟩⟩

open Classical in
/-- The individually reported partners are precisely the outside-core
matching values. At a core site there is no individual report. -/
def exposureKnown (core : Finset (Site d)) (x : V.sites) (v : Port d) : Option (Port d) :=
  if x.val ∈ core then none else some (ω x.val v)

/-- When all sites are exposed as stopping vertices, a route is a single
physical crossing, including the one-half crossing at a cut terminal. -/
def elementaryJump (a : V.ActiveDart ω) : V.Jump ω V.sites := by
  classical
  refine ⟨a, Subtype.ext ?_⟩
  change V.exposedTurn ω V.sites a.val = a.val
  cases a.val with
  | inl x => simp [exposedTurn, x.1.property]
  | inr t => rfl

theorem elementaryJump_length (a : V.ActiveDart ω) :
    (V.alternating ω V.sites).length (V.elementaryJump ω a) = 1 := by
  let A := V.alternating ω V.sites
  let e := V.elementaryJump ω a
  have hstop : A.turn (A.step^[1] e.val) = A.step^[1] e.val :=
    (V.elementaryJump ω (A.step e.val)).property
  exact le_antisymm (A.length_le_of_hit e (by norm_num) hstop) (A.length_pos e)

/-- The retention arrow labels are the same physical outward darts,
with a terminal dart used for an incoming terminal arrow. -/
def elementaryLabelDart (s : V.PathSigns ω) :
    (V.exposureBoxOrientation ω s).Label → V.ActiveDart ω
  | .inl e => V.activeHalfDart ω ⟨e.val, e.property.2.1⟩
  | .inr e =>
    let x : V.PortAt := (⟨e.val.val.1,e.val.property.1⟩, e.val.val.2)
    let t : V.Terminal := ⟨x, (V.terminated_iff_not_kept x).2 e.property⟩
    ⟨.inr t, V.terminal_active ω t⟩

theorem elementaryLabelDart_forward (s : V.PathSigns ω)
    (e : (V.exposureBoxOrientation ω s).Label) :
    (V.orientationFromSigns ω V.sites s).forward
      (V.elementaryJump ω (V.elementaryLabelDart ω s e)) = true := by
  cases e with
  | inl e =>
    obtain ⟨h, hsign⟩ := e.property.2.2
    exact hsign
  | inr e =>
    let a := V.elementaryLabelDart ω s (.inr e)
    let b : Retention.ActiveHalf ω V.sites V.cuts := ⟨e.val.val, e.val.property.2.1⟩
    have he : (V.alternating ω ∅).cross a = V.activeHalfDart ω b := by
      apply Subtype.ext
      rfl
    have hn : (V.physicalHalfSigns ω s).sign b ≠ true :=
      fun h => e.val.property.2.2 ⟨b.property, h⟩
    have hh : s.forward (V.pathEntry ω ((V.alternating ω ∅).cross a)) = false := by
      rw [he]
      change (V.physicalHalfSigns ω s).sign b = false
      cases hc : (V.physicalHalfSigns ω s).sign b
      · rfl
      · exact (hn hc).elim
    rw [V.pathEntry_cross, s.opposite_forward] at hh
    change s.forward (V.pathEntry ω a) = true
    simpa using hh

/-- The elementary arrow parametrization agrees with the cut network
when every site is a stopping point. -/
def elementaryArrow (s : V.PathSigns ω) (e : (V.exposureBoxOrientation ω s).Label) :
    V.Arrow ω V.sites (V.orientationFromSigns ω V.sites s) :=
  ⟨V.elementaryJump ω (V.elementaryLabelDart ω s e), V.elementaryLabelDart_forward ω s e⟩

theorem elementaryArrow_injective (s : V.PathSigns ω) :
    Function.Injective (V.elementaryArrow ω s) := by
  intro e f h
  have hd : (V.elementaryLabelDart ω s e).val = (V.elementaryLabelDart ω s f).val :=
    congrArg (fun a : V.Arrow ω V.sites (V.orientationFromSigns ω V.sites s) => a.val.val.val) h
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact congrArg (fun p : V.PortAt => p.state) (Sum.inl.inj hd)
    | inr f => cases hd
  | inr e =>
    cases f with
    | inl f => cases hd
    | inr f =>
      apply congrArg Sum.inr
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun t : V.Terminal => t.val.state) (Sum.inr.inj hd)

theorem elementaryArrow_surjective (s : V.PathSigns ω) :
    Function.Surjective (V.elementaryArrow ω s) := by
  intro e
  let B := V.exposureBoxOrientation ω s
  have hsign : s.forward (V.pathEntry ω e.val.val) = true := e.property
  rcases hd : e.val.val.val with x | t
  · let a : Retention.ActiveHalf ω V.sites V.cuts :=
      ⟨x.state, x.1.property, (V.active_iff_retention ω x).1 (hd ▸ e.val.val.property)⟩
    have ha : V.activeHalfDart ω a = e.val.val := Subtype.ext hd.symm
    let l : B.Out := ⟨x.state, x.1.property, a.property,
      ⟨a.property, by change s.forward (V.pathEntry ω (V.activeHalfDart ω a)) = true
                      rwa [ha]⟩⟩
    refine ⟨.inl l, Subtype.ext (Subtype.ext ?_)⟩
    exact ha
  · let a : Retention.ActiveHalf ω V.sites V.cuts :=
      ⟨t.val.state, t.val.1.property, (V.active_iff_retention ω t.val).1
        ((V.active_cross ω (.inl t.val)).1 (by
          rw [show V.cross (.inl t.val) = .inr t from by
            classical
            simp [cross, t.property]]
          exact V.terminal_active ω t))⟩
    have ha : V.activeHalfDart ω a = (V.alternating ω ∅).cross e.val.val := by
      apply Subtype.ext
      change (.inl t.val : V.Dart) = V.cross e.val.val.val
      rw [hd, cross]
    have hn : ¬ B.outward t.val.state := by
      rintro ⟨h, hs⟩
      change s.forward (V.pathEntry ω (V.activeHalfDart ω a)) = true at hs
      rw [ha, V.pathEntry_cross, s.opposite_forward, hsign] at hs
      cases hs
    let l : B.Entry := ⟨⟨t.val.state, t.val.1.property, a.property, hn⟩,
      (V.terminated_iff_not_kept t.val).1 t.property⟩
    refine ⟨.inr l, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    exact hd.symm

/-- The elementary labelled arrow equivalence before the outside-core
reports are contracted. -/
def elementaryArrowEquiv (s : V.PathSigns ω) :
    (V.exposureBoxOrientation ω s).Label ≃ V.Arrow ω V.sites (V.orientationFromSigns ω V.sites s) :=
  Equiv.ofBijective (V.elementaryArrow ω s)
    ⟨V.elementaryArrow_injective ω s, V.elementaryArrow_surjective ω s⟩

def vertexSite : V.Vertex → Option (Site d)
  | .inl x => some x.val
  | .inr _ => none

private def dartSite (a : V.Dart) : Option (Site d) := V.vertexSite (V.endpoint a)

theorem elementaryJump_reverse_val (a : V.ActiveDart ω) :
    (V.reverseJump ω V.sites (V.elementaryJump ω a)).val.val = V.cross a.val := by
  let A := V.alternating ω V.sites
  change (A.step^[A.length (V.elementaryJump ω a)] a).val = _
  rw [V.elementaryJump_length, Function.iterate_one]
  exact congrArg Subtype.val (V.elementaryJump ω (A.cross a)).property

/-- Before forgetting terminal names, the two endpoints of an elementary
cut route have exactly the physical site incidence used by the exposure. -/
theorem elementaryLabel_tail_site (s : V.PathSigns ω)
    (e : (V.exposureBoxOrientation ω s).Label) :
    V.vertexSite (V.tail ω V.sites (V.elementaryArrow ω s e).val) =
      (V.exposureBoxOrientation ω s).graph.tail e := by
  cases e <;> rfl

theorem elementaryLabel_head_site (s : V.PathSigns ω)
    (e : (V.exposureBoxOrientation ω s).Label) :
    V.vertexSite (V.head ω V.sites (V.elementaryArrow ω s e).val) =
      (V.exposureBoxOrientation ω s).graph.head e := by
  classical
  change V.dartSite (V.reverseJump ω V.sites
    (V.elementaryJump ω (V.elementaryLabelDart ω s e))).val.val = _
  rw [V.elementaryJump_reverse_val]
  cases e with
  | inl e =>
    let x : V.PortAt := (⟨e.val.1,e.property.1⟩, e.val.2)
    change V.dartSite (V.cross (.inl x)) =
      if physicalBond x.state ∈ Retention.keptBonds V.sites V.cuts
      then some (reverseState x.state).1 else none
    by_cases h : V.IsTerminated x
    · rw [cross, dite_eq_left h, ite_eq_right ((V.terminated_iff_not_kept x).1 h)]
      rfl
    · have hk := not_not.mp (fun hn => h ((V.terminated_iff_not_kept x).2 hn))
      rw [cross, dite_eq_right h, ite_eq_left hk]
      rfl
  | inr e => rfl

/-- Physical activity is unchanged by extending the same box matchings
arbitrarily outside the box. The cut dart graph only uses inside sites. -/
theorem activity_congr_box (ω' : Environment d)
    (h : ∀ x ∈ V.sites, ω' x = ω x) (a : V.PortAt) :
    Retention.Active ω' (Retention.keptBonds V.sites V.cuts) a.state ↔
      Retention.Active ω (Retention.keptBonds V.sites V.cuts) a.state := by
  have he : V.scatter ω' = V.scatter ω := by
    funext z
    cases z with
    | inl z => simp [scatter, h z.1.val z.1.property]
    | inr z => rfl
  rw [← V.active_iff_retention ω', ← V.active_iff_retention ω]
  unfold Active Joined
  rw [he]

/-- The frozen field itself is a matching compatible with both masks.
This is a physical feasibility witness for the exact exposure. -/
def exposureCompatible (s : V.PathSigns ω) (i : V.sites) :
    Retention.CompatibleMatching ((V.exposureBoxOrientation ω s).portMask i) :=
  ⟨ω i.val, fun v => by
    change (V.exposureBoxOrientation ω s).active (i.val, ω i.val v) ↔
      (V.exposureBoxOrientation ω s).active (i.val, v)
    change (V.exposureBoxOrientation ω s).active (PortAt.state (V := V) (i, ω i.val v)) ↔
      (V.exposureBoxOrientation ω s).active (PortAt.state (V := V) (i, v))
    rw [V.exposureBoxOrientation_active ω s, V.exposureBoxOrientation_active ω s]
    exact V.active_scatter ω (.inl (i, v))⟩

theorem exposureCompatible_extends (s : V.PathSigns ω) (x : Site d) (hx : x ∈ V.sites) :
    (V.exposureBoxOrientation ω s).extendField (V.exposureCompatible ω s) x = ω x := by
  classical
  simp [Retention.BoxOrientation.extendField, hx, exposureCompatible]

theorem exposureCompatible_direction (s : V.PathSigns ω) :
    (V.exposureBoxOrientation ω s).RespectsDirection (V.exposureCompatible ω s) := by
  intro a ha hactive
  let B := V.exposureBoxOrientation ω s
  let b : Retention.ActiveHalf ω V.sites V.cuts := ⟨a, hactive⟩
  have hm : Retention.localMate (B.extendField (V.exposureCompatible ω s)) a = Retention.localMate ω a := by
    unfold Retention.localMate
    rw [V.exposureCompatible_extends ω s a.1 ha]
  rw [hm]
  have hf (a : Retention.ActiveHalf ω V.sites V.cuts) :
      B.outward a.val ↔ (V.physicalHalfSigns ω s).sign a = true :=
    ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨a.property, hh⟩⟩
  have ho := hf (Retention.ActiveHalf.scatter ω V.sites V.cuts b)
  have hi := hf b
  change B.outward (Retention.localMate ω a) ↔ ¬ B.outward a
  rw [show Retention.localMate ω a = (Retention.ActiveHalf.scatter ω V.sites V.cuts b).val from rfl,
    ho, show a = b.val from rfl, hi, (V.physicalHalfSigns ω s).scatter_sign b]
  simp

open Classical in
/-- The actual frozen sample belongs to its compressed physical report.
No arbitrary inactive completions or hypothetical physical signs are
needed to witness feasibility of the outside-core exposure. -/
theorem exposure_observedProfile (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d) :
    (V.exposureBoxOrientation ω s).ObservedProfile flags (V.exposureKnown ω core)
      (fun x => (flags x, ω x.val)) := by
  refine ⟨fun x => ⟨rfl, hblank x⟩, ?_, V.exposureCompatible ω s, fun _ => rfl,
    V.exposureCompatible_direction ω s, ?_⟩
  · intro x v u hu
    by_cases hx : x.val ∈ core <;> simp [exposureKnown, hx] at hu
    exact hu
  · intro a ha
    change a.1 ∈ V.sites ∧ Retention.Active ω _ a ↔
      Retention.Active ((V.exposureBoxOrientation ω s).extendField (V.exposureCompatible ω s)) _ a
    rw [and_iff_right ha]
    let x : V.PortAt := (⟨a.1,ha⟩,a.2)
    exact (V.activity_congr_box ω _ (V.exposureCompatible_extends ω s) x).symm

open Classical in
theorem exposure_feasible (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d) :
    Nonempty ((V.exposureBoxOrientation ω s).ActiveCompletions flags (V.exposureKnown ω core)) := by
  have hm := ((V.exposureBoxOrientation ω s).mem_physicalProfile_iff flags
    (V.exposureKnown ω core) _).mpr (V.exposure_observedProfile ω s core flags hblank)
  obtain ⟨⟨x, _⟩, _, _⟩ := Finset.mem_map.mp hm
  exact ⟨x⟩

/-- The outside-core exposure obtained from the actual cut-volume
sample, compressed by the verified finite report contraction. -/
def exposureCompression (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d) :=
  (V.exposureBoxOrientation ω s).physicalCompression flags (V.exposureKnown ω core)
    (V.exposure_feasible ω s core flags hblank)

open Classical in
/-- The actual reported exposure has positive finite law mass at interior
densities: its observed sample is a compatible positive atom. -/
theorem exposureCompression_positive (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (p : ℝ) (hp : 0 < density p) (hp' : density p < 1) :
    let B := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    let image := B.compressedPhysicalProfile flags known (V.exposure_feasible ω s core flags hblank)
    markedBoxLaw V.sites p (Finset.univ.map image) ≠ 0 := by
  intro B known image
  let w : Retention.MarkedProfile V.sites d := fun x => (flags x, ω x.val)
  have hm : w ∈ Finset.univ.map image :=
    (B.mem_compressedPhysicalProfile_iff flags known (V.exposure_feasible ω s core flags hblank) w).2
      (V.exposure_observedProfile ω s core flags hblank)
  have hs := Retention.markedProfileLaw_atom p (w := w) (flags := flags) (fun x => ⟨rfl, hblank x⟩)
  have ha : 0 < markedBoxLaw V.sites p {w} := by
    change 0 < Retention.markedProfileLaw V.sites d p {w}
    rw [hs, Retention.flagProfileWeight]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    apply ne_of_gt
    cases hx : flags x
    · simp only [hx, Bool.false_eq_true, if_false, ENNReal.ofReal_pos, sub_pos]
      exact hp'
    · simp only [hx, if_true]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne'
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  exact (ha.trans_le (measure_mono (Set.singleton_subset_iff.mpr hm))).ne'

open Classical in
/-- The marked law used in the cut-network construction has the verified
uniform posterior on the finite compressed assignment space of this
outside-core report. The route-label identification between the two
compression constructions is a separate deterministic question. -/
theorem exposureCompression_cond (s : V.PathSigns ω) (core : Finset (Site d))
    (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (p : ℝ) (D : Finset (V.exposureCompression ω s core flags hblank).graph.AcyclicAssignments) :
    let B := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    let image := B.compressedPhysicalProfile flags known (V.exposure_feasible ω s core flags hblank)
    let μ := markedBoxLaw V.sites p
    μ (Finset.univ.map image) ≠ 0 →
      μ[↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map image) |
        ↑(Finset.univ.map image)] =
      (D.card : ℝ≥0∞) / (Fintype.card
        (V.exposureCompression ω s core flags hblank).graph.AcyclicAssignments : ℝ≥0∞) := by
  intro B known profile μ hpos
  exact B.compressedPhysicalProfile_cond flags known p (V.exposure_feasible ω s core flags hblank) D hpos

end

end LorentzMirror.Moments.CutVolume
