import LorentzMirror.Homogenization.CommonSignLaw
import LorentzMirror.Homogenization.TerminalObservables
import LorentzMirror.Homogenization.RootSeparation
import LorentzMirror.Homogenization.GridObservedReports

open Filter MeasureTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

private theorem terminalReadout_reverse {ω : Environment d} {kept : Set (PhysicalBond d)}
    {a b : State d} {n : ℕ} (h : terminalReadout ω kept a = some (n,b)) :
    terminalReadout ω kept (reverseState b) = some (n,reverseState a) := by
  obtain ⟨ht,he⟩ := terminalReadout_eq_some_iff.mp h
  rw [← he]
  exact terminalReadout_eq_some_iff.mpr ⟨ht.reverse, stateAt_reverse_end ω a n⟩

private theorem exit_of_distinct_inputs_ne {ω : Environment d} {kept : Set (PhysicalBond d)}
    {a a' b b' : State d} {n m : ℕ}
    (h : terminalReadout ω kept a = some (n,b))
    (h' : terminalReadout ω kept a' = some (m,b')) (hne : a ≠ a') : b ≠ b' := by
  intro he
  subst b'
  have hrs := (terminalReadout_reverse h).symm.trans (terminalReadout_reverse h')
  exact hne (by simpa using congrArg (fun z => reverseState z.2) (Option.some.inj hrs))

/-- The two actual cut segments at a separating root use distinct
terminal bits. Both outgoing orientations have exact conditional mass
one quarter under the common sign law. -/
theorem separatedRoot_twoOutgoing_signLaw (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) {a b c : State d} {n m : ℕ}
    (hb : terminalReadout ω (infiniteKept cut) a = some (n,b))
    (hc : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,c))
    (hsep : b ≠ a) :
    commonSignLaw d {bits | sharedPathForward rank bits (reverseState a) b = true ∧
      sharedPathForward rank bits a c = true} = ((2 : ℝ≥0∞)⁻¹)^2 := by
  have ha : reverseState a ≠ a := reverseState_ne _
  have hca : c ≠ reverseState a := by
    intro h
    subst c
    have hR := terminalReadout_reverse hc
    rw [reverseState_reverseState, hb] at hR
    exact hsep (congrArg Prod.snd (Option.some.inj hR))
  have hbc : b ≠ c := exit_of_distinct_inputs_ne hb hc ha.symm
  let left (i : Bool) := if i then reverseState a else a
  let right (i : Bool) := if i then b else c
  let forward (i : Bool) := rank (left i) < rank (right i)
  let key (i : Bool) := if forward i then left i else right i
  have hkey : key true ≠ key false := by
    unfold key
    split <;> split
    · exact ha
    · exact hca.symm
    · exact hsep
    · exact hbc
  let emb : Bool ↪ State d := ⟨key, by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (hkey h.symm).elim
    · exact (hkey h).elim
    · rfl⟩
  let value (i : Bool) : Bool := decide (forward i)
  have hbit (bits : State d → Bool) (i : Bool) :
      bits (emb i) = value i ↔ sharedPathForward rank bits (left i) (right i) = true := by
    by_cases hi : rank (left i) < rank (right i) <;>
      simp [emb,value,key,forward,hi,sharedPathForward]
  have he : {bits : State d → Bool | sharedPathForward rank bits (reverseState a) b = true ∧
      sharedPathForward rank bits a c = true} = {bits | ∀ i, bits (emb i) = value i} := by
    ext bits
    constructor
    · intro hh i
      cases i
      · exact (hbit bits false).mpr hh.2
      · exact (hbit bits true).mpr hh.1
    · intro hh
      exact ⟨(hbit bits true).mp (hh true), (hbit bits false).mp (hh false)⟩
  rw [he,commonSignLaw_injective_pattern,Fintype.card_bool]

/-- At fixed positive cut rate the quarter weight applies on almost
every separating physical root, with the two endpoints given by the
actual infinite stopped readout. -/
theorem separatedRoot_twoOutgoing_signLaw_ae (ω : Environment d) (a : State d)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) :
    ∀ᵐ cut ∂latticeCutLaw d rate, cut ∈ separatedCutRoot ω a →
      ∃ (n m : ℕ) (b c : State d),
        terminalReadout ω (infiniteKept cut) a = some (n,b) ∧
        terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,c) ∧
        commonSignLaw d {bits | sharedPathForward rank bits (reverseState a) b = true ∧
          sharedPathForward rank bits a c = true} = ((2 : ℝ≥0∞)⁻¹)^2 := by
  filter_upwards [separatedCutRoot_ae_iff_distinct_exit ω a rate hpos,
    all_cut_terminals_have_traversal_ae ω rate hpos] with cut hs ht hc
  obtain ⟨hroot,n,b,hne,hb⟩ := hs.mp hc
  obtain ⟨m,hm⟩ := ht (reverseState a) (by rwa [physicalBond_reverseState])
  let c := stateAt ω (reverseState a) m
  have hread : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,c) :=
    terminalReadout_eq_some_iff.mpr ⟨hm,rfl⟩
  exact ⟨n,m,b,c,hb,hread,separatedRoot_twoOutgoing_signLaw ω cut rank hb hread hne⟩

/-- The actual separating root with both of its physical segments
oriented outwards. -/
def separatedRootTwoOutgoing (ω : Environment d) (a : State d)
    (rank : State d → ℕ) : Set ((PhysicalBond d → Bool) × (State d → Bool)) :=
  {z | z.1 ∈ separatedCutRoot ω a ∧ ∃ (n m : ℕ) (b c : State d),
    terminalReadout ω (infiniteKept z.1) a = some (n,b) ∧
    terminalReadout ω (infiniteKept z.1) (reverseState a) = some (m,c) ∧
    sharedPathForward rank z.2 (reverseState a) b = true ∧
    sharedPathForward rank z.2 a c = true}

open Set

local instance separatedRootReadoutSpace : MeasurableSpace (Option (ℕ × State d)) := ⊤

private theorem measurable_fixed_readout (ω : Environment d) (a : State d) :
    Measurable (fun cut => terminalReadout ω (infiniteKept cut) a) :=
  (measurable_infiniteTerminalReadout a).comp (measurable_const.prodMk measurable_id)

private theorem measurableSet_separatingCut (ω : Environment d) (a : State d) :
    MeasurableSet (separatedCutRoot ω a) := by
  have he : separatedCutRoot ω a =
      {cut | cut (physicalBond a) = true} ∩
      (⋃ n : ℕ, {cut | terminalReadout ω (infiniteKept cut) a = some (n,a)})ᶜ := by
    ext cut
    simp [separatedCutRoot]
  rw [he]
  exact ((measurable_pi_apply (physicalBond a)) (measurableSet_singleton true)).inter
    (MeasurableSet.iUnion fun n => measurable_fixed_readout ω a
      (show MeasurableSet {some (n,a)} from trivial)).compl

theorem measurableSet_separatedRootTwoOutgoing (ω : Environment d) (a : State d)
    (rank : State d → ℕ) :
    MeasurableSet (separatedRootTwoOutgoing ω a rank) := by
  have hsign (x y : State d) : Measurable (fun bits => sharedPathForward rank bits x y) := by
    by_cases h : rank x < rank y
    · simpa [sharedPathForward,h] using (measurable_pi_apply x : Measurable fun f : State d → Bool => f x)
    · simp only [sharedPathForward,if_neg h]
      exact (measurable_of_countable Bool.not).comp
        (measurable_pi_apply y : Measurable fun f : State d → Bool => f y)
  have he : separatedRootTwoOutgoing ω a rank =
      Prod.fst ⁻¹' separatedCutRoot ω a ∩
      (⋃ n : ℕ, ⋃ m : ℕ, ⋃ b : State d, ⋃ c : State d,
        Prod.fst ⁻¹' {cut | terminalReadout ω (infiniteKept cut) a = some (n,b)} ∩
        Prod.fst ⁻¹' {cut | terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,c)} ∩
        Prod.snd ⁻¹' {bits | sharedPathForward rank bits (reverseState a) b = true} ∩
        Prod.snd ⁻¹' {bits | sharedPathForward rank bits a c = true}) := by
    ext z
    simp only [separatedRootTwoOutgoing,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iUnion]
    tauto
  rw [he]
  exact (measurable_fst (measurableSet_separatingCut ω a)).inter
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun b =>
      MeasurableSet.iUnion fun c =>
      (((measurable_fst (measurable_fixed_readout ω a
        (show MeasurableSet {some (n,b)} from trivial))).inter
      (measurable_fst (measurable_fixed_readout ω (reverseState a)
        (show MeasurableSet {some (m,c)} from trivial)))).inter
        (measurable_snd (hsign (reverseState a) b (measurableSet_singleton true)))).inter
        (measurable_snd (hsign a c (measurableSet_singleton true))))

/-- The genuine joint cut and sign event has the exact rare-root
normalizing mass, one quarter of the separating cut event. -/
theorem separatedRootTwoOutgoing_mass (ω : Environment d) (a : State d)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) :
    ((latticeCutLaw d rate).prod (commonSignLaw d)) (separatedRootTwoOutgoing ω a rank) =
      ((2 : ℝ≥0∞)⁻¹)^2 * (latticeCutLaw d rate) (separatedCutRoot ω a) := by
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  rw [Measure.prod_apply (measurableSet_separatedRootTwoOutgoing ω a rank)]
  have he : (fun cut => commonSignLaw d (Prod.mk cut ⁻¹' separatedRootTwoOutgoing ω a rank)) =ᵐ[
      latticeCutLaw d rate] (separatedCutRoot ω a).indicator (fun _ => ((2 : ℝ≥0∞)⁻¹)^2) := by
    filter_upwards [separatedRoot_twoOutgoing_signLaw_ae ω a rate hpos rank] with cut hc
    by_cases hs : cut ∈ separatedCutRoot ω a
    · obtain ⟨n,m,b,c,hb,hc,hm⟩ := hc hs
      have he : Prod.mk cut ⁻¹' separatedRootTwoOutgoing ω a rank =
          {bits | sharedPathForward rank bits (reverseState a) b = true ∧
            sharedPathForward rank bits a c = true} := by
        ext bits
        constructor
        · rintro ⟨_,n',m',b',c',h'b,h'c,h₁,h₂⟩
          have hbb : b' = b := congrArg Prod.snd (Option.some.inj (h'b.symm.trans hb))
          have hcc : c' = c := congrArg Prod.snd (Option.some.inj (h'c.symm.trans hc))
          exact ⟨hbb ▸ h₁,hcc ▸ h₂⟩
        · intro h
          exact ⟨hs,n,m,b,c,hb,hc,h⟩
      rw [he, hm, indicator_of_mem hs]
    · have he : Prod.mk cut ⁻¹' separatedRootTwoOutgoing ω a rank = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hs h.1
      rw [he, measure_empty, indicator_of_notMem hs]
  rw [lintegral_congr_ae he,lintegral_indicator (measurableSet_separatingCut ω a),lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

private theorem terminalState_injective (V : CutVolume d) :
    Function.Injective (fun t : V.Terminal => t.val.state) := by
  intro t u h
  change (t.val.1.val, t.val.2) = (u.val.1.val, u.val.2) at h
  obtain ⟨hs,hp⟩ := Prod.mk.inj h
  exact Subtype.ext (Prod.ext (Subtype.ext hs) hp)

/-- In the common physical boxes the two-source separating sign event
stabilizes exactly to the joint infinite event, at every retained core. -/
theorem separatedRootTwoOutgoing_box_eventually_ae (ω : Environment d) (a : State d)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hr : Function.Injective rank) (bits : State d → Bool)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, cut (physicalBond a) = true →
      ∀ᶠ i in atTop, let V := CutVolume.mk (boxes i) cut
        ∀ core : Finset (Site d),
          (∃ t u : V.Terminal, t.val.state = reverseState a ∧ u.val.state = a ∧
            (V.terminalExit ω t).val.state ≠ a ∧
            (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)).forward
              (V.terminalJump ω core t) = true ∧
            (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)).forward
              (V.terminalJump ω core u) = true) ↔
          (cut,bits) ∈ separatedRootTwoOutgoing ω a rank := by
  filter_upwards [cutSource_readout_eventually_ae ω rate hpos rank hr bits boxes hex,
    separatedCutRoot_ae_iff_distinct_exit ω a rate hpos] with cut hread hsep hcut
  obtain ⟨n,b,hb,hbn⟩ := hread (reverseState a) (by simpa using hcut)
  rw [reverseState_reverseState] at hb
  obtain ⟨m,c,hc,hcn⟩ := hread a hcut
  have hinf : (cut,bits) ∈ separatedRootTwoOutgoing ω a rank ↔
      b ≠ a ∧ sharedPathForward rank bits (reverseState a) b = true ∧
        sharedPathForward rank bits a c = true := by
    constructor
    · rintro ⟨hs,n',m',b',c',hb',hc',hs₁,hs₂⟩
      have hbb : b' = b := congrArg Prod.snd (Option.some.inj (hb'.symm.trans hb))
      have hcc : c' = c := congrArg Prod.snd (Option.some.inj (hc'.symm.trans hc))
      refine ⟨?_, hbb ▸ hs₁, hcc ▸ hs₂⟩
      intro h
      exact hs.2 ⟨n,h ▸ hb⟩
    · rintro ⟨hne,hs₁,hs₂⟩
      exact ⟨hsep.mpr ⟨hcut,n,b,hne,hb⟩,n,m,b,c,hb,hc,hs₁,hs₂⟩
  filter_upwards [hbn,hcn] with i hi hj
  obtain ⟨t,ht,hbt,hst⟩ := hi
  obtain ⟨u,hu,hcu,hsu⟩ := hj
  dsimp only
  intro core
  rw [hinf]
  constructor
  · rintro ⟨t',u',ht',hu',hne,hst',hsu'⟩
    have het := terminalState_injective _ (ht'.trans ht.symm)
    have heu := terminalState_injective _ (hu'.trans hu.symm)
    subst t'
    subst u'
    exact ⟨hbt ▸ hne, (hst core).symm.trans hst', (hsu core).symm.trans hsu'⟩
  · rintro ⟨hne,hs₁,hs₂⟩
    exact ⟨t,u,ht,hu,hbt.symm ▸ hne,(hst core).trans hs₁,(hsu core).trans hs₂⟩

end LorentzMirror.Homogenization
