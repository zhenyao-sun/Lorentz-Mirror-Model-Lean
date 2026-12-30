import LorentzMirror.Homogenization.SpatialFiniteCesaroEnergy
import LorentzMirror.Homogenization.SpatialFiniteHarmonicSlots
import LorentzMirror.Homogenization.SpatialGradientExhaustion

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "A" => physicalPortWalkChart V ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

/-- The finite-time grounded gradient in the original physical slot frame. -/
noncomputable def finiteGroundedCesaroArrowGradient (f : State d → ℂ) (N : ℕ)
    (e : V.Arrow ω K O) : ℂ :=
  chartGroundedCesaroMean A f N (physicalArrowEnd V ω K O e) -
    chartGroundedCesaroMean A f N (physicalArrowName V ω K O e)

theorem finiteGroundedCesaroArrowGradient_eq (f : State d → ℂ) (N : ℕ) (e : V.Arrow ω K O) :
    let u₀ : Vertex → ℂ := Sum.elim (fun x => physicalCesaroWalk V ω K s f N (.inl x))
      (fun _ => 0)
    finiteGroundedCesaroArrowGradient V ω K s f N e =
      u₀ ((G).head e) - u₀ ((G).tail e) := by
  intro u₀
  have hhead : chartGroundedCesaroMean A f N (physicalArrowEnd V ω K O e) = u₀ ((G).head e) := by
    have h := physicalArrowEnd_represents V ω K O e
    cases hh : (G).head e with
    | inl x =>
      rw [hh] at h
      obtain ⟨p,hp⟩ := h
      rw [hp]
      exact (physicalCesaroWalk_interior V ω K s f N x p).symm
    | inr t =>
      rw [hh] at h
      rw [h]
      rfl
  have htail : chartGroundedCesaroMean A f N (physicalArrowName V ω K O e) = u₀ ((G).tail e) := by
    cases hh : (G).tail e with
    | inl x =>
      obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω K O e x).mp hh
      rw [hp]
      exact (physicalCesaroWalk_interior V ω K s f N x p).symm
    | inr t =>
      have he := (V.tail_terminal_iff ω K O t e).mp hh
      change chartGroundedCesaroMean A f N (finiteDartName V e.val.val.val) = 0
      rw [he]
      rfl
  exact congrArg₂ (· - ·) hhead htail

noncomputable def finiteGroundedCesaroSlotGradient (f : State d → ℂ) (N : ℕ) (a : PhysicalDart d) : ℂ :=
  if h : ∃ e, physicalArrowName V ω K O e = a then
    finiteGroundedCesaroArrowGradient V ω K s f N h.choose
  else 0

theorem finiteGroundedCesaroSlotGradient_at_arrow (f : State d → ℂ) (N : ℕ)
    (e : V.Arrow ω K O) :
    finiteGroundedCesaroSlotGradient V ω K s f N (physicalArrowName V ω K O e) =
      finiteGroundedCesaroArrowGradient V ω K s f N e := by
  unfold finiteGroundedCesaroSlotGradient
  have he : ∃ j, physicalArrowName V ω K O j = physicalArrowName V ω K O e := ⟨e,rfl⟩
  rw [dite_eq_left he,physicalArrowName_injective V ω K O he.choose_spec]

theorem finiteGroundedCesaroSlotGradient_core (f : State d → ℂ) (N : ℕ) (a : State d) :
    finiteGroundedCesaroSlotGradient V ω K s f N (.inl a) =
      chartGroundedCesaroCoreGradient A f N a := by
  by_cases h : a.2 ∈ (A).outgoing a.1
  · obtain ⟨e,he⟩ := (mem_physicalOutgoingPorts_iff V ω K O a.1 a.2).mp h
    rw [← he,finiteGroundedCesaroSlotGradient_at_arrow,finiteGroundedCesaroArrowGradient,he]
    unfold chartGroundedCesaroCoreGradient
    rw [ite_eq_left h,physicalPortWalkChart_jumpEnd V ω K O e a he]
  · have hn : ¬ ∃ e, physicalArrowName V ω K O e = .inl a :=
      fun he => h ((mem_physicalOutgoingPorts_iff V ω K O a.1 a.2).mpr he)
    simp [finiteGroundedCesaroSlotGradient,chartGroundedCesaroCoreGradient,h,hn]

/-- Reindex the full deterministic energy bound by the exact physical
labels. The count includes each labelled arrow once. -/
theorem finiteGroundedCesaroSlotGradient_energy_le (f : State d → ℂ) (N : ℕ) (hN : N ≠ 0)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    (∑ a ∈ finiteGroundedArrowSlots V ω K s, Complex.normSq
      (finiteGroundedCesaroSlotGradient V ω K s f N a)) ≤
      (∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1) +
      Fintype.card V.Terminal + (8 * (d : ℝ) / (N : ℝ)) * (V.sites.card : ℝ) := by
  unfold finiteGroundedArrowSlots
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, finiteGroundedCesaroSlotGradient_at_arrow,
    finiteGroundedCesaroArrowGradient_eq]
  exact physicalCesaroWalk_grounded_energy_le_per_site V ω K s f N hN hf

/-- The outward sign of a terminal's interior half is complementary to
the actual orientation of its terminal jump, for every retained core. -/
theorem physicalTerminal_source_iff_not_outward (t : V.Terminal) :
    V.IsSource ω K O t ↔ ¬ (V.exposureBoxOrientation ω s).outward t.val.state := by
  have hcross : V.cross (.inl t.val) = .inr t := by
    simp [CutVolume.cross,t.property]
  have hActive : V.Active ω (.inl t.val) :=
    (V.active_cross ω (.inl t.val)).mp (hcross ▸ V.terminal_active ω t)
  have hbox := (V.exposureBoxOrientation_active ω s t.val).mpr hActive
  let a : V.ActiveDart ω := ⟨.inl t.val,hActive⟩
  have ha : V.activeHalfDart ω ⟨t.val.state,hbox⟩ = a := rfl
  have hOut : (V.exposureBoxOrientation ω s).outward t.val.state ↔ s.forward (V.pathEntry ω a) = true := by
    change (∃ h, (V.physicalHalfSigns ω s).sign ⟨t.val.state,h⟩ = true) ↔ _
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨hbox,h⟩⟩
  have hc : (V.alternating ω ∅).cross a = (V.terminalJump ω K t).val :=
    Subtype.ext hcross
  have hEntry := V.pathEntry_cross ω a
  rw [hc, V.pathEntry_terminalJump ω K] at hEntry
  have hRev : V.pathEntry ω a = V.reverseJump ω ∅ (V.terminalPathEquiv ω t) := by
    rw [hEntry,V.reverseJump_reverseJump]
  rw [hOut,hRev,s.opposite_forward]
  change s.forward (V.pathEntry ω (V.terminalJump ω K t).val) = true ↔ _
  rw [V.pathEntry_terminalJump ω K]
  cases s.forward (V.terminalPathEquiv ω t) <;> decide

/-- Restricting the finite slot energy to genuine cut sources keeps its
actual source head and removes only the artificial boundary slots. -/
theorem finiteGroundedCesaroSlotGradient_genuine_cut (f : State d → ℂ) (N : ℕ)
    (a : State d) (hcut : V.cut (physicalBond a) = true) :
    finiteGroundedCesaroSlotGradient V ω K s f N (.inr a) =
      if rootedFiniteSourceAt V ω s a then
        chartGroundedCesaroMean A f N
          (((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a))
      else 0 := by
  by_cases h : rootedFiniteSourceAt V ω s a
  · let t : V.Terminal := ⟨(⟨a.1,h.1⟩,a.2),Or.inr hcut⟩
    have ht : V.IsSource ω K O t := (physicalTerminal_source_iff_not_outward V ω K s t).mpr h.2.2
    let e := actualSourceArrow V ω K s t ht
    have he : physicalArrowName V ω K O e = .inr a := by
      change (Sum.inr t.val.state : PhysicalDart d) = _
      cases a
      rfl
    have hn := namedReturn_finiteBoxCut V ω K e.val
    change namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (physicalArrowName V ω K O e) =
      some (_,physicalArrowEnd V ω K O e) at hn
    rw [he] at hn
    rw [ite_eq_left h,hn,← he,finiteGroundedCesaroSlotGradient_at_arrow,
      finiteGroundedCesaroArrowGradient,he]
    simp [chartGroundedCesaroMean]
  · have hn : ¬ ∃ e, physicalArrowName V ω K O e = .inr a := by
      rintro ⟨e,he⟩
      cases hd : e.val.val.val with
      | inl q => simp [physicalArrowName,hd,finiteDartName] at he
      | inr t =>
        have ht : V.IsSource ω K O t := by
          have hJ := V.terminalJump_unique ω K t e.val hd
          change (O).forward (V.terminalJump ω K t) = true
          rw [← hJ]
          exact e.property
        have hname : t.val.state = a := by
          simpa [physicalArrowName,hd,finiteDartName] using he
        apply h
        rw [← hname]
        exact ⟨t.val.1.property,hname ▸ hcut,(physicalTerminal_source_iff_not_outward V ω K s t).mp ht⟩
    simp [finiteGroundedCesaroSlotGradient,h,hn]

end LorentzMirror.Homogenization
