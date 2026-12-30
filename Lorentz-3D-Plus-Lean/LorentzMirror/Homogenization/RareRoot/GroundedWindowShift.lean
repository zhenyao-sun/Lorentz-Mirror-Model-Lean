import LorentzMirror.Homogenization.RareRoot.HarmonicPhaseRebase

open LorentzMirror.Moments
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Spatial endpoint for charging a named physical jump. The two
terminal halves of a physical bond use its same positive base site. -/
def namedChargeSite : PhysicalDart d → Site d
  | .inl a => a.1
  | .inr a => if a.2.2 then a.1 else (reverseState a).1

theorem namedChargeSite_shift (x : Site d) (a : PhysicalDart d) :
    namedChargeSite (shiftPhysicalDart x a) = x + namedChargeSite a := by
  cases a with
  | inl a => rfl
  | inr a =>
    cases h : a.2.2 <;> simp [shiftPhysicalDart,namedChargeSite,shiftState,reverseState,h,add_assoc]

/-- The actual grounded energy charged by jump endpoints whose
physical representatives are in a coordinate window around the root. -/
noncomputable def finiteGroundedWindow (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (s : V.PathSigns ω) (f : State d → ℂ) (root : Site d) (R : ℕ) : ℝ :=
  let O := V.orientationFromSigns ω C s
  let G := V.directed ω C O
  let u := groundedPhysicalHarmonicWalk V ω C s f
  ∑ e : V.Arrow ω C O,
    let E := Complex.normSq (u (G.head e) - u (G.tail e))
    (if cellWithin R (namedChargeSite (physicalArrowName V ω C O e)) root then E else 0) +
      (if cellWithin R (namedChargeSite (physicalArrowEnd V ω C O e)) root then E else 0)

/-- Both actual grounded increments and the physical endpoint slots
in the comparison window transport under recentering. -/
theorem finiteGroundedWindow_rebase (V : CutVolume d) (x : Site d) (ω : Environment d)
    (C : Finset (Site d)) (s : (rebaseVolume V x).PathSigns (translate x ω))
    (f g : State d → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hphase : ∀ t, g (shiftState x t) = ζ * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) (root : Site d) (R : ℕ) :
    finiteGroundedWindow (rebaseVolume V x) (translate x ω) (rebaseBox C x) s f root R =
      finiteGroundedWindow V ω C
        (pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s)
        g (x+root) R := by
  let U := rebaseVolume V x
  let η := translate x ω
  let C' := rebaseBox C x
  let t := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s
  let O := U.orientationFromSigns η C' s
  let D := V.orientationFromSigns ω C t
  let G := U.directed η C' O
  let H := V.directed ω C D
  let u := groundedPhysicalHarmonicWalk U η C' s f
  let v := groundedPhysicalHarmonicWalk V ω C t g
  let charge (a : V.Arrow ω C D) :=
    (if cellWithin R (namedChargeSite (physicalArrowName V ω C D a)) (x+root) then
      Complex.normSq (v (H.head a) - v (H.tail a)) else 0) +
    (if cellWithin R (namedChargeSite (physicalArrowEnd V ω C D a)) (x+root) then
      Complex.normSq (v (H.head a) - v (H.tail a)) else 0)
  let J := rebaseArrowEquiv V x ω C s
  have hc (y : Site d) : cellWithin R (x+y) (x+root) ↔ cellWithin R y root := by
    simp [cellWithin,Pi.add_apply]
  change _ = ∑ a, charge a
  rw [← Equiv.sum_comp J charge]
  apply Finset.sum_congr rfl
  intro e _
  have ht : physicalArrowName V ω C D (J e) = shiftPhysicalDart x (physicalArrowName U η C' O e) :=
    rebaseArrowEquiv_name V x ω C s e
  have hh : physicalArrowEnd V ω C D (J e) = shiftPhysicalDart x (physicalArrowEnd U η C' O e) :=
    rebaseArrowEquiv_end V x ω C s e
  have he : Complex.normSq (v (H.head (J e)) - v (H.tail (J e))) =
      Complex.normSq (u (G.head e) - u (G.tail e)) :=
    groundedPhysicalHarmonicWalk_arrow_energy_rebase V x ω C s f g ζ hζ hphase hf hg e
  dsimp only [charge,Function.comp_apply]
  rw [ht,hh,namedChargeSite_shift,namedChargeSite_shift,hc,hc,he]

private theorem gridCellIndex_one (x : Site d) : gridCellIndex 1 x = x := by
  funext i
  simp [gridCellIndex]

theorem namedChargeSite_finite_endpoints (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (O : V.Orientation ω C) (e : V.Arrow ω C O) :
    let G := V.directed ω C O
    finiteHarmonicEndpointCell V ω C 1 (G.head e) = namedChargeSite (physicalArrowEnd V ω C O e) ∧
    finiteHarmonicEndpointCell V ω C 1 (G.tail e) = namedChargeSite (physicalArrowName V ω C O e) := by
  intro G
  constructor
  · have he := physicalArrowEnd_represents V ω C O e
    change match G.head e with
      | .inl x => ∃ q, physicalArrowEnd V ω C O e = .inl (x.val.val,q)
      | .inr t => physicalArrowEnd V ω C O e = .inr t.val.state at he
    cases h : G.head e with
    | inl v =>
      rw [h] at he
      obtain ⟨q,hq⟩ := he
      rw [hq]
      exact gridCellIndex_one _
    | inr t =>
      rw [h] at he
      rw [he]
      exact gridCellIndex_one _
  · cases h : G.tail e with
    | inl v =>
      obtain ⟨q,hq⟩ := (physicalArrowName_tail_site V ω C O e v).mp h
      rw [hq]
      exact gridCellIndex_one _
    | inr t =>
      have he : e.val = V.terminalJump ω C t := (V.activeTail_eq_inr_iff ω C e.val t).mp h
      have ht : physicalArrowName V ω C O e = .inr t.val.state := by
        unfold physicalArrowName
        rw [he]
        rfl
      rw [ht]
      exact gridCellIndex_one _

/-- Summing actual grounded windows over qualifying positive cut slots
is precisely the finite endpoint charge with physical coordinates. -/
theorem finiteGroundedWindow_charge_eq (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (s : V.PathSigns ω) (f : State d → ℂ)
    (R H : ℕ) (roots : Finset (PositiveRootSlot d)) (extra : PositiveRootSlot d → Prop) :
    let good (r : PositiveRootSlot d) := finiteDoubleSource V ω C s r ∧ extra r ∧
      (roots.filter (fun c => V.cut c.bond = true ∧ cellWithin (R+R) c.1 r.1)).card ≤ H
    let O := V.orientationFromSigns ω C s
    let G := V.directed ω C O
    let u := groundedPhysicalHarmonicWalk V ω C s f
    (∑ r ∈ roots, if good r then finiteGroundedWindow V ω C s f r.1 R else 0) =
      finiteDoubleSourceEndpointCharge V ω C s 1 R H roots extra
        (fun e => Complex.normSq (u (G.head e) - u (G.tail e))) := by
  intro good O G u
  unfold finiteDoubleSourceEndpointCharge finiteGroundedWindow
  simp only [gridCellIndex_one]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hg : good r
  · simp only [if_pos hg]
    apply Finset.sum_congr rfl
    intro e _
    obtain ⟨he₁,he₂⟩ := namedChargeSite_finite_endpoints V ω C (V.orientationFromSigns ω C s) e
    simp only [he₁,he₂,show finiteDoubleSource V ω C s r ∧ extra r ∧
      (roots.filter (fun c => V.cut c.bond = true ∧ cellWithin (R+R) c.1 r.1)).card ≤ H from hg,
      true_and]
    rw [cellWithin_comm (x := r.1)
        (y := namedChargeSite (physicalArrowEnd V ω C (V.orientationFromSigns ω C s) e)),
      cellWithin_comm (x := r.1)
        (y := namedChargeSite (physicalArrowName V ω C (V.orientationFromSigns ω C s) e)),add_comm]
  · simp only [if_neg hg]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have hg' : ¬ (finiteDoubleSource V ω C s r ∧ extra r ∧
      (roots.filter (fun c => V.cut c.bond = true ∧ cellWithin (R+R) c.1 r.1)).card ≤ H) := hg
    simp [hg']

theorem finiteDoubleSource_iff_named_arrows
    (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (s : V.PathSigns ω) (r : PositiveRootSlot d) :
    let O := V.orientationFromSigns ω C s
    finiteDoubleSource V ω C s r ↔ V.cut r.bond = true ∧
      (∃ e : V.Arrow ω C O, physicalArrowName V ω C O e = .inr r.state) ∧
      ∃ e : V.Arrow ω C O, physicalArrowName V ω C O e = .inr (reverseState r.state) := by
  intro O
  have hterm (a : State d) :
      (∃ t : V.Terminal, t.val.state = a ∧ V.IsSource ω C O t) ↔
      ∃ e : V.Arrow ω C O, physicalArrowName V ω C O e = .inr a := by
    constructor
    · rintro ⟨t,hn,hs⟩
      exact ⟨⟨V.terminalJump ω C t,hs⟩, congrArg Sum.inr hn⟩
    · rintro ⟨e,he⟩
      cases hd : e.val.val.val with
      | inl v => simp [physicalArrowName,hd,finiteDartName] at he
      | inr t =>
        have he' : V.terminalJump ω C t = e.val :=
          (V.terminalJump_unique ω C t e.val hd).symm
        refine ⟨t,?_,?_⟩
        · exact Sum.inr.inj (by simpa only [physicalArrowName,hd,finiteDartName,Sum.map_inr] using he)
        · change O.forward (V.terminalJump ω C t) = true
          rw [he']
          exact e.property
  unfold finiteDoubleSource
  change _ ↔ _ ∧ (_ ∧ _)
  constructor
  · rintro ⟨hc,t,u,ht,hu,hs,hr⟩
    exact ⟨hc,(hterm _).mp ⟨t,ht,hs⟩,(hterm _).mp ⟨u,hu,hr⟩⟩
  · rintro ⟨hc,ht,hu⟩
    obtain ⟨t,hn,hs⟩ := (hterm _).mpr ht
    obtain ⟨u,hm,hr⟩ := (hterm _).mpr hu
    exact ⟨hc,t,u,hn,hm,hs,hr⟩

/-- The positive original bond and both real outward terminal names
transport under recentering as one two-source gate. -/
theorem finiteDoubleSource_rebase (V : CutVolume d) (x : Site d)
    (ω : Environment d) (C : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω)) (r : PositiveRootSlot d) :
    finiteDoubleSource (rebaseVolume V x) (translate x ω) (rebaseBox C x) s r ↔
    finiteDoubleSource V ω C (pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) s) (x+r.1,r.2) := by
  let U := rebaseVolume V x
  let η := translate x ω
  let C' := rebaseBox C x
  let t := pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s
  let O := U.orientationFromSigns η C' s
  let D := V.orientationFromSigns ω C t
  let J := rebaseArrowEquiv V x ω C s
  have h (a : State d) :
      (∃ e : U.Arrow η C' O, physicalArrowName U η C' O e = .inr a) ↔
        (∃ e : V.Arrow ω C D, physicalArrowName V ω C D e = .inr (shiftState x a)) := by
    constructor
    · rintro ⟨e,he⟩
      exact ⟨J e,(rebaseArrowEquiv_name V x ω C s e).trans (congrArg (shiftPhysicalDart x) he)⟩
    · rintro ⟨e,he⟩
      have hh := rebaseArrowEquiv_name V x ω C s (J.symm e)
      change physicalArrowName V ω C D (J (J.symm e)) = _ at hh
      rw [Equiv.apply_symm_apply,he] at hh
      exact ⟨J.symm e,(Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩) hh.symm⟩
  have hc : U.cut r.bond = V.cut (PositiveRootSlot.bond (x+r.1,r.2)) := by
    change V.cut (shiftBond x (physicalBond r.state)) = V.cut (physicalBond (shiftState x r.state))
    rw [physicalBond_shiftState]
  have hu := finiteDoubleSource_iff_named_arrows U η C' s r
  have hv := finiteDoubleSource_iff_named_arrows V ω C t (x+r.1,r.2)
  dsimp only at hu hv
  change finiteDoubleSource U η C' s r ↔ finiteDoubleSource V ω C t (x+r.1,r.2)
  rw [hu,hv]
  change (U.cut r.bond = true ∧ _ ∧ _) ↔
    V.cut (PositiveRootSlot.bond (x+r.1,r.2)) = true ∧ _ ∧ _
  rw [hc,h r.state,h (reverseState r.state),← reverseState_shiftState]
  rfl

/-- Ordinary positive-root slots inside the physical volume. -/
def positiveRootSlots (V : CutVolume d) : Finset (PositiveRootSlot d) :=
  V.sites.product Finset.univ

private def shiftRootSlot (x : Site d) (r : PositiveRootSlot d) : PositiveRootSlot d :=
  (x+r.1,r.2)

private theorem shiftRootSlot_injective (x : Site d) : Function.Injective (shiftRootSlot x) := by
  intro r s h
  have h₁ : x+r.1 = x+s.1 := congrArg Prod.fst h
  have h₂ := congrArg (fun a : PositiveRootSlot d => a.2) h
  exact Prod.ext (add_left_cancel h₁) h₂

private theorem positiveRootSlots_rebase (V : CutVolume d) (x : Site d) :
    (positiveRootSlots (rebaseVolume V x)).image (shiftRootSlot x) = positiveRootSlots V := by
  ext r
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs,_⟩ := Finset.mem_product.mp hq
    exact Finset.mem_product.mpr ⟨(mem_rebaseBox V.sites x q.1).mp hs,Finset.mem_univ _⟩
  · intro h
    obtain ⟨hc,_⟩ := Finset.mem_product.mp h
    let q : PositiveRootSlot d := (r.1-x,r.2)
    have hq : shiftRootSlot x q = r := by
      apply Prod.ext
      · change x+(r.1-x) = r.1
        abel
      · rfl
    refine Finset.mem_image.mpr ⟨q,Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,hq⟩
    apply (mem_rebaseBox V.sites x q.1).mpr
    rwa [show x+q.1 = r.1 from congrArg Prod.fst hq]

/-- One physical capped charge before Palm normalization. The cap
counts the actual positive bond slots in the twice-larger window. -/
noncomputable def finiteGroundedChargeAt (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (s : V.PathSigns ω) (f : State d → ℂ) (r : PositiveRootSlot d) (R H : ℕ) : ℝ :=
  if finiteDoubleSource V ω C s r ∧
    ((positiveRootSlots V).filter fun a => V.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1).card ≤ H
  then finiteGroundedWindow V ω C s f r.1 R else 0

theorem finiteGroundedChargeAt_nonneg (V : CutVolume d) (ω : Environment d) (C : Finset (Site d))
    (s : V.PathSigns ω) (f : State d → ℂ) (r : PositiveRootSlot d) (R H : ℕ) :
    0 ≤ finiteGroundedChargeAt V ω C s f r R H := by
  unfold finiteGroundedChargeAt
  split
  · unfold finiteGroundedWindow
    apply Finset.sum_nonneg
    intro e _
    exact add_nonneg (by split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl)
      (by split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl)
  · exact le_rfl

theorem finiteGroundedChargeAt_rebase (V : CutVolume d) (x : Site d) (ω : Environment d)
    (C : Finset (Site d)) (s : (rebaseVolume V x).PathSigns (translate x ω))
    (f g : State d → ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hphase : ∀ t, g (shiftState x t) = ζ * f t)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1) (r : PositiveRootSlot d) (R H : ℕ) :
    finiteGroundedChargeAt (rebaseVolume V x) (translate x ω) (rebaseBox C x) s f r R H =
      finiteGroundedChargeAt V ω C
        (pathSignsTransport (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s)
        g (shiftRootSlot x r) R H := by
  let U := rebaseVolume V x
  have hward (q : PositiveRootSlot d) :
      (U.cut q.bond = true ∧ cellWithin (R+R) q.1 r.1) ↔
        V.cut (shiftRootSlot x q).bond = true ∧ cellWithin (R+R) (shiftRootSlot x q).1 (shiftRootSlot x r).1 := by
    constructor <;> rintro ⟨hc,hd⟩
    · exact ⟨by simpa [U,rebaseVolume,shiftRootSlot,PositiveRootSlot.bond,PositiveRootSlot.state,
          ← physicalBond_shiftState,shiftState] using hc,
        by simpa [shiftRootSlot,cellWithin,Pi.add_apply] using hd⟩
    · exact ⟨by simpa [U,rebaseVolume,shiftRootSlot,PositiveRootSlot.bond,PositiveRootSlot.state,
          ← physicalBond_shiftState,shiftState] using hc,
        by simpa [shiftRootSlot,cellWithin,Pi.add_apply] using hd⟩
  have hs :
      ((positiveRootSlots U).filter fun a => U.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1).image
        (shiftRootSlot x) =
      (positiveRootSlots V).filter fun a => V.cut a.bond = true ∧ cellWithin (R+R) a.1 (shiftRootSlot x r).1 := by
    let P (a : PositiveRootSlot d) :=
      V.cut a.bond = true ∧ cellWithin (R+R) a.1 (shiftRootSlot x r).1
    have hfilter :
        (positiveRootSlots U).filter (fun a => U.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1) =
          (positiveRootSlots U).filter (fun a => P (shiftRootSlot x a)) := by
      ext a
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => hward a
    rw [hfilter, ← Finset.filter_image (p := P),positiveRootSlots_rebase V x]
  have hc := (Finset.card_image_of_injective _ (shiftRootSlot_injective x)).symm.trans
    (congrArg Finset.card hs)
  unfold finiteGroundedChargeAt
  rw [finiteDoubleSource_rebase V x ω C s r,show ((positiveRootSlots U).filter
    (fun a => U.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1)).card = _ from hc,
    finiteGroundedWindow_rebase V x ω C s f g ζ hζ hphase hf hg r.1 R]
  rfl

/-- The finite charge is determined by its named chart, its named
oriented arcs, and the cut flags in the cap. This comparison avoids
identifying dependent arrow types across two finite reconstructions. -/
theorem finiteGroundedChargeAt_named_congr
    (V U : CutVolume d) (ω η : Environment d) (C D : Finset (Site d))
    (s : V.PathSigns ω) (t : U.PathSigns η) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (r : PositiveRootSlot d) (R H : ℕ)
    (hslots : positiveRootSlots V = positiveRootSlots U)
    (hcut : ∀ a ∈ positiveRootSlots V, V.cut a.bond = U.cut a.bond)
    (hrcut : V.cut r.bond = U.cut r.bond)
    (hchart : physicalPortWalkChart V ω C (V.orientationFromSigns ω C s) =
      physicalPortWalkChart U η D (U.orientationFromSigns η D t))
    (hnames : ∀ a : PhysicalDart d,
      (∃ e, physicalArrowName V ω C (V.orientationFromSigns ω C s) e = a) ↔
      ∃ e, physicalArrowName U η D (U.orientationFromSigns η D t) e = a)
    (hends : ∀ (e : V.Arrow ω C (V.orientationFromSigns ω C s))
      (a : U.Arrow η D (U.orientationFromSigns η D t)),
      physicalArrowName V ω C (V.orientationFromSigns ω C s) e =
        physicalArrowName U η D (U.orientationFromSigns η D t) a →
      physicalArrowEnd V ω C (V.orientationFromSigns ω C s) e =
        physicalArrowEnd U η D (U.orientationFromSigns η D t) a) :
    finiteGroundedChargeAt V ω C s f r R H = finiteGroundedChargeAt U η D t f r R H := by
  let O := V.orientationFromSigns ω C s
  let P := U.orientationFromSigns η D t
  let N := physicalArrowName V ω C O
  let M := physicalArrowName U η D P
  have hsource : finiteDoubleSource V ω C s r ↔ finiteDoubleSource U η D t r := by
    have h₁ := finiteDoubleSource_iff_named_arrows V ω C s r
    have h₂ := finiteDoubleSource_iff_named_arrows U η D t r
    dsimp only at h₁ h₂
    rw [h₁,h₂,hrcut,hnames (.inr r.state),hnames (.inr (reverseState r.state))]
  have hcap : ((positiveRootSlots V).filter fun a => V.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1) =
      ((positiveRootSlots U).filter fun a => U.cut a.bond = true ∧ cellWithin (R+R) a.1 r.1) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha,hc,hw⟩
      exact ⟨hslots ▸ ha,(hcut a ha).symm ▸ hc,hw⟩
    · rintro ⟨ha,hc,hw⟩
      have hh : a ∈ positiveRootSlots V := hslots.symm ▸ ha
      exact ⟨hh,(hcut a hh) ▸ hc,hw⟩
  unfold finiteGroundedChargeAt
  rw [propext hsource,hcap]
  congr 1
  have hfwd (e : V.Arrow ω C O) : ∃ a : U.Arrow η D P, M a = N e :=
    (hnames (N e)).mp ⟨e,rfl⟩
  let j (e : V.Arrow ω C O) : U.Arrow η D P := (hfwd e).choose
  have hj (e : V.Arrow ω C O) : M (j e) = N e := (hfwd e).choose_spec
  have hbij : Function.Bijective j := by
    constructor
    · intro e a h
      apply (physicalArrowName_injective V ω C O)
      change N e = N a
      rw [← hj e,← hj a,h]
    · intro a
      obtain ⟨e,he⟩ := (hnames (M a)).mpr ⟨a,rfl⟩
      exact ⟨e,physicalArrowName_injective U η D P ((hj e).trans he)⟩
  let J := Equiv.ofBijective j hbij
  let G := V.directed ω C O
  let F := U.directed η D P
  let u := groundedPhysicalHarmonicWalk V ω C s f
  let v := groundedPhysicalHarmonicWalk U η D t f
  let charge (a : U.Arrow η D P) :=
    (if cellWithin R (namedChargeSite (M a)) r.1 then
      Complex.normSq (v (F.head a) - v (F.tail a)) else 0) +
    (if cellWithin R (namedChargeSite (physicalArrowEnd U η D P a)) r.1 then
      Complex.normSq (v (F.head a) - v (F.tail a)) else 0)
  change _ = ∑ a, charge a
  rw [← Equiv.sum_comp J charge]
  apply Finset.sum_congr rfl
  intro e _
  have he := hends e (J e) (hj e).symm
  obtain ⟨hvh,hvt⟩ := groundedPhysicalHarmonicWalk_named_endpoints U η D t f hf (J e)
  obtain ⟨huh,hut⟩ := groundedPhysicalHarmonicWalk_named_endpoints V ω C s f hf e
  have hvh' : v (F.head (J e)) = u (G.head e) :=
    hvh.trans (by rw [← hchart,← he]; exact huh.symm)
  have hvt' : v (F.tail (J e)) = u (G.tail e) :=
    hvt.trans (by rw [← hchart,show physicalArrowName U η D P (J e) = _ from hj e]; exact hut.symm)
  dsimp only [Function.comp_apply,charge]
  rw [show M (J e) = _ from hj e,← he,hvh',hvt']

end LorentzMirror.Homogenization
