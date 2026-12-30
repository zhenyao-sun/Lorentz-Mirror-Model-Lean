import LorentzMirror.Homogenization.PhysicalFluxTerminalMeasurable
import LorentzMirror.Moments.FiniteGroundingBudget
import LorentzMirror.Homogenization.AmbientCurrentErrorReport
import LorentzMirror.Homogenization.PhysicalLongJumpCounting

open Function MeasureTheory Filter
open scoped Classical ENNReal unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {d : ℕ}

section Footprint

variable (S : Finset (Site d)) (c c' : PhysicalBond d → Bool)
variable (hcut : ∀ e ∈ internalBonds S, c e = c' e)
variable (ω η : Environment d) (hω : ∀ x ∈ S, ω x = η x)

local notation "U" => (CutVolume.mk S c)
local notation "V" => (CutVolume.mk S c')

include hcut in
private theorem footprintTerminated (p : (U).PortAt) : (U).IsTerminated p ↔ (V).IsTerminated p := by
  change (p.neighbor ∉ S ∨ c (physicalBond p.state) = true) ↔
    (p.neighbor ∉ S ∨ c' (physicalBond p.state) = true)
  by_cases hp : p.neighbor ∈ S
  · have he : physicalBond p.state ∈ internalBonds S := by
      apply (physicalBond_mem_internalBonds S p.state).mpr
      exact ⟨p.1.property,hp⟩
    rw [hcut _ he]
  · simp [hp]

private def footprintTerminal : (U).Terminal ≃ (V).Terminal :=
  Equiv.subtypeEquivRight (footprintTerminated S c c' hcut)

private def footprintDart : (U).Dart ≃ (V).Dart :=
  Equiv.sumCongr (Equiv.refl (U).PortAt) (footprintTerminal S c c' hcut)

private theorem footprintDart_name (a : (U).Dart) :
    finiteDartName V (footprintDart S c c' hcut a) = finiteDartName U a := by
  cases a <;> rfl

private theorem footprintDart_cross :
    Semiconj (footprintDart S c c' hcut) (U).cross (V).cross := by
  intro a
  cases a with
  | inr t => rfl
  | inl p =>
    change _ = (V).cross (.inl p)
    by_cases hp : (U).IsTerminated p
    · have hp' := (footprintTerminated S c c' hcut p).mp hp
      simp only [CutVolume.cross,dite_eq_left hp,dite_eq_left hp']
      rfl
    · have hp' := fun h => hp ((footprintTerminated S c c' hcut p).mpr h)
      simp only [CutVolume.cross,dite_eq_right hp,dite_eq_right hp']
      rfl

include hω in
private theorem footprintDart_scatter :
    Semiconj (footprintDart S c c' hcut) ((U).scatter ω) ((V).scatter η) := by
  intro a
  cases a with
  | inr t => rfl
  | inl p =>
    change Sum.inl (p.1,ω p.1.val p.2) = Sum.inl (p.1,η p.1.val p.2)
    rw [hω p.1.val p.1.property]

include hω

private theorem footprintDart_joined (a b : (U).Dart) :
    (V).Joined η (footprintDart S c c' hcut a) (footprintDart S c c' hcut b) ↔ (U).Joined ω a b := by
  unfold CutVolume.Joined
  rw [← footprintDart_cross S c c' hcut a,← footprintDart_scatter S c c' hcut ω η hω a]
  simp only [Equiv.apply_eq_iff_eq]

private theorem footprintDart_active (a : (U).Dart) :
    (V).Active η (footprintDart S c c' hcut a) ↔ (U).Active ω a := by
  let E := footprintDart S c c' hcut
  constructor
  · rintro ⟨t,h⟩
    have hh := h.lift E.symm (fun a b hab => by
      apply (footprintDart_joined S c c' hcut ω η hω _ _).mp
      simpa only [E,Equiv.apply_symm_apply] using hab)
    refine ⟨(footprintTerminal S c c' hcut).symm t,?_⟩
    change Relation.ReflTransGen ((U).Joined ω) (E.symm (E a)) (E.symm (.inr t)) at hh
    rw [Equiv.symm_apply_apply] at hh
    exact hh
  · rintro ⟨t,h⟩
    exact ⟨footprintTerminal S c c' hcut t,h.lift E
      (fun a b hab => (footprintDart_joined S c c' hcut ω η hω a b).mpr hab)⟩

private def footprintActive : (U).ActiveDart ω ≃ (V).ActiveDart η :=
  Equiv.subtypeEquiv (footprintDart S c c' hcut)
    (fun a => (footprintDart_active S c c' hcut ω η hω a).symm)

variable (K : Finset (Site d))

private theorem footprintDart_turn :
    Semiconj (footprintDart S c c' hcut) ((U).exposedTurn ω K) ((V).exposedTurn η K) := by
  intro a
  cases a with
  | inr t => rfl
  | inl p =>
    change _ = (V).exposedTurn η K (.inl p)
    by_cases hp : p.1.val ∈ K
    · simp [CutVolume.exposedTurn,hp,footprintDart]
    · simpa [CutVolume.exposedTurn,hp,footprintDart] using
        footprintDart_scatter S c c' hcut ω η hω (.inl p)

private theorem footprintActive_turn :
    Semiconj (footprintActive S c c' hcut ω η hω)
      ((U).alternating ω K).turn ((V).alternating η K).turn := fun a =>
  Subtype.ext (footprintDart_turn S c c' hcut ω η hω K a.val)

private theorem footprintActive_step :
    Semiconj (footprintActive S c c' hcut ω η hω)
      ((U).alternating ω K).step ((V).alternating η K).step := by
  intro a
  apply Subtype.ext
  exact (footprintDart_turn S c c' hcut ω η hω K ((U).cross a.val)).trans
    (congrArg ((V).exposedTurn η K) (footprintDart_cross S c c' hcut a.val))

/-- The full finite route population is unchanged by modifying cuts
outside the internal bonds or matchings outside the fixed box. -/
noncomputable def footprintJumpEquiv : (U).Jump ω K ≃ (V).Jump η K :=
  Equiv.subtypeEquiv (footprintActive S c c' hcut ω η hω) (fun a => by
    rw [← footprintActive_turn S c c' hcut ω η hω K a]
    exact (Equiv.apply_eq_iff_eq _).symm)

theorem footprintJumpEquiv_length (a : (U).Jump ω K) :
    ((V).alternating η K).length (footprintJumpEquiv S c c' hcut ω η hω K a) =
      ((U).alternating ω K).length a := by
  let A := (U).alternating ω K
  let D := (V).alternating η K
  let J := footprintJumpEquiv S c c' hcut ω η hω K
  let E := footprintActive S c c' hcut ω η hω
  have hAt (n : ℕ) : D.turn (D.step^[n] (J a).val) = D.step^[n] (J a).val ↔
      A.turn (A.step^[n] a.val) = A.step^[n] a.val := by
    have hi := (footprintActive_step S c c' hcut ω η hω K).iterate_right n a.val
    change E (A.step^[n] a.val) = D.step^[n] (J a).val at hi
    rw [← hi,← footprintActive_turn S c c' hcut ω η hω K]
    exact Equiv.apply_eq_iff_eq E
  change D.length (J a) = A.length a
  exact le_antisymm (D.length_le_of_hit _ (A.length_pos _) ((hAt _).mpr (A.opposite a).property))
    (A.length_le_of_hit _ (D.length_pos _) ((hAt _).mp (D.opposite (J a)).property))


omit hω in
private theorem footprintDart_site (a : (U).Dart) :
    (V).dartSite (footprintDart S c c' hcut a) = (U).dartSite a := by
  cases a <;> rfl

private theorem footprintJumpEquiv_routeSite (a : (U).Jump ω K)
    (i : Fin (((U).alternating ω K).length a))
    (j : Fin (((V).alternating η K).length (footprintJumpEquiv S c c' hcut ω η hω K a)))
    (hij : i.val = j.val) :
    (U).dartSite ((U).route ω K a i) =
      (V).dartSite ((V).route η K (footprintJumpEquiv S c c' hcut ω η hω K a) j) := by
  let E := footprintActive S c c' hcut ω η hω
  have h := (footprintActive_step S c c' hcut ω η hω K).iterate_right i.val a.val
  change E (((U).alternating ω K).step^[i.val] a.val) =
    ((V).alternating η K).step^[i.val] (footprintJumpEquiv S c c' hcut ω η hω K a).val at h
  have he : E (((U).alternating ω K).step^[i.val] a.val) =
      ((V).alternating η K).step^[j.val] (footprintJumpEquiv S c c' hcut ω η hω K a).val :=
    h.trans (by rw [hij])
  have hs := congrArg (fun t : (V).ActiveDart η => (V).dartSite t.val) he
  exact (footprintDart_site S c c' hcut ((U).route ω K a i)).symm.trans hs

theorem footprintJumpEquiv_diameter (a : (U).Jump ω K) :
    (V).jumpSiteDiameter η K (footprintJumpEquiv S c c' hcut ω η hω K a) =
      (U).jumpSiteDiameter ω K a := by
  let J := footprintJumpEquiv S c c' hcut ω η hω K
  have hlen := footprintJumpEquiv_length S c c' hcut ω η hω K a
  apply le_antisymm
  · unfold CutVolume.jumpSiteDiameter
    apply Finset.sup_le
    rintro ⟨i,j,k⟩ _
    let i' : Fin (((U).alternating ω K).length a) := ⟨i.val,hlen ▸ i.isLt⟩
    let j' : Fin (((U).alternating ω K).length a) := ⟨j.val,hlen ▸ j.isLt⟩
    have hi := footprintJumpEquiv_routeSite S c c' hcut ω η hω K a i' i rfl
    have hj := footprintJumpEquiv_routeSite S c c' hcut ω η hω K a j' j rfl
    simp only [Prod.fst,Prod.snd]
    rw [← hi,← hj]
    exact Finset.le_sup (f := fun t : Fin (((U).alternating ω K).length a) ×
        Fin (((U).alternating ω K).length a) × Fin d =>
      ((U).dartSite ((U).route ω K a t.2.1) t.2.2 -
        (U).dartSite ((U).route ω K a t.1) t.2.2).toNat) (Finset.mem_univ (i',j',k))
  · unfold CutVolume.jumpSiteDiameter
    apply Finset.sup_le
    rintro ⟨i,j,k⟩ _
    let i' : Fin (((V).alternating η K).length (J a)) := ⟨i.val,hlen.symm ▸ i.isLt⟩
    let j' : Fin (((V).alternating η K).length (J a)) := ⟨j.val,hlen.symm ▸ j.isLt⟩
    have hi := footprintJumpEquiv_routeSite S c c' hcut ω η hω K a i i' rfl
    have hj := footprintJumpEquiv_routeSite S c c' hcut ω η hω K a j j' rfl
    simp only [Prod.fst,Prod.snd]
    rw [hi,hj]
    exact Finset.le_sup (f := fun t : Fin (((V).alternating η K).length (J a)) ×
        Fin (((V).alternating η K).length (J a)) × Fin d =>
      ((V).dartSite ((V).route η K (J a) t.2.1) t.2.2 -
        (V).dartSite ((V).route η K (J a) t.1) t.2.2).toNat) (Finset.mem_univ (i',j',k))

include hcut in
theorem footprint_sum_jumpMoment (r : ℕ) :
    (∑ e : (U).Jump ω K, (((U).jumpSiteDiameter ω K e + 1 : ℕ) : ℝ)^r) =
      ∑ e : (V).Jump η K, (((V).jumpSiteDiameter η K e + 1 : ℕ) : ℝ)^r := by
  apply Fintype.sum_equiv (footprintJumpEquiv S c c' hcut ω η hω K)
  intro e
  rw [footprintJumpEquiv_diameter]

end Footprint



theorem footprint_sum_jumpMoment_of_same_sites (U V : CutVolume d) (hs : U.sites = V.sites)
    (hc : ∀ e ∈ internalBonds U.sites, U.cut e = V.cut e)
    (ω η : Environment d) (hω : ∀ x ∈ U.sites, ω x = η x)
    (K : Finset (Site d)) (r : ℕ) :
    (∑ e : U.Jump ω K, ((U.jumpSiteDiameter ω K e + 1 : ℕ) : ℝ)^r) =
      ∑ e : V.Jump η K, ((V.jumpSiteDiameter η K e + 1 : ℕ) : ℝ)^r := by
  obtain ⟨sites,c⟩ := U
  obtain ⟨sites',c'⟩ := V
  change sites = sites' at hs
  subst sites'
  let W := CutVolume.mk sites c
  let T := CutVolume.mk sites c'
  refine @Fintype.sum_equiv (W.Jump ω K) (T.Jump η K) ℝ
    (W.instFintypeJump ω K) (T.instFintypeJump η K) _ (footprintJumpEquiv sites c c' hc ω η hω K)
    (fun e => ((W.jumpSiteDiameter ω K e + 1 : ℕ) : ℝ)^r)
    (fun e => ((T.jumpSiteDiameter η K e + 1 : ℕ) : ℝ)^r) ?_
  intro e
  rw [footprintJumpEquiv_diameter]

/-- Retain exactly the marked site profile and internal cut profile
of the original experiment on the prescribed physical box. -/
def restrictMarkedFluxSample (sites : Finset (Site d)) :
    MarkedCutSample d → MarkedSample sites × CutSample sites :=
  Prod.map sites.restrict (internalBonds sites).restrict

theorem restrictMarkedFluxSample_preserves (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    MeasurePreserving (restrictMarkedFluxSample sites) (markedCutSampleLaw d p rate)
      (markedFiniteLaw sites p rate) := by
  have hm : Measurable (sites.restrict : (Site d → Bool × Matching d) → MarkedSample sites) := sites.measurable_restrict
  have hc : Measurable ((internalBonds sites).restrict : (PhysicalBond d → Bool) → CutSample sites) := (internalBonds sites).measurable_restrict
  refine ⟨hm.prodMap hc,?_⟩
  unfold restrictMarkedFluxSample markedCutSampleLaw markedFiniteLaw
  rw [← Measure.map_prod_map _ _ hm hc,markedEnvironmentLaw_map_profile]
  have h := latticeCutLaw_map_internal sites rate
  change (latticeCutLaw d rate).map ((internalBonds sites).restrict : (PhysicalBond d → Bool) →
    CutSample sites) = cutLaw sites rate at h
  rw [h]
  rfl

/-- A finite oriented population is bounded by the population of both
directions. The inequality remains valid after averaging physical signs. -/
theorem finiteFluxPopulationMoment_le_unsigned
    (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank) (r : ℕ) :
    finiteFluxPopulationMoment V ω K rank hr r ≤
      (∑ e : V.Jump ω K, ((V.jumpSiteDiameter ω K e + 1 : ℕ) : ℝ)^r) / V.sites.card := by
  let μ := commonSignLaw d
  let S := sharedPhysicalPathSigns V ω rank hr
  let w (e : V.Jump ω K) : ℝ := ((V.jumpSiteDiameter ω K e + 1 : ℕ) : ℝ)^r
  let G (s : V.PathSigns ω) := ∑ e : V.Arrow ω K (V.orientationFromSigns ω K s), w e.val
  have hs : Measurable S := measurable_to_countable' (measurableSet_sharedPhysicalPathSigns V ω rank hr)
  letI : IsProbabilityMeasure μ := by unfold μ commonSignLaw; infer_instance
  letI : IsFiniteMeasure (μ.map S) := μ.isFiniteMeasure_map S
  have hG : Integrable (fun bits => G (S bits)) μ := by
    apply (integrable_map_measure (measurable_of_countable G).aestronglyMeasurable hs.aemeasurable).mp
    exact (SimpleFunc.ofFinite G).integrable_of_isFiniteMeasure
  change ((∫ bits, G (S bits) ∂μ) / V.sites.card) ≤ _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∫ _ : State d → Bool, (∑ e, w e) ∂μ := by
      apply integral_mono hG (integrable_const _)
      intro bits
      let O := V.orientationFromSigns ω K (S bits)
      change (∑ e : V.Arrow ω K O, w e.val) ≤ _
      rw [sum_originalJumps_eq_orientations O w]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by
        unfold w
        positivity)
    _ = _ := by simp [μ,w]


section SourceBox

variable {B b : ℕ} [NeZero B] [NeZero b]

/-- The centered corner convention of the original full-box witness. -/
def fluxBoxAnchor (B b n : ℕ) : Site d := fun _ => -((B*b^n/2 : ℕ) : ℤ)

def fluxBoxSites (B b n : ℕ) : Finset (Site d) :=
  cellSites (fluxBoxAnchor B b n) (B*b^n)

theorem cube_eq_fluxBoxSites (B b n : ℕ) : cube d (B*b^n) = fluxBoxSites B b n :=
  cube_eq_cellSites_centered _ _

noncomputable def fluxProfileCore (B b n L K M : ℕ) [NeZero B] (h : ℝ) (hb : 0 < b)
    (z : MarkedSample (fluxBoxSites (d := d) B b n) × CutSample (fluxBoxSites (d := d) B b n)) :
    Finset (Site d) :=
  let sites := fluxBoxSites (d := d) B b n
  let V := sampleVolume sites z.2
  let base := sampledCellBase sites (fluxBoxAnchor B b n) B L K M h true z
  let corners := frontierCorners (fluxBoxAnchor B b n) B b n base
  V.retainedCore (profileEnvironment sites z.1) (LorentzMirror.Moments.sampleMark z.1) corners
    (frontierCorners_inside (fluxBoxAnchor B b n) hb base)

noncomputable def fluxProfileUnsignedMoment (n L K M : ℕ) (h : ℝ) (r : ℕ)
    (z : MarkedSample (fluxBoxSites (d := d) B b n) × CutSample (fluxBoxSites (d := d) B b n)) : ℝ :=
  let sites := fluxBoxSites (d := d) B b n
  let V := sampleVolume sites z.2
  let ω := profileEnvironment sites z.1
  let C := fluxProfileCore B b n L K M h (NeZero.pos b) z
  ∑ e : V.Jump ω C, ((V.jumpSiteDiameter ω C e + 1 : ℕ) : ℝ)^r

/-- The original ambient finite population uses the exact physical
core from the marked-and-cut restriction. -/
theorem ambientFluxCore_eq_profile (n L K M : ℕ) (h : ℝ) (z : MarkedCutSample d) :
    let w := restrictMarkedFluxSample (fluxBoxSites B b n) z
    uncenteredMarkedGridCore (B := B) (b := b) L M K h
      (fun y => (z.1 y).1) (fun y => (z.1 y).2) z.2 n =
        fluxProfileCore B b n L K M h (NeZero.pos b) w := by
  intro w
  let anchor : Site d := fluxBoxAnchor B b n
  let sites := fluxBoxSites (d := d) B b n
  let V := sampleVolume sites w.2
  let ω : Environment d := fun y => (z.1 y).2
  let η := profileEnvironment sites w.1
  let u : FairProfile V.sites V.cuts := ⟨w.1,V.markedProfileReferenceSigns w.1⟩
  have hs : cube d (B*b^n) = sites := cube_eq_fluxBoxSites B b n
  have hη (y : Site d) (hy : y ∈ sites) : ω y = η y := by
    simp [ω,η,w,restrictMarkedFluxSample,profileEnvironment,extendSample,hy]
  have hmark (y : Site d) (hy : y ∈ cube d (B*b^n)) :
      (z.1 y).1 = LorentzMirror.Moments.sampleMark w.1 y := by
    have hy' : y ∈ sites := hs ▸ hy
    change (z.1 y).1 = LorentzMirror.Moments.sampleMark w.1 y
    change y ∈ fluxBoxSites (d := d) B b n at hy'
    simp only [LorentzMirror.Moments.sampleMark,dite_eq_left hy']
    rfl
  have hcut : V.cut = extendCutFootprint (internalBonds sites) ((internalBonds sites).restrict z.2) := rfl
  have ha (a : State d) (ha : a.1 ∈ cube d (B*b^n)) :
      Active ω (keptBonds (cube d (B*b^n)) (cutSet z.2)) a ↔
      Active η (keptBonds (cube d (B*b^n)) (cutSet V.cut)) a := by
    rw [hs,hcut]
    rw [← keptBonds_extendCutFootprint sites (internalBonds sites) (fun _ h => h) z.2]
    have ha' : a.1 ∈ sites := hs ▸ ha
    exact active_boxMatching_congr V ω η hη a.1 ha' a.2
  refine (uncenteredMarkedGridCore_congr_active b n (NeZero.pos b) L K M h _ _ ω η
    z.2 V.cut hmark ha).trans ?_
  exact (uncenteredMarkedGridCore_eq_report (B := B) b n (NeZero.pos b) L K M h w.2 u).trans
    (fullBoxMomentCoreRule_observed anchor (NeZero.pos b) L K M h w.2 u)


/-- A physical finite moment on the original infinite-law field is
dominated by the unsigned sum on the restricted finite profile. -/
theorem ambientFluxPopulationMoment_le_profile
    (n L K M : ℕ) (h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (r : ℕ)
    (z : MarkedCutSample d) :
    ambientFluxPopulationMoment (B := B) (b := b) L M K h rank hr n r z ≤
      fluxProfileUnsignedMoment (B := B) (b := b) n L K M h r
        (restrictMarkedFluxSample (fluxBoxSites B b n) z) / (fluxBoxSites (d := d) B b n).card := by
  let sites := fluxBoxSites (d := d) B b n
  let U := CutVolume.mk (cube d (B*b^n)) z.2
  let w := restrictMarkedFluxSample sites z
  let V := sampleVolume sites w.2
  let ω : Environment d := fun y => (z.1 y).2
  let η := profileEnvironment sites w.1
  let C := fluxProfileCore B b n L K M h (NeZero.pos b) w
  have hU : U = CutVolume.mk sites z.2 := congrArg (fun S => CutVolume.mk S z.2) (cube_eq_fluxBoxSites B b n)
  let D := uncenteredMarkedGridCore (B := B) (b := b) L M K h (fun y => (z.1 y).1) ω z.2 n
  have hk : D = C := ambientFluxCore_eq_profile (B := B) (b := b) n L K M h z
  change finiteFluxPopulationMoment U ω D rank hr r ≤ _
  rw [hk,hU]
  refine (finiteFluxPopulationMoment_le_unsigned (CutVolume.mk sites z.2) ω C rank hr r).trans_eq ?_
  have hcut (e : PhysicalBond d) (he : e ∈ internalBonds sites) : z.2 e = V.cut e :=
    (extendCutFootprint_agrees (internalBonds sites) z.2 he).symm
  have hη (y : Site d) (hy : y ∈ sites) : ω y = η y := by
    simp [ω,η,w,restrictMarkedFluxSample,profileEnvironment,extendSample,hy]
  have hm := footprint_sum_jumpMoment_of_same_sites (CutVolume.mk sites z.2) V rfl
    hcut ω η hη C r
  change _ = (∑ e : V.Jump η C, ((V.jumpSiteDiameter η C e + 1 : ℕ) : ℝ)^r) / sites.card
  exact congrArg (fun v : ℝ => v / (sites.card : ℝ)) hm


/-- The unsigned population of the finite full-box witness costs at
most twice its oriented moment bound. -/
theorem fluxProfileUnsignedMoment_integral_le
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (r : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (n : ℕ) (rate : I),
      FullBoxWitnessBound (fluxBoxAnchor B b n : Site d) B b n p L K M h (ENNReal.ofReal (Real.exp (-κ))) →
      (∫ z, fluxProfileUnsignedMoment (B := B) (b := b) n L K M h r z
        ∂markedFiniteLaw (fluxBoxSites (d := d) B b n) p rate) ≤ R * (fluxBoxSites (d := d) B b n).card := by
  obtain ⟨R,hR⟩ := markedFiniteLaw_fullBox_jumpMoment_of_uncut_witness p hp hB hb hd transverse offAxis
    L K M N hbudget h c κ hc hκ hsmall hcost r
  refine ⟨2 * max R 0,by positivity,?_⟩
  intro n rate hw
  let sites := fluxBoxSites (d := d) B b n
  let μ := markedFiniteLaw sites p rate
  let V (z : MarkedSample sites × CutSample sites) := sampleVolume sites z.2
  let ω (z : MarkedSample sites × CutSample sites) := profileEnvironment sites z.1
  let C := fluxProfileCore (d := d) B b n L K M h (NeZero.pos b)
  let O (z : MarkedSample sites × CutSample sites) : (V z).Orientation (ω z) (C z) :=
    (V z).orientationFromSigns (ω z) (C z) ((V z).pathSignsOfHalfSigns (ω z)
      ((V z).markedProfileReferenceSigns z.1))
  let Q (z : MarkedSample sites × CutSample sites) := complementPhysicalOrientation (O z)
  let w (z : MarkedSample sites × CutSample sites) (e : (V z).Jump (ω z) (C z)) : ℝ :=
    (( (V z).jumpSiteDiameter (ω z) (C z) e + 1 : ℕ) : ℝ)^r
  let F (z : MarkedSample sites × CutSample sites) := ∑ e : (V z).Arrow (ω z) (C z) (O z), w z e.val
  let G (z : MarkedSample sites × CutSample sites) := ∑ e : (V z).Arrow (ω z) (C z) (Q z), w z e.val
  letI : IsFiniteMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  have hF : (∫ z, F z ∂μ) ≤ R * sites.card := hR (fluxBoxAnchor B b n) n rate hw O
  have hG : (∫ z, G z ∂μ) ≤ R * sites.card := hR (fluxBoxAnchor B b n) n rate hw Q
  have hf : Integrable F μ := (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  have hg : Integrable G μ := (SimpleFunc.ofFinite G).integrable_of_isFiniteMeasure
  have he (z : MarkedSample sites × CutSample sites) :
      fluxProfileUnsignedMoment (B := B) (b := b) n L K M h r z = F z + G z :=
    sum_originalJumps_eq_orientations (O z) (w z)
  simp_rw [he]
  rw [integral_add hf hg]
  have hmax := mul_le_mul_of_nonneg_right (le_max_left R 0) (Nat.cast_nonneg sites.card)
  linarith


/-- Transfer a finite full-box moment bound to the exact annealed
normalized physical departure quantity. -/
theorem rootedFluxSlotMoment_lintegral_le_of_profile_bound
    (n L K M : ℕ) (h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : PhysicalDart d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) (R : ℝ)
    (hR : (∫ z, fluxProfileUnsignedMoment (B := B) (b := b) n L K M h r z
        ∂markedFiniteLaw (fluxBoxSites (d := d) B b n) p rate) ≤ R * (fluxBoxSites (d := d) B b n).card) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) (b := b)
      L M K h rank hr n a i r z) ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal (((B : ℝ)^d * 2^r) * R) := by
  let sites := fluxBoxSites (d := d) B b n
  let μ := markedFiniteLaw sites p rate
  let A : ℝ := (B : ℝ)^d * 2^r
  let D := fluxProfileUnsignedMoment (d := d) (B := B) (b := b) n L K M h r
  let F (w : MarkedSample sites × CutSample sites) := A * (D w / sites.card)
  have hmap := restrictMarkedFluxSample_preserves sites p rate
  have hm : Measurable (fun w => ENNReal.ofReal (F w)) := (measurable_of_countable F).ennreal_ofReal
  have hbound (z : MarkedCutSample d) :
      A * ambientFluxPopulationMoment (B := B) (b := b) L M K h rank hr n r z ≤
        F (restrictMarkedFluxSample sites z) :=
    mul_le_mul_of_nonneg_left
      (ambientFluxPopulationMoment_le_profile (B := B) (b := b) n L K M h rank hr r z) (by unfold A; positivity)
  have hpos : 0 < (sites.card : ℝ) := by
    rw [show sites = cube d (B*b^n) from (cube_eq_fluxBoxSites B b n).symm,card_cube]
    exact_mod_cast pow_pos (Nat.mul_pos (NeZero.pos B) (pow_pos (NeZero.pos b) n)) d
  letI : IsFiniteMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  have hi : Integrable F μ := (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  have hn (w : MarkedSample sites × CutSample sites) : 0 ≤ F w := by
    unfold F A D fluxProfileUnsignedMoment
    positivity
  refine (rootedFluxSlotMoment_lintegral_le_population_of_measurable (B := B) (b := b)
    L M K h rank hr n a i r p rate (measurable_rootedFiniteFluxSlotMoment L M K h rank hr n a i r)).trans ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (restrictMarkedFluxSample sites z)) ∂markedCutSampleLaw d p rate :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hbound z)
    _ = ∫⁻ w, ENNReal.ofReal (F w) ∂μ := hmap.lintegral_comp hm
    _ = ENNReal.ofReal (∫ w, F w ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold F
      rw [integral_const_mul,integral_div]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr hR) (by unfold A; positivity)

theorem rootedCoreFluxSlotMoment_lintegral_le_of_profile_bound
    (n L K M : ℕ) (h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (r : ℕ) (p : ℝ) (rate : I) (R : ℝ)
    (hR : (∫ z, fluxProfileUnsignedMoment (B := B) (b := b) n L K M h r z
        ∂markedFiniteLaw (fluxBoxSites (d := d) B b n) p rate) ≤ R * (fluxBoxSites (d := d) B b n).card) :
    (∫⁻ z, ENNReal.ofReal (rootedFiniteFluxSlotMoment (B := B) (b := b)
      L M K h rank hr n (.inl a) i r z) ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal (((B : ℝ)^d * 2^r) * R) :=
  rootedFluxSlotMoment_lintegral_le_of_profile_bound (B := B) (b := b) n L K M h rank hr (.inl a) i r p rate R hR

end SourceBox

end LorentzMirror.Homogenization
