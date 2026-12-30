import LorentzMirror.Escape.Retention.ActualWitnessEventRates
import LorentzMirror.Escape.Retention.OriginalLawWitnessUnion

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory LorentzMirror.Moments LorentzMirror.Moments.CutVolume ClippedUnionExterior
open scoped Classical ENNReal Topology

variable {n : ℕ}

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

noncomputable def localWitnessFraction (d : ℕ) : ℝ := (4*(3:ℝ)^d)⁻¹
noncomputable def defectWitnessFraction (d : ℕ) (κ : ℝ) : ℝ := κ/(2*(d:ℝ)*(3:ℝ)^(d-1))

/-- Eligibility for a fixed subfamily is a deterministic condition.
When it fails the corresponding term in the witness union is empty. -/
noncomputable def LocalWitnessFamily (p c : ℝ) (V : CutVolume (n+3)) (origin : Site (n+3))
    (s : ℕ) (S : Finset (Site (n+3))) (plane : S → WitnessPlaneSpec n (box p)) (tag : Fin 3) :
    Set (Site (n+3) → Bool × Matching (n+3)) :=
  if hc : ∀ j : S, cellSites (witnessCellCorner origin (box p) j.val) (box p) ⊆ V.sites then
    if Pairwise (fun i j : S => Disjoint (witnessOriginalTriple origin (box p) i.val)
        (witnessOriginalTriple origin (box p) j.val)) ∧ localWitnessFraction (n+3)*s ≤ (S.card:ℝ)
    then ⋂ j : S, witnessLocalEvent p c V origin j.val (hc j) (plane j) tag
    else ∅
  else ∅

/-- A fixed selected family of physical box/plane choices on which
the retained arms and simultaneous clipped defect are witnessed. -/
noncomputable def DefectWitnessFamily (p κ : ℝ) (lo origin : Site (n+3)) (ambientWidth s : ℕ)
    (S : Finset (Site (n+3))) (plane : S → WitnessPlaneSpec n (box p)) :
    Set (Site (n+3) → Bool × Matching (n+3)) :=
  let B := box p
  let ambient := cellSites lo ambientWidth
  let lower (j : S) := clippedTripleLower lo origin B j.val
  let width (j : S) := clippedTripleWidth lo origin ambientWidth B j.val
  let positive (_ : S) (_ : Fin (n+3)) := true
  if hc : ∀ j : S, cellSites (witnessCellCorner origin B j.val) B ⊆ ambient then
    if hd : Pairwise (fun i j : S => Disjoint (clippedTripleCell ambient origin B i.val)
      (clippedTripleCell ambient origin B j.val)) then
      if hs : S.Nonempty ∧ defectWitnessFraction (n+3) κ*s/(p*(B:ℝ)) ≤ (S.card:ℝ) then
        letI : Nonempty ↥S := ⟨⟨hs.1.choose,hs.1.choose_spec⟩⟩
        let hg := triple_batchPhysical_injective lo origin ambientWidth B Subtype.val hd
        {η | let ω := fun x => (η x).2
             let report := fromPhysicalExterior (width := width) lower positive ω (ambient : Set _) hg
             ∃ geom : report.BatchGeometry (n+1) p (κ/(2*((n+3:ℕ):ℝ))),
               geom.start = clippedWitnessStart lo origin ambientWidth Subtype.val p
                 (fun j : S => (plane j).row) (fun j => (plane j).axis) (fun j => (plane j).property) hc ∧
               report.allBatchDefects geom (p^(1/5:ℝ)) ω}
      else ∅
    else ∅
  else ∅

theorem mem_DefectWitnessFamily_of_geom {p κ : ℝ} {lo origin : Site (n+3)} {ambientWidth s : ℕ}
    {S : Finset (Site (n+3))} {plane : S → WitnessPlaneSpec n (box p)}
    {η : Site (n+3) → Bool × Matching (n+3)}
    (hne : S.Nonempty) (hcard : defectWitnessFraction (n+3) κ*s/(p*(box p:ℝ)) ≤ (S.card:ℝ))
    (hc : ∀ j : S, cellSites (witnessCellCorner origin (box p) j.val) (box p) ⊆ cellSites lo ambientWidth)
    (hd : Pairwise fun i j : S => Disjoint (clippedTripleCell (cellSites lo ambientWidth) origin (box p) i.val)
      (clippedTripleCell (cellSites lo ambientWidth) origin (box p) j.val))
    (hgeom :
      letI : Nonempty ↥S := ⟨⟨hne.choose,hne.choose_spec⟩⟩
      let ω := fun x => (η x).2
      let report := fromPhysicalExterior
        (fun j : S => clippedTripleLower lo origin (box p) j.val) (fun (_ : S) (_ : Fin (n+3)) => true)
        ω (cellSites lo ambientWidth : Set (Site (n+3)))
        (triple_batchPhysical_injective lo origin ambientWidth (box p) Subtype.val hd)
      ∃ geom : report.BatchGeometry (n+1) p (κ/(2*((n+3:ℕ):ℝ))),
        geom.start = clippedWitnessStart lo origin ambientWidth Subtype.val p (fun j => (plane j).row)
          (fun j => (plane j).axis) (fun j => (plane j).property) hc ∧
        report.allBatchDefects geom (p^(1/5:ℝ)) ω) :
    η ∈ DefectWitnessFamily p κ lo origin ambientWidth s S plane := by
  classical
  simp only [DefectWitnessFamily,dite_eq_left hc,dite_eq_left hd,dite_eq_left (And.intro hne hcard),
    Set.mem_setOf_eq]
  exact hgeom

/-- The exact finite union of possible local and clipped-defect
certificates for the given physical ambient box and highest bad tile. -/
noncomputable def originalWitnessCertificates (p c κ : ℝ) (b h : ℕ) (x lo origin : Site (n+3))
    (ambientWidth : ℕ) : Set (Site (n+3) → Bool × Matching (n+3)) :=
  let V : CutVolume (n+3) := ⟨cellSites lo ambientWidth,fun _ => false⟩
  (⋃ w : BadWitnessCode b (n+3) h, ⋃ tag : Fin 3, ⋃ S : (w.leaves h x).powerset,
      ⋃ plane : w.leaves h x → WitnessPlaneSpec n (box p),
        LocalWitnessFamily p c V origin (2^h) S.val
          (fun j => plane ⟨j.val,Finset.mem_powerset.mp S.property j.property⟩) tag) ∪
  (⋃ w : BadWitnessCode b (n+3) h, ⋃ S : (w.leaves h x).powerset,
      ⋃ plane : w.leaves h x → WitnessPlaneSpec n (box p),
        DefectWitnessFamily p κ lo origin ambientWidth (2^h) S.val
          (fun j => plane ⟨j.val,Finset.mem_powerset.mp S.property j.property⟩))

theorem mem_originalWitnessCertificates_of_local {p c κ : ℝ} {b h : ℕ}
    {x lo origin : Site (n+3)} {ambientWidth : ℕ} {η : Site (n+3) → Bool × Matching (n+3)}
    (w : BadWitnessCode b (n+3) h) (S : Finset (Site (n+3))) (hS : S ⊆ w.leaves h x)
    (plane : S → WitnessPlaneSpec n (box p)) (tag : Fin 3)
    (hloc : η ∈ LocalWitnessFamily p c ⟨cellSites lo ambientWidth,fun _ => false⟩ origin (2^h) S plane tag) :
    η ∈ originalWitnessCertificates p c κ b h x lo origin ambientWidth := by
  classical
  let Q : (w.leaves h x).powerset := ⟨S,Finset.mem_powerset.mpr hS⟩
  let extend (y : w.leaves h x) : WitnessPlaneSpec n (box p) :=
    if hy : y.val ∈ S then plane ⟨y.val,hy⟩ else Classical.choice inferInstance
  have he : (fun j : Q.val => extend ⟨j.val,hS j.property⟩) = plane := by
    funext j
    exact dite_eq_left j.property
  left
  simp only [Set.mem_iUnion]
  refine ⟨w,tag,Q,extend,?_⟩
  simpa only [he] using hloc

theorem mem_originalWitnessCertificates_of_defect {p c κ : ℝ} {b h : ℕ}
    {x lo origin : Site (n+3)} {ambientWidth : ℕ} {η : Site (n+3) → Bool × Matching (n+3)}
    (w : BadWitnessCode b (n+3) h) (S : Finset (Site (n+3))) (hS : S ⊆ w.leaves h x)
    (plane : S → WitnessPlaneSpec n (box p))
    (hdef : η ∈ DefectWitnessFamily p κ lo origin ambientWidth (2^h) S plane) :
    η ∈ originalWitnessCertificates p c κ b h x lo origin ambientWidth := by
  classical
  let Q : (w.leaves h x).powerset := ⟨S,Finset.mem_powerset.mpr hS⟩
  let extend (y : w.leaves h x) : WitnessPlaneSpec n (box p) :=
    if hy : y.val ∈ S then plane ⟨y.val,hy⟩ else Classical.choice inferInstance
  have he : (fun j : Q.val => extend ⟨j.val,hS j.property⟩) = plane := by
    funext j
    exact dite_eq_left j.property
  right
  simp only [Set.mem_iUnion]
  refine ⟨w,Q,extend,?_⟩
  simpa only [he] using hdef

theorem LocalWitnessFamily_transfer {p c : ℝ} {V : CutVolume (n+3)} {origin : Site (n+3)}
    {s : ℕ} {S : Finset (Site (n+3))} {plane : S → WitnessPlaneSpec n (box p)} {tag : Fin 3}
    {η ξ : Site (n+3) → Bool × Matching (n+3)} (he : ∀ y ∈ V.sites, η y = ξ y)
    (hflag : ∀ y, (η y).1 = true → (ξ y).1 = true) :
    η ∈ LocalWitnessFamily p c V origin s S plane tag →
      ξ ∈ LocalWitnessFamily p c V origin s S plane tag := by
  classical
  unfold LocalWitnessFamily
  split
  · rename_i hc
    split
    · intro hη
      apply Set.mem_iInter.mpr
      intro j
      have h := Set.mem_iInter.mp hη j
      by_cases htag : tag = 0
      · simp only [witnessLocalEvent,htag,if_pos rfl] at h ⊢
        apply (physicalFirstLocalFailure_congr V.sites origin j.val p (hc j) ?_).mp h
        intro y hy
        exact congrArg Prod.fst (he y (Finset.mem_inter.mp hy).2)
      · by_cases htag' : tag = 1
        · simp only [witnessLocalEvent,htag,htag',ite_false,ite_true,witnessSpacingEvent] at h ⊢
          exact fullPlaneSpacingFailure_mono_flags _ _ _ _ hflag h
        · simp only [witnessLocalEvent,htag,htag',ite_false,Set.mem_setOf_eq] at h ⊢
          have hmatching : V.actualCompleteLines (witnessCellCorner origin (box p) j.val) (hc j)
              (fun y => (η y).2) =
              V.actualCompleteLines (witnessCellCorner origin (box p) j.val) (hc j) (fun y => (ξ y).2) :=
            completeLines_congr_in_volume V _ _ _ _ fun y hy => congrArg Prod.snd (he y hy)
          have he' := (markedExpansionException_congr_flags p c V _ (hc j) (fun y => (η y).2)
            (V.sites.restrict η) (V.sites.restrict ξ)
            (fun y _ hy => congrArg Prod.fst (he y hy))).mp h
          simpa only [markedExpansionException,hmatching] using he'
    · simp
  · simp

theorem DefectWitnessFamily_congr {p κ : ℝ} {lo origin : Site (n+3)} {ambientWidth s : ℕ}
    {S : Finset (Site (n+3))} {plane : S → WitnessPlaneSpec n (box p)}
    {η ξ : Site (n+3) → Bool × Matching (n+3)}
    (he : ∀ y ∈ cellSites lo ambientWidth, (η y).2 = (ξ y).2) :
    η ∈ DefectWitnessFamily p κ lo origin ambientWidth s S plane ↔
      ξ ∈ DefectWitnessFamily p κ lo origin ambientWidth s S plane := by
  classical
  simp only [DefectWitnessFamily]
  split
  · rename_i hc
    split
    · rename_i hd
      split
      · rename_i hsize
        letI : Nonempty ↥S := ⟨⟨hsize.1.choose,hsize.1.choose_spec⟩⟩
        simpa only [Set.mem_setOf_eq] using armedWitnessDefect_congr_in_ambient lo origin ambientWidth
          (fun j : S => j.val) p (κ := κ/(2*((n+3:ℕ):ℝ)))
          (fun j => (plane j).row) (fun j => (plane j).axis) (fun j => (plane j).property) hc
          (triple_batchPhysical_injective lo origin ambientWidth (box p) Subtype.val hd)
          (fun y => (η y).2) (fun y => (ξ y).2) he
      · simp
    · simp
  · simp

theorem originalWitnessCertificates_transfer {p c κ : ℝ} {b h : ℕ} {x lo origin : Site (n+3)}
    {ambientWidth : ℕ} {η ξ : Site (n+3) → Bool × Matching (n+3)}
    (he : ∀ y ∈ cellSites lo ambientWidth, η y = ξ y)
    (hflags : ∀ y, (η y).1 = true → (ξ y).1 = true) :
    η ∈ originalWitnessCertificates p c κ b h x lo origin ambientWidth →
      ξ ∈ originalWitnessCertificates p c κ b h x lo origin ambientWidth := by
  classical
  simp only [originalWitnessCertificates,Set.mem_union,Set.mem_iUnion]
  rintro (⟨w,tag,S,plane,h⟩ | ⟨w,S,plane,h⟩)
  · exact Or.inl ⟨w,tag,S,plane,LocalWitnessFamily_transfer he hflags h⟩
  · exact Or.inr ⟨w,S,plane,(DefectWitnessFamily_congr (fun y hy => congrArg Prod.snd (he y hy))).mp h⟩

/-- Marked mass of the genuine physical certificate union, uniformly
in the two ambient positions, ambient side and witness height. -/
theorem measure_originalWitnessCertificates_eventually (n b rate : ℕ) (hb : 3 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ h x lo origin ambientWidth,
        markedEnvironmentLaw (n+3) p (originalWitnessCertificates p c κ b h x lo origin ambientWidth) ≤
          ENNReal.ofReal (p^(rate*2^h)) := by
  obtain ⟨c,localRate,hc,hlocalRate,hlocal⟩ := measure_witnessLocalBatches_eventually n
  refine ⟨c,hc,?_⟩
  intro κ hκ
  have hκ' : 0 < κ/(2*(n+3:ℕ)) := by positivity
  have hδ : 0 < localWitnessFraction (n+3) := by unfold localWitnessFraction; positivity
  have hδ' : 0 < defectWitnessFraction (n+3) κ := by unfold defectWitnessFraction; positivity
  let C : ℝ := ((n+3:ℕ):ℝ)^2
  have hC : 1 ≤ C := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n+3 by omega))
  filter_upwards [self_mem_nhdsWithin,hlocal,measure_witnessDefects_eventually n hκ',
    originalLaw_witnessPlaneUnion_eventually b (n+3) (n+2) rate hb hC (mul_pos hlocalRate hδ) hδ']
    with p hp hl hd hunion h x lo origin ambientWidth
  change 0 < p at hp
  let V : CutVolume (n+3) := ⟨cellSites lo ambientWidth,fun _ => false⟩
  unfold originalWitnessCertificates
  apply hunion h x (WitnessPlaneSpec n (box p)) WitnessPlaneSpec.card_le
  · intro w tag S plane
    classical
    unfold LocalWitnessFamily
    split
    · rename_i hcell
      split
      · rename_i hcases
        have hh := hl V origin (fun j : S.val => j.val) hcell hcases.1
          (fun j => plane ⟨j.val,Finset.mem_powerset.mp S.property j.property⟩) tag
        refine hh.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        rw [Fintype.card_coe]
        have he := mul_le_mul_of_nonneg_right hcases.2 (show 0 ≤ localRate*p*(box p:ℝ) by positivity)
        convert neg_le_neg he using 1 <;> push_cast <;> ring
      · simp
    · simp
  · intro w S plane
    classical
    simp only [DefectWitnessFamily]
    split
    · rename_i hcell
      split
      · rename_i hdis
        split
        · rename_i hcount
          letI : Nonempty ↥S.val := ⟨⟨hcount.1.choose,hcount.1.choose_spec⟩⟩
          have hh := hd lo origin ambientWidth (fun j : S.val => j.val)
            (fun j => (plane ⟨j.val,Finset.mem_powerset.mp S.property j.property⟩).row)
            (fun j => (plane ⟨j.val,Finset.mem_powerset.mp S.property j.property⟩).axis)
            (fun j => (plane ⟨j.val,Finset.mem_powerset.mp S.property j.property⟩).property)
            hcell (triple_batchPhysical_injective lo origin ambientWidth (box p) Subtype.val hdis)
          refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
          have he : Real.exp (-(Fintype.card ↥S.val:ℝ)*logDensity p^8) ≤
              Real.exp (-defectWitnessFraction (n+3) κ*((2^h:ℕ):ℝ)*logDensity p^8/(p*(box p:ℝ))) := by
            apply Real.exp_le_exp.mpr
            rw [Fintype.card_coe]
            have hf := mul_le_mul_of_nonneg_right hcount.2 (pow_nonneg (by positivity : 0 ≤ logDensity p ^ 2) 4)
            rw [← pow_mul] at hf
            norm_num at hf
            push_cast at hf ⊢
            convert neg_le_neg hf using 1 <;> ring
          push_cast at he
          exact he.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num))
        · simp
      · simp
    · simp

end LorentzMirror.Retention.ClippedProbeScale
