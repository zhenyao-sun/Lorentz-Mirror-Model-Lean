import LorentzMirror.Affine.FirstReturnLabels
import LorentzMirror.Affine.PhysicalFaceCount

namespace LorentzMirror.Affine.Raw

open Moments Retention
open scoped Classical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
    (core : Finset (Site d)) (flags : V.sites → Bool)
    (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
    (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "C" => V.exposureCompression ω s core flags hblank
local notation "O" => V.orientationFromSigns ω core s
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore

/-- The two ends of each labelled jump are indexed by its fair compressed
arrow and a Boolean. The index retains both incidences if both are selected. -/
noncomputable def directedJumpEnds : (C).Label × Bool ≃ V.Jump ω core := by
  let forward (e : (C).Label × Bool) :=
    if e.2 then ((J) e.1).val else V.reverseJump ω core (((J) e.1).val)
  have hf (e : (C).Label × Bool) : (O).forward (forward e) = e.2 := by
    rcases e with ⟨e,b⟩
    cases b
    · simpa [forward, (O).reverse_forward] using (show (O).forward ((J) e).val = true from ((J) e).property)
    · exact ((J) e).property
  apply Equiv.ofBijective forward
  constructor
  · rintro ⟨e,b⟩ ⟨f,c⟩ h
    have hbc : b = c := (hf ⟨e,b⟩).symm.trans ((congrArg (O).forward h).trans (hf ⟨f,c⟩))
    subst c
    have h' : ((J) e).val = ((J) f).val := by
      cases b
      · exact (Function.Involutive.injective (V.reverseJump_reverseJump ω core)) h
      · exact h
    exact Prod.ext ((J).injective (Subtype.ext h')) rfl
  · intro j
    by_cases hj : (O).forward j = true
    · refine ⟨⟨(J).symm ⟨j,hj⟩,true⟩, ?_⟩
      simp [forward]
    · have hr : (O).forward (V.reverseJump ω core j) = true := by
        rw [(O).reverse_forward, Bool.eq_false_iff.mpr hj]
        rfl
      refine ⟨⟨(J).symm ⟨V.reverseJump ω core j,hr⟩,false⟩, ?_⟩
      simp [forward]

theorem fullPathLabel_reverse (j : V.Jump ω core) :
    Affine.CutVolume.fullPathLabel V ω core (V.reverseJump ω core j) =
      Affine.CutVolume.fullPathLabel V ω core j :=
  (activePathLabel_of_entry_reverse (V.pathEntry_reverseJump ω core j)).symm

theorem directedJumpEnds_path (e : (C).Label) (b : Bool) :
    Affine.CutVolume.fullPathLabel V ω core (directedJumpEnds V ω s core flags hblank hcore (e,b)) =
      Affine.CutVolume.fullPathLabel V ω core ((J) e).val := by
  cases b
  · exact fullPathLabel_reverse V ω core ((J) e).val
  · rfl

/-- A physical continuation at a retained site preserves the full path
label of the compressed arrows. The exposed endpoint of the first arrow
is its exact opposite dart, whose unoriented path agrees with its start. -/
theorem compressed_same_path_of_physical_successor (e f : (C).Label)
    (h : V.Joined ω (V.reverseJump ω core ((J) e).val).val.val (((J) f).val.val.val)) :
    Affine.CutVolume.fullPathLabel V ω core ((J) e).val =
      Affine.CutVolume.fullPathLabel V ω core ((J) f).val := by
  rw [← fullPathLabel_reverse V ω core ((J) e).val]
  exact activePathLabel_joined h

/-- Count the selected endpoints over a single compressed label. This is
zero, one, or two, even for a loop or coincident physical midpoint. -/
noncomputable def selectedEndMultiplicity (region : Finset (Site d)) (e : (C).Label) : ℕ := by
  classical
  exact ((Finset.univ : Finset Bool).filter fun b =>
    directedJumpEnds V ω s core flags hblank hcore (e,b) ∈ selectedFaceJumps region).card

theorem selectedEndMultiplicity_le_two (region : Finset (Site d)) (e : (C).Label) :
    selectedEndMultiplicity V ω s core flags hblank hcore region e ≤ 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans (by decide)

private theorem selectedFaceJumps_iff_tail_site (region : Finset (Site d)) (j : V.Jump ω core) :
    j ∈ selectedFaceJumps region ↔
      ∃ x ∈ region, V.vertexSite (V.tail ω core j) = some x := by
  classical
  simp only [selectedFaceJumps, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hj : j.val.val with
  | inl x =>
    change (∃ y, Sum.inl x = Sum.inl y ∧ y.1.val ∈ region) ↔ _
    constructor
    · rintro ⟨y, hy, hr⟩
      cases Sum.inl.inj hy
      exact ⟨x.1.val, hr, by simp [CutVolume.tail, CutVolume.endpoint, CutVolume.vertexSite, hj]⟩
    · rintro ⟨y, hy, he⟩
      have hxy : x.1.val = y := by
        simpa [CutVolume.tail, CutVolume.endpoint, CutVolume.vertexSite, hj] using he
      exact ⟨x,rfl,hxy.symm ▸ hy⟩
  | inr t => simp [CutVolume.tail, CutVolume.endpoint, CutVolume.vertexSite, hj]

/-- The selected weight depends only on the two reported incidences.
A site in the region contributes once at each physical end, including
twice for a loop, and a cut terminal contributes zero. -/
theorem selectedEndMultiplicity_eq_incidence (region : Finset (Site d)) (e : (C).Label) :
    selectedEndMultiplicity V ω s core flags hblank hcore region e =
      (if ∃ x ∈ region, (C).graph.tail e = some x then 1 else 0) +
        (if ∃ x ∈ region, (C).graph.head e = some x then 1 else 0) := by
  classical
  let ask (b : Bool) := directedJumpEnds V ω s core flags hblank hcore (e,b) ∈ selectedFaceJumps region
  have ht : ask true ↔ ∃ x ∈ region, (C).graph.tail e = some x := by
    change ((J) e).val ∈ selectedFaceJumps region ↔ _
    rw [selectedFaceJumps_iff_tail_site V ω core region, V.exposureJumpLabel_tail_site]
  have hh : ask false ↔ ∃ x ∈ region, (C).graph.head e = some x := by
    change V.reverseJump ω core ((J) e).val ∈ selectedFaceJumps region ↔ _
    rw [selectedFaceJumps_iff_tail_site V ω core region]
    change (∃ x ∈ region, V.vertexSite (V.head ω core ((J) e).val) = some x) ↔ _
    rw [V.exposureJumpLabel_head_site]
  change ((Finset.univ : Finset Bool).filter ask).card = _
  simp only [← ht, ← hh]
  have hf : ((Finset.univ : Finset Bool).filter ask) =
      (if ask true then {true} else ∅) ∪ (if ask false then {false} else ∅) := by
    ext b
    cases b <;> by_cases htr : ask true <;> by_cases hfl : ask false <;> simp [htr,hfl]
  rw [hf]
  by_cases htr : ask true <;> by_cases hfl : ask false <;> simp [htr,hfl]


/-- Exact same-path count in the fair compressed labels. It gives each
label the number of selected physical endpoint incidences. Ordered pairs
and the diagonal are preserved by the relabelling. -/
theorem selectedSamePathPairs_card_grouped (region : Finset (Site d)) :
    letI := Fintype.ofFinite (C).Label
    let path (e : (C).Label) := Affine.CutVolume.fullPathLabel V ω core ((J) e).val
    let w := selectedEndMultiplicity V ω s core flags hblank hcore region
    (selectedSamePathPairs V ω core region).card =
      ∑ ef : (C).Label × (C).Label, if path ef.1 = path ef.2 then w ef.1 * w ef.2 else 0 := by
  classical
  letI := Fintype.ofFinite (C).Label
  let E := directedJumpEnds V ω s core flags hblank hcore
  let selected := selectedFaceJumps (V := V) (ω := ω) (core := core) region
  let pair := selectedSamePathPairs V ω core region
  let label (x : ↥selected) := (E.symm x.val).1
  let path (e : (C).Label) := Affine.CutVolume.fullPathLabel V ω core ((J) e).val
  let group (xy : ↥selected × ↥selected) := (label xy.1,label xy.2)
  let ends (e : (C).Label) := (Finset.univ : Finset Bool).filter (fun b => E (e,b) ∈ selected)
  have hp (x : ↥selected) : Affine.CutVolume.fullPathLabel V ω core x.val = path (label x) := by
    have h := directedJumpEnds_path V ω s core flags hblank hcore (E.symm x.val).1 (E.symm x.val).2
    change Affine.CutVolume.fullPathLabel V ω core (E (E.symm x.val)) = _ at h
    simpa using h
  have hf : pair.card = ∑ ef : (C).Label × (C).Label, (pair.filter fun xy => group xy = ef).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hf]
  apply Finset.sum_congr rfl
  rintro ⟨e,f⟩ -
  by_cases he : path e = path f
  · rw [ite_eq_left he]
    change (pair.filter fun xy => group xy = (e,f)).card = (ends e).card * (ends f).card
    rw [← Finset.card_product]
    refine Finset.card_bij (fun xy _ => ((E.symm xy.1.val).2,(E.symm xy.2.val).2))
      ?_ ?_ ?_
    · intro xy hx
      have hd := (Finset.mem_filter.mp hx).2
      have h₁ : label xy.1 = e := congrArg Prod.fst hd
      have h₂ : label xy.2 = f := congrArg Prod.snd hd
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← h₁]; exact (E.apply_symm_apply xy.1.val).symm ▸ xy.1.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← h₂]; exact (E.apply_symm_apply xy.2.val).symm ▸ xy.2.property⟩⟩
    · intro xy hx uv hu hb
      have hx' := (Finset.mem_filter.mp hx).2
      have hu' := (Finset.mem_filter.mp hu).2
      have hg := hx'.trans hu'.symm
      have he₁ : label xy.1 = label uv.1 := congrArg (fun z : (C).Label × (C).Label => z.1) hg
      have he₂ : label xy.2 = label uv.2 := congrArg (fun z : (C).Label × (C).Label => z.2) hg
      have hb₁ : (E.symm xy.1.val).2 = (E.symm uv.1.val).2 := congrArg (fun z : Bool × Bool => z.1) hb
      have hb₂ : (E.symm xy.2.val).2 = (E.symm uv.2.val).2 := congrArg (fun z : Bool × Bool => z.2) hb
      exact Prod.ext
        (Subtype.ext (E.symm.injective (Prod.ext he₁ hb₁)))
        (Subtype.ext (E.symm.injective (Prod.ext he₂ hb₂)))
    · rintro ⟨b,c⟩ hbc
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
      let x : ↥selected := ⟨E (e,b),(Finset.mem_filter.mp hb).2⟩
      let y : ↥selected := ⟨E (f,c),(Finset.mem_filter.mp hc).2⟩
      have hx : E.symm x.val = (e,b) := E.symm_apply_apply _
      have hy : E.symm y.val = (f,c) := E.symm_apply_apply _
      have hx₁ : label x = e := congrArg Prod.fst hx
      have hy₁ : label y = f := congrArg Prod.fst hy
      have hx₂ : (E.symm x.val).2 = b := congrArg Prod.snd hx
      have hy₂ : (E.symm y.val).2 = c := congrArg Prod.snd hy
      have hl : group (x,y) = (e,f) := Prod.ext hx₁ hy₁
      refine ⟨(x,y), Finset.mem_filter.mpr ⟨?_, hl⟩, Prod.ext hx₂ hy₂⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩, ?_⟩
      exact (hp x).trans ((congrArg path hx₁).trans
        (he.trans ((congrArg path hy₁).symm.trans (hp y).symm)))
  · rw [ite_eq_right he, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro xy hx
    obtain ⟨hxy,hgroup⟩ := Finset.mem_filter.mp hx
    have hsame := (Finset.mem_filter.mp hxy).2
    apply he
    have h₁ : label xy.1 = e := congrArg Prod.fst hgroup
    have h₂ : label xy.2 = f := congrArg Prod.snd hgroup
    rw [← h₁, ← h₂, ← hp xy.1, ← hp xy.2]
    exact hsame

/-- Express the selected ordered pairs as the squared physical path
masses of the compressed labels. -/
theorem selectedSamePathPairs_card_sq_mass (region : Finset (Site d)) :
    letI := Fintype.ofFinite (C).Label
    letI := Fintype.ofFinite (V.PathRepresentative ω)
    let path (e : (C).Label) := Affine.CutVolume.fullPathLabel V ω core ((J) e).val
    let w := selectedEndMultiplicity V ω s core flags hblank hcore region
    (selectedSamePathPairs V ω core region).card =
      ∑ z : V.PathRepresentative ω, (∑ e : (C).Label, if path e = z then w e else 0)^2 := by
  classical
  letI := Fintype.ofFinite (C).Label
  letI := Fintype.ofFinite (V.PathRepresentative ω)
  let path (e : (C).Label) := Affine.CutVolume.fullPathLabel V ω core ((J) e).val
  let w := selectedEndMultiplicity V ω s core flags hblank hcore region
  rw [selectedSamePathPairs_card_grouped V ω s core flags hblank hcore region]
  change (∑ ef : (C).Label × (C).Label, if path ef.1 = path ef.2 then w ef.1 * w ef.2 else 0) = _
  simp only [Fintype.sum_prod_type, pow_two, Finset.sum_mul_sum]
  let term (e f : (C).Label) (z : V.PathRepresentative ω) :=
    (if path e = z then w e else 0) * (if path f = z then w f else 0)
  change (∑ e, ∑ f, if path e = path f then w e * w f else 0) =
    ∑ z, ∑ e, ∑ f, term e f z
  calc
    _ = ∑ e, ∑ f, ∑ z, term e f z := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      simp only [term, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases he : path e = path f
      · simp [he]
      · simp [he, Ne.symm he]
    _ = ∑ e, ∑ z, ∑ f, term e f z := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The actual normalized face count is bounded by the exact squared
compressed-label masses with both endpoint incidences counted. -/
theorem normalized_physicalCrossPairs_le_labelMass {R : Type*} [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Function.Injective (fun r => (root r).bond))
    (field : Site d → Bool) (region : Finset (Site d)) (K : ℕ) :
    letI := Fintype.ofFinite (C).Label
    letI := Fintype.ofFinite (V.PathRepresentative ω)
    let path (e : (C).Label) := Affine.CutVolume.fullPathLabel V ω core ((J) e).val
    let w := selectedEndMultiplicity V ω s core flags hblank hcore region
    ((physicalCrossPairs (ω := ω) (core := core) root field region K).card : ℝ) /
        (Fintype.card R : ℝ)^2 ≤
      (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 *
        ((↑(∑ z : V.PathRepresentative ω,
          (∑ e : (C).Label, if path e = z then w e else 0)^2) : ℝ) / (Fintype.card R : ℝ)^2) := by
  have h := normalized_physicalCrossPairs (ω := ω) (core := core) root hinj field region K
  rw [selectedSamePathPairs_card_sq_mass V ω s core flags hblank hcore region] at h
  exact h

/-- Sum the pointwise face charge over a finite set of physical outcomes,
with their nonnegative atom masses. Core, marks, selected labels and
the sampled roots may all depend on the outcome. -/
theorem annealed_physicalCrossPairs_le_labelMass {A R : Type*} [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (samples : Finset A) (mass : A → ℝ)
    (hmass : ∀ a ∈ samples, 0 ≤ mass a)
    (config : A → Environment d) (signs : ∀ a, V.PathSigns (config a))
    (keep : A → Finset (Site d)) (marked : A → Site d → Bool)
    (hblank : ∀ (a) (x : V.sites), marked a x.val = false → config a x.val = Matching.straight d)
    (hkeep : ∀ (a) (x : V.sites), x.val ∈ keep a → marked a x.val = true)
    (roots : A → R → FaceRoot V axis plane)
    (hinj : ∀ a ∈ samples, Function.Injective (fun r => (roots a r).bond))
    (region : Finset (Site d)) (K : ℕ) :
    let charge (a : A) :=
      ((physicalCrossPairs (ω := config a) (core := keep a) (roots a) (marked a) region K).card : ℝ) /
        (Fintype.card R : ℝ)^2
    let labelMass (a : A) :=
      let f := fun x : V.sites => marked a x.val
      let compression := V.exposureCompression (config a) (signs a) (keep a) f (hblank a)
      letI := Fintype.ofFinite compression.Label
      letI := Fintype.ofFinite (V.PathRepresentative (config a))
      let labelEquiv := V.exposureJumpLabelEquiv (config a) (signs a) (keep a) f (hblank a) (hkeep a)
      let path (e : compression.Label) := Affine.CutVolume.fullPathLabel V (config a) (keep a) (labelEquiv e).val
      let w := selectedEndMultiplicity V (config a) (signs a) (keep a) f (hblank a) (hkeep a) region
      ((↑(∑ z : V.PathRepresentative (config a),
        (∑ e : compression.Label, if path e = z then w e else 0)^2) : ℝ) / (Fintype.card R : ℝ)^2)
    (∑ a ∈ samples, mass a * charge a) ≤
      (((2 * d + 1)^K * (2 * d) : ℕ) : ℝ)^2 * ∑ a ∈ samples, mass a * labelMass a := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (normalized_physicalCrossPairs_le_labelMass V (config a) (signs a) (keep a)
      (fun x => marked a x.val) (hblank a) (hkeep a) (roots a) (hinj a ha) (marked a) region K)
    (hmass a ha)

end LorentzMirror.Affine.Raw
