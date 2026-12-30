import LorentzMirror.Affine.FairUnsignedAverage

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ} (V : CutVolume d) (core : Finset (Site d))

abbrev VolumeFairProfile (V : CutVolume d) := FairProfile V.sites V.cuts

def fairProfileFlags (a : VolumeFairProfile V) (x : V.sites) : Bool := (a.1 x).1

noncomputable def profileBox (a : VolumeFairProfile V) : BoxOrientation V.sites V.cuts :=
  let ω := profileEnvironment V.sites a.1
  V.exposureBoxOrientation ω (V.pathSignsOfHalfSigns ω a.2)

/-- The coarse report records marks, all observed exterior pairs and the
unsigned active mask. It forgets the full-path coin sample. -/
noncomputable def unsignedReport (a : VolumeFairProfile V) :=
  (fairProfileFlags V a, V.exposureKnown (profileEnvironment V.sites a.1) core, (profileBox V a).active)

/-- The fine report additionally records direction on the active half darts. -/
noncomputable def orientedReport (a : VolumeFairProfile V) :=
  (fairProfileFlags V a, V.exposureKnown (profileEnvironment V.sites a.1) core, profileBox V a)

def RealizedBlank (a : VolumeFairProfile V) : Prop :=
  ∀ x : V.sites, fairProfileFlags V a x = false → (a.1 x).2 = Matching.straight d

theorem profileEnvironment_at (a : VolumeFairProfile V) (x : V.sites) :
    profileEnvironment V.sites a.1 x.val = (a.1 x).2 := by
  rw [profileEnvironment, dite_eq_left x.property]

theorem profile_observed_self (a : VolumeFairProfile V) (ha : RealizedBlank V a) :
    (profileBox V a).ObservedProfile (fairProfileFlags V a)
      (V.exposureKnown (profileEnvironment V.sites a.1) core) a.1 := by
  have hblank (x : V.sites) (hx : fairProfileFlags V a x = false) :
      profileEnvironment V.sites a.1 x.val = Matching.straight d :=
    (profileEnvironment_at V a x).trans (ha x hx)
  have hh := V.exposure_observedProfile (profileEnvironment V.sites a.1)
    (V.pathSignsOfHalfSigns _ a.2) core (fairProfileFlags V a) hblank
  have he : (fun x : V.sites => (fairProfileFlags V a x, profileEnvironment V.sites a.1 x.val)) = a.1 := by
    funext x
    exact Prod.ext rfl (profileEnvironment_at V a x)
  rwa [he] at hh

theorem profile_signsAgree_self (a : VolumeFairProfile V) :
    (profileBox V a).SignsAgree a := by
  change ∀ v, a.2.sign v = decide ((V.physicalHalfSigns _ (V.pathSignsOfHalfSigns _ a.2)).boxOrientation.outward v.val)
  rw [V.physicalHalfSigns_pathSignsOfHalfSigns]
  intro v
  have h : a.2.boxOrientation.outward v.val ↔ a.2.sign v = true := by
    constructor
    · rintro ⟨hv, hs⟩
      exact hs
    · exact fun hs => ⟨v.property, hs⟩
  cases hs : a.2.sign v <;> simp [h, hs]

theorem orientedReport_refines (a b : VolumeFairProfile V)
    (h : orientedReport V core a = orientedReport V core b) :
    unsignedReport V core a = unsignedReport V core b :=
  congrArg (fun z : _ × _ × BoxOrientation V.sites V.cuts => (z.1, z.2.1, z.2.2.active)) h

theorem unsignedReport_common (a b : VolumeFairProfile V)
    (h : unsignedReport V core a = unsignedReport V core b) :
    Affine.CutVolume.SameUnsignedExposure V (profileEnvironment V.sites a.1)
      (profileEnvironment V.sites b.1) core := by
  have hk := congrArg (fun z => z.2.1) h
  have hb := congrArg (fun z => z.2.2) h
  apply Affine.CutVolume.SameUnsignedExposure.of_reports
    (V.pathSignsOfHalfSigns _ a.2) (V.pathSignsOfHalfSigns _ b.2)
  · intro x
    change (profileBox V a).active x.state ↔ (profileBox V b).active x.state
    rw [show (profileBox V a).active = (profileBox V b).active from hb]
  · exact hk

/-- The finite posterior index enumerates exactly the realized profiles
with the same oriented report. Matching or coincident inactive boxes
need no additional selection rule. -/
theorem mem_orientedReport_fibre (a b : VolumeFairProfile V) (_ha : RealizedBlank V a)
    (W : Nonempty ((profileBox V a).ActiveCompletions (fairProfileFlags V a)
      (V.exposureKnown (profileEnvironment V.sites a.1) core))) :
    b ∈ Finset.univ.map ((profileBox V a).compressedFairProfile (fairProfileFlags V a)
      (V.exposureKnown (profileEnvironment V.sites a.1) core) W) ↔
      RealizedBlank V b ∧ orientedReport V core b = orientedReport V core a := by
  rw [BoxOrientation.mem_compressedFairProfile_iff]
  constructor
  · rintro ⟨hobs, hs⟩
    have hf : fairProfileFlags V b = fairProfileFlags V a := funext (fun x => (hobs.1 x).1)
    have hb := V.exposureBoxOrientation_of_fairProfile _ (V.pathSignsOfHalfSigns _ a.2)
      _ _ b hobs hs
    have hk : V.exposureKnown (profileEnvironment V.sites b.1) core =
        V.exposureKnown (profileEnvironment V.sites a.1) core := by
      funext x v
      by_cases hx : x.val ∈ core
      · simp [CutVolume.exposureKnown, hx]
      · simp only [CutVolume.exposureKnown, hx, ite_false, Option.some.injEq]
        rw [profileEnvironment_at]
        exact hobs.2.1 x v _ (by simp [CutVolume.exposureKnown, hx])
    refine ⟨?_, Prod.ext hf (Prod.ext hk hb)⟩
    intro x hx
    exact (hobs.1 x).2 ((congrFun hf x).symm.trans hx)
  · rintro ⟨hb,h⟩
    have hf : fairProfileFlags V b = fairProfileFlags V a := congrArg Prod.fst h
    have hk : V.exposureKnown (profileEnvironment V.sites b.1) core =
        V.exposureKnown (profileEnvironment V.sites a.1) core := congrArg (fun z => z.2.1) h
    have ho : profileBox V b = profileBox V a := congrArg (fun z => z.2.2) h
    exact ⟨by simpa only [hf, hk, ho] using profile_observed_self V core b hb,
      by simpa only [ho] using profile_signsAgree_self V b⟩

noncomputable def unsignedFibre (a : VolumeFairProfile V) : Finset (VolumeFairProfile V) :=
  Finset.univ.filter fun b => RealizedBlank V b ∧ unsignedReport V core b = unsignedReport V core a

noncomputable def orientedFibre (a : VolumeFairProfile V) : Finset (VolumeFairProfile V) :=
  Finset.univ.filter fun b => RealizedBlank V b ∧ orientedReport V core b = orientedReport V core a

theorem orientedFibre_eq_posterior (a : VolumeFairProfile V) (ha : RealizedBlank V a)
    (W : Nonempty ((profileBox V a).ActiveCompletions (fairProfileFlags V a)
      (V.exposureKnown (profileEnvironment V.sites a.1) core))) :
    orientedFibre V core a = Finset.univ.map ((profileBox V a).compressedFairProfile
      (fairProfileFlags V a) (V.exposureKnown (profileEnvironment V.sites a.1) core) W) := by
  ext b
  simpa [orientedFibre] using (mem_orientedReport_fibre V core a b ha W).symm

theorem orientedFibre_subset_unsignedFibre (a : VolumeFairProfile V) :
    orientedFibre V core a ⊆ unsignedFibre V core a := by
  intro b hb
  obtain ⟨hblank, h⟩ := (Finset.mem_filter.mp hb).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblank, orientedReport_refines V core b a h⟩

theorem filter_unsignedFibre_eq_orientedFibre {a b : VolumeFairProfile V}
    (hb : b ∈ unsignedFibre V core a) :
    (unsignedFibre V core a).filter (fun x => orientedReport V core x = orientedReport V core b) =
      orientedFibre V core b := by
  have hba := (Finset.mem_filter.mp hb).2.2
  ext x
  simp only [Finset.mem_filter, orientedFibre, unsignedFibre, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hx, _⟩, ho⟩ => ⟨hx, ho⟩,
    fun ⟨hx, ho⟩ => ⟨⟨hx, (orientedReport_refines V core x b ho).trans hba⟩, ho⟩⟩

open MeasureTheory ProbabilityTheory

/-- Disintegrate the actual fair law on a fixed unsigned fibre. Every
positive-mass term is the genuine oriented posterior, and all null
oriented reports contribute zero to the unnormalized joint average. -/
theorem unsignedFibre_sum_le_of_oriented (p : ℝ) (a : VolumeFairProfile V)
    (cost : VolumeFairProfile V → ℝ)
    (h : ∀ b ∈ unsignedFibre V core a,
      fairProfileLaw V.sites V.cuts p (orientedFibre V core b) ≠ 0 →
      (∑ x ∈ orientedFibre V core b, (cond (fairProfileLaw V.sites V.cuts p)
        (orientedFibre V core b : Set (VolumeFairProfile V)) {x}).toReal * cost x) ≤ 0) :
    (∑ x ∈ unsignedFibre V core a, (fairProfileLaw V.sites V.cuts p {x}).toReal * cost x) ≤ 0 := by
  let U := unsignedFibre V core a
  let μ := fairProfileLaw V.sites V.cuts p
  let key := orientedReport V core
  let keys := U.image key
  let F := fun k => U.filter (fun x => key x = k)
  change (∑ x ∈ U, (μ {x}).toReal * cost x) ≤ 0
  have hsum : (∑ k ∈ keys, ∑ x ∈ F k, (μ {x}).toReal * cost x) =
      ∑ x ∈ U, (μ {x}).toReal * cost x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem key hx) _
  rw [← hsum]
  apply Finset.sum_nonpos
  intro k hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  have he : F (key b) = orientedFibre V core b := filter_unsignedFibre_eq_orientedFibre V core hb
  rw [he]
  let E := orientedFibre V core b
  change (∑ x ∈ E, (μ {x}).toReal * cost x) ≤ 0
  by_cases hz : μ E = 0
  · apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    have hxzero : μ {x} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hz) bot_le
    rw [hxzero, ENNReal.toReal_zero, zero_mul]
  · have hweight (x) (hx : x ∈ E) :
        (μ {x}).toReal = (μ E).toReal * (μ[{x} | (E : Set (VolumeFairProfile V))]).toReal := by
      rw [← ENNReal.toReal_mul, ProbabilityTheory.cond_apply' (measurableSet_singleton x)]
      have hsub : ({x} : Set (VolumeFairProfile V)) ⊆ E := Set.singleton_subset_iff.mpr hx
      rw [Set.inter_eq_right.mpr hsub, ← mul_assoc, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_mul]
    calc
      _ = (μ E).toReal *
          ∑ x ∈ E, (μ[{x} | (E : Set (VolumeFairProfile V))]).toReal * cost x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hweight x hx, mul_assoc]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (h b hb hz)

end LorentzMirror.Affine.Raw
