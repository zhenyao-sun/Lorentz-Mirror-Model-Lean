import LorentzMirror.Affine.RetainedPairCharge

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ} (V : CutVolume d)

/-- The information fixing a retained core is the physical active
mask and the mark flags. The selected cells may be computed by
the entire finite hierarchy from this information. -/
def RetainedCoreRule :=
  (V.sites → Bool) → (State d → Prop) → Finset (Site d)

abbrev RetainedBoxSample := FairProfile V.sites V.cuts

noncomputable def retainedProfileBox (a : RetainedBoxSample V) : BoxOrientation V.sites V.cuts :=
  a.2.boxOrientation

def retainedProfileFlags (a : RetainedBoxSample V) : V.sites → Bool :=
  fun x => (a.1 x).1

noncomputable def retainedProfileCore (keep : RetainedCoreRule V) (a : RetainedBoxSample V) : Finset (Site d) :=
  keep (retainedProfileFlags V a) (retainedProfileBox V a).active

noncomputable def retainedPairReport (keep : RetainedCoreRule V) (a : RetainedBoxSample V) :
    (V.sites → Bool) × BoxOrientation V.sites V.cuts × (V.sites → Port d → Option (Port d)) :=
  (retainedProfileFlags V a, retainedProfileBox V a,
    V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a))

/-- Complete-line core selection is constant when the active mask and
the flags are fixed, including an entire retained-cell choice. -/
theorem retainedCore_eq_of_active_flags {B : ℕ} {ω ξ : Environment d}
    {mark tag : Site d → Bool} (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hm : ∀ x ∈ V.sites, mark x = tag x)
    (ha : ∀ a : V.PortAt, V.Active ω (.inl a) ↔ V.Active ξ (.inl a)) :
    V.retainedCore ω mark corners hcell = V.retainedCore ξ tag corners hcell := by
  ext x
  simp only [CutVolume.retainedCore,Finset.mem_filter]
  constructor <;> rintro ⟨hx,hflag,c,hc,L,k,hline,hs⟩
  · exact ⟨hx,(hm x hx).symm ▸ hflag,c,hc,L,k,
      fun i b => (ha (V.lineDart (hcell c hc) L i b)).mp (hline i b),hs⟩
  · exact ⟨hx,(hm x hx) ▸ hflag,c,hc,L,k,
      fun i b => (ha (V.lineDart (hcell c hc) L i b)).mpr (hline i b),hs⟩

theorem profileBox_is_exposure (a : RetainedBoxSample V) :
    retainedProfileBox V a = V.exposureBoxOrientation (profileEnvironment V.sites a.1)
      (V.pathSignsOfHalfSigns (profileEnvironment V.sites a.1) a.2) := by
  unfold retainedProfileBox CutVolume.exposureBoxOrientation
  rw [V.physicalHalfSigns_pathSignsOfHalfSigns]

private theorem signsAgree_own_box (a : RetainedBoxSample V) : (retainedProfileBox V a).SignsAgree a := by
  intro v
  have he : (retainedProfileBox V a).outward v.val ↔ a.2.sign v = true :=
    ⟨fun ⟨h,hs⟩ => hs,fun hs => ⟨v.property,hs⟩⟩
  cases h : a.2.sign v <;> simp [he,h]

theorem profileCore_congr_of_report {keep : RetainedCoreRule V} {a b : RetainedBoxSample V}
    (h : retainedPairReport V keep a = retainedPairReport V keep b) :
    retainedProfileCore V keep a = retainedProfileCore V keep b := by
  have hf := congrArg Prod.fst h
  have ho := congrArg (fun q => q.2.1) h
  unfold retainedProfileCore
  change retainedProfileFlags V a = retainedProfileFlags V b at hf
  change retainedProfileBox V a = retainedProfileBox V b at ho
  rw [hf,ho]

/-- The finite posterior on the retained report has exactly the
profiles with the same flags, active oriented mask and exposed
matching entries. In particular its completions keep the same core. -/
theorem mem_retainedPairReport_iff (keep : RetainedCoreRule V) (a b : RetainedBoxSample V)
    (hblank : ∀ x, retainedProfileFlags V b x = false →
      profileEnvironment V.sites b.1 x.val = Matching.straight d)
    (W : Nonempty ((retainedProfileBox V a).ActiveCompletions (retainedProfileFlags V a)
      (V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)))) :
    b ∈ Finset.univ.map ((retainedProfileBox V a).compressedFairProfile (retainedProfileFlags V a)
      (V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)) W) ↔
      retainedPairReport V keep a = retainedPairReport V keep b := by
  let B := retainedProfileBox V a
  let known := V.exposureKnown (profileEnvironment V.sites a.1) (retainedProfileCore V keep a)
  rw [B.mem_compressedFairProfile_iff (retainedProfileFlags V a) known W]
  constructor
  · rintro ⟨ho,hs⟩
    have hf : retainedProfileFlags V a = retainedProfileFlags V b := funext fun x => (ho.1 x).1.symm
    have hb : retainedProfileBox V b = retainedProfileBox V a := by
      rw [profileBox_is_exposure V a,profileBox_is_exposure V b]
      dsimp only [B] at ho hs
      rw [profileBox_is_exposure V a] at ho hs
      exact V.exposureBoxOrientation_of_fairProfile _ _ _ _ _ ho hs
    have hc : retainedProfileCore V keep a = retainedProfileCore V keep b := by unfold retainedProfileCore; rw [hf,← hb]
    have hk : known = V.exposureKnown (profileEnvironment V.sites b.1) (retainedProfileCore V keep b) := by
      funext x v
      by_cases hx : x.val ∈ retainedProfileCore V keep a
      · have hy := hc ▸ hx
        simp [known,CutVolume.exposureKnown,hx,hy]
      · have hy := hc ▸ hx
        have hEntry : known x v = some (profileEnvironment V.sites a.1 x.val v) := by
          simp [known,CutVolume.exposureKnown,hx]
        have hv := ho.2.1 x v _ hEntry
        rw [hEntry]
        simp [CutVolume.exposureKnown,hy, profileEnvironment,x.property,hv]
    exact Prod.ext hf (Prod.ext hb.symm hk)
  · intro he
    have hf : retainedProfileFlags V a = retainedProfileFlags V b := congrArg Prod.fst he
    have hb : retainedProfileBox V a = retainedProfileBox V b := congrArg (fun q => q.2.1) he
    have hk : known = V.exposureKnown (profileEnvironment V.sites b.1) (retainedProfileCore V keep b) :=
      congrArg (fun q => q.2.2) he
    change (retainedProfileBox V a).ObservedProfile (retainedProfileFlags V a) known b.1 ∧ (retainedProfileBox V a).SignsAgree b
    rw [hf,hb,hk]
    refine ⟨?_, signsAgree_own_box V b⟩
    rw [profileBox_is_exposure V b]
    have ho := V.exposure_observedProfile (profileEnvironment V.sites b.1)
      (V.pathSignsOfHalfSigns (profileEnvironment V.sites b.1) b.2) (retainedProfileCore V keep b) (retainedProfileFlags V b) hblank
    have he' : (fun x : V.sites => (retainedProfileFlags V b x, profileEnvironment V.sites b.1 x.val)) = b.1 := by
      funext x
      simp [retainedProfileFlags,profileEnvironment,x.property]
    rwa [he'] at ho

end LorentzMirror.Affine.Raw
