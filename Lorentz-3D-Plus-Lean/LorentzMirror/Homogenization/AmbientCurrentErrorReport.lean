import LorentzMirror.Homogenization.NamedIncidenceErrorCongruence
import LorentzMirror.Homogenization.PhysicalReportCore

open scoped Classical BigOperators Matrix unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {d B : ℕ} [NeZero B]

/-- The ambient incidence error of the raw common fields is the
incidence error reconstructed on the original finite fair profile. -/
theorem ambientIncidenceError_eq_sharedFairProfile (b top : ℕ) [NeZero b] (hb : 0 < b)
    (L K M : ℕ) (slope : ℝ) (cut : PhysicalBond d → Bool)
    (field : Site d → Bool × Matching d) (bits : State d → Bool)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (clip : ℝ) :
    let anchor : Site d := fun _ => -((B*b^top/2 : ℕ) : ℤ)
    let sites := cellSites anchor (B*b^top)
    let c := (internalBonds sites).restrict cut
    let V := sampleVolume sites c
    let w := sharedFairProfile V rank hr (field,bits)
    let ω := fun y => (field y).2
    let η := profileEnvironment sites w.1
    let U := CutVolume.mk (cube d (B*b^top)) cut
    let raw := uncenteredMarkedGridCore (B := B) (b := b) L M K slope
      (fun y => (field y).1) ω cut top
    let core := fullBoxMomentCoreRule anchor hb L K M slope c (fun y => (w.1 y).1) (observedActiveBits V w)
    finiteIncidenceCurrentError U ω raw (sharedPhysicalPathSigns U ω rank hr bits) a i N coeff clip =
      finiteIncidenceCurrentError V η core (V.pathSignsOfHalfSigns η w.2) a i N coeff clip := by
  intro anchor sites c V w ω η U raw core
  have hs : cube d (B*b^top) = sites := cube_eq_cellSites_centered _ _
  have hv : V = CutVolume.mk sites (extendCutFootprint (internalBonds sites)
      ((internalBonds sites).restrict cut)) := rfl
  have hη : ∀ y ∈ sites, ω y = η y := fun y hy =>
    (sharedFairProfile_matching V rank hr (field,bits) y hy).symm
  have hm : ∀ y ∈ cube d (B*b^top), (field y).1 = LorentzMirror.Moments.sampleMark w.1 y := by
    intro y hy
    have hy' : y ∈ V.sites := by rw [show V.sites = sites from rfl, ← hs]; exact hy
    simp only [LorentzMirror.Moments.sampleMark,dite_eq_left hy']
    rfl
  have ha (q : State d) (hq : q.1 ∈ cube d (B*b^top)) :
      Active ω (keptBonds (cube d (B*b^top)) (cutSet cut)) q ↔
      Active η (keptBonds (cube d (B*b^top)) (cutSet V.cut)) q := by
    rw [hs,hv]
    rw [← keptBonds_extendCutFootprint sites (internalBonds sites) (fun _ h => h) cut]
    have hq' : q.1 ∈ V.sites := by rw [show V.sites = sites from rfl, ← hs]; exact hq
    exact active_boxMatching_congr V ω η hη q.1 hq' q.2
  have hk : raw = core :=
    (uncenteredMarkedGridCore_congr_active b top hb L K M slope _ _ ω η cut V.cut hm ha).trans
      (uncenteredMarkedGridCore_eq_report b top hb L K M slope c w)
  have hU : U = CutVolume.mk sites cut := congrArg (fun S => CutVolume.mk S cut) hs
  have hsign : V.pathSignsOfHalfSigns η w.2 = sharedPhysicalPathSigns V η rank hr bits :=
    sharedFairProfile_pathSigns V rank hr (field,bits)
  rw [hsign, hk, hU]
  calc
    _ = finiteIncidenceCurrentError V ω core (sharedPhysicalPathSigns V ω rank hr bits) a i N coeff clip :=
      (finiteIncidenceCurrentError_extendCutFootprint sites (internalBonds sites) (fun _ h => h)
        cut ω core rank hr bits a i N coeff clip).symm
    _ = _ := finiteIncidenceCurrentError_boxMatching_congr V ω η core hη rank hr bits a i N coeff clip

end LorentzMirror.Homogenization
