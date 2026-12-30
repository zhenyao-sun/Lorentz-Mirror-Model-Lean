import LorentzMirror.Escape.RootLate.RefinedNormalizedFaces
import LorentzMirror.Escape.RootLate.RefinedRetainedMass

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open scoped Classical BigOperators

section FaceData

variable {d width : ℕ} [NeZero width] {V : CutVolume d} {ω : Environment d}
  {mark : Site d → Bool} {real : Finset (Site d)} (X : PhysicalCellMeans V ω mark width real)

abbrev CompleteFace (i : real) (axis : Fin d) := ↥(V.completeFacePorts ω (X.inside i) axis)

noncomputable def faceLine {i : real} {axis : Fin d} (p : X.CompleteFace i axis) : X.Lines i :=
  ⟨p.val.val,(V.mem_completeFacePorts ω _ _ _).mp p.property⟩

noncomputable def faceDart {i : real} {axis : Fin d} (p : X.CompleteFace i axis)
    (side : Bool) : State d :=
  (p.val.val.site (X.corner i) (if side then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0),
    (axis,side))

end FaceData

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ b, V.cut b = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "ω" => B.extendField (B.complete A.val J.val)
local notation "contacts" => B.physicalFaceContacts X.origin width
local notation "C" => B.physicalContactCompression flags known hW X.origin width

include hcut hW
private theorem faceContact_exists (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {i : real} {axis : Fin d} (p : X.CompleteFace i axis) (side : Bool) :
    ∃ c : ↥contacts, physicalBond (B.travel c.val) = physicalBond (X.faceDart p side) := by
  obtain ⟨c,_,hc,_⟩ := X.completeFaceLeg B hcut flags known hW A J hmark hknown
    i (X.faceLine p) side
  exact ⟨c,by simpa only [faceLine,faceDart,p.val.property] using hc⟩

/-- The actual labelled physical contact of a complete face port. -/
noncomputable def completeFaceContact
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {i : real} {axis : Fin d} (p : X.CompleteFace i axis) (side : Bool) : ↥contacts :=
  (X.faceContact_exists B hcut flags known hW A J hmark hknown p side).choose

theorem completeFaceContact_bond
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {i : real} {axis : Fin d} (p : X.CompleteFace i axis) (side : Bool) :
    physicalBond (B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown p side).val) =
      physicalBond (X.faceDart p side) :=
  (X.faceContact_exists B hcut flags known hW A J hmark hknown p side).choose_spec

/-- Uniform average on the literal complete ports of the chosen
physical face, with one actual contact for every port. -/
noncomputable def completeFaceAverage
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (i : real) (axis : Fin d) (side : Bool) (u : (C).graph.OccupiedSite → ℝ) : ℝ :=
  (∑ p : X.CompleteFace i axis,
    u (B.physicalContactSite flags known hW X.origin width
      (X.completeFaceContact B hcut flags known hW A J hmark hknown p side))) /
        Fintype.card (X.CompleteFace i axis)

/-- Common-side faces have disjoint physical ports, even across
different retained cells. Their actual uniform averages therefore
obey the normalized face error bound without an overlap premise. -/
theorem completeFaceAverage_error
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {I : Type*} [Fintype I] (owner : I ↪ real) (axis : I → Fin d) (side : Bool)
    (K M h α β : ℝ) (hK : 0 < K) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(d-1) ≤ K)
    (hports : ∀ i, K ≤ (V.completeFacePorts ω (X.inside (owner i)) (axis i)).card)
    (expand : X.Expands h) (u : (C).graph.OccupiedSite → ℝ) :
    let D := (8*(100+1280*(d:ℝ)^2/α^2)/β) * (M/(width:ℝ)^(d-1))
    (∑ i, (X.completeFaceAverage B hcut flags known hW A J hmark hknown (owner i) (axis i) side u -
      X.refinedMean B flags known hW A J u (owner i))^2) ≤ D * (C).graph.supportGraph.edgeEnergy u := by
  intro D
  classical
  let T := Σ i : I, X.CompleteFace (owner i) (axis i)
  let get (a : T) := X.completeFaceContact B hcut flags known hW A J hmark hknown a.2 side
  let line (a : T) := X.faceLine a.2
  have hkinj {i : I} {p q : X.CompleteFace (owner i) (axis i)}
      (h : (X.faceLine p).val = (X.faceLine q).val) : p = q :=
    Subtype.ext (Subtype.ext h)
  let tag : T ↪ Σ i, X.Lines i := by
    refine ⟨fun a => ⟨owner a.1,line a⟩,?_⟩
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have he : i = j := owner.injective (congrArg Sigma.fst h)
    subst j
    have hl : (line ⟨i,p⟩).val = (line ⟨i,q⟩).val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact congrArg (Sigma.mk i) (hkinj hl)
  let port : T ↪ ↥contacts := by
    refine ⟨get,?_⟩
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have hb := ((X.completeFaceContact_bond B hcut flags known hW A J hmark hknown p side).symm.trans
      ((congrArg (fun c : ↥contacts => physicalBond (B.travel c.val)) h).trans
        (X.completeFaceContact_bond B hcut flags known hW A J hmark hknown q side)))
    have hs : X.faceDart q side = X.faceDart p side := by
      rcases physicalBond_eq_iff.mp hb with h | h
      · exact h
      · have he : side = !side := congrArg (fun z : State d => z.2.2) h
        cases side <;> contradiction
    have hx := congrArg Prod.fst hs
    have hij : i = j := by
      let k : Fin width := if side then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0
      change q.val.val.site (X.corner (owner j)) k = p.val.val.site (X.corner (owner i)) k at hx
      by_contra hn
      have hj : X.corner (owner j) ≠ X.corner (owner i) := fun he =>
        hn (owner.injective (X.corner_injective he)).symm
      exact (Finset.disjoint_left.mp (X.corners_disjoint _ (X.corner_mem (owner j)) _
        (X.corner_mem (owner i)) hj)) (q.val.val.site_mem_cell _ _) (hx.symm ▸ p.val.val.site_mem_cell _ _)
    subst j
    exact congrArg (Sigma.mk i) (hkinj (CellLine.eq_of_site_eq_of_axis_eq hx.symm
      (p.val.property.trans q.val.property.symm)))
  have hp (a : T) : physicalBond (B.travel (port a).val) =
      physicalBond ((tag a).2.val.site (X.corner (tag a).1)
        (if side then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0),
          ((tag a).2.val.axis,side)) := by
    change physicalBond (B.travel (get a).val) =
      physicalBond ((line a).val.site (X.corner (owner a.1)) _,
        ((line a).val.axis,side))
    rw [show (line a).val.axis = axis a.1 from a.2.val.property]
    exact X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a.2 side
  exact X.normalized_refined_face_error B hcut flags known hW A J hmark hknown owner tag
    (fun _ => rfl) (fun _ => side) port hp K M h α β hK hM hmarks hα hβ hh hwidth
    (fun i => by simpa only [CompleteFace,Fintype.card_coe] using hports i) expand u

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open scoped Classical BigOperators

set_option maxHeartbeats 700000 in
/-- On the actual uniformly weighted complete ports, the retained
level-h face dual has both decay factors. The constants use the
physical nested currents and true port counts. -/
theorem retainedCompleteFace_dual
    (b n level heightAbove : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base (level+heightAbove) root) (hface : axisStep root ghost axis)
    (x : ↥(physicalTileFrontier b (level+heightAbove) base {root} heightAbove))
    {width : ℕ} [NeZero width] {V : CutVolume (n+3)}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond (n+3)))) (hcut : ∀ b, V.cut b = false)
    {mark : Site (n+3) → Bool} (flags : ↥V.sites → Bool)
    (known : ↥V.sites → Port (n+3) → Option (Port (n+3)))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width
      (physicalTileFrontier b (level+heightAbove) base {root} (level+heightAbove)))
      (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
      (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
      (volume : ∀ z ∈ V.sites, ∃ y : Site (n+3), (tileParent b)^[level+heightAbove] y ∈ ({root} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner X.origin width y) width)
      (K : ℝ) (hK : 0 < K)
      (shared : ∀ (i j : ↥(physicalTileFrontier b (level+heightAbove) base {root} (level+heightAbove))) a, j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
      (outer : ∀ (i : ↥(physicalTileFrontier b (level+heightAbove) base {root} (level+heightAbove))) (v : Port (n+3)), (tileParent b)^[level+heightAbove] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
        K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) v.1).card)
      (axisAt : ↥(physicalTileFrontier b (level+heightAbove) base {root} (level+heightAbove)) → Fin (n+3)) (side : Bool)
      (hports : ∀ i : ↥(physicalTileFrontier b (level+heightAbove) base {root} (level+heightAbove)), K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) (axisAt i)).card)
      (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
      (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(n+2) ≤ K)
      (expand : X.Expands h) :
    let H := level+heightAbove
    let real := physicalTileFrontier b H base {root} H
    let good := groundAugmentedGood b H ghost base
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (B.physicalContactCompression flags known hW X.origin width).graph
    let D := (8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * (M/(width:ℝ)^(n+2))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → ∀ u : G.OccupiedSite → ℝ,
      (∑ z : real, physicalTileMass b level good x.val level z.val *
        X.completeFaceAverage B hcut flags known hW A J hmark hknown z (axisAt z) side u)^2 ≤
      (2 * max S 1) * D * (η^level + 1/((b^(n+3)-1 : ℕ):ℝ)^level) * G.supportGraph.edgeEnergy u := by
  intro H real good η G D S hη u
  have hb₀ : 0 < b := by omega
  let mass (z : real) := physicalTileMass b level good x.val level z.val
  let mean := X.refinedMean B flags known hW A J u
  let face z := X.completeFaceAverage B hcut flags known hW A J hmark hknown z (axisAt z) side u
  let E := G.supportGraph.edgeEnergy u
  have hwidth' : β*(width:ℝ)^((n+3)-1) ≤ K := by
    simpa only [show n+3-1=n+2 by omega] using hwidth
  have hcomp := X.normalized_refined_comparison B hcut flags known hW A J b H {root} hmark hknown
    volume K hK shared outer M h α β hM hmarks hα hβ hh hwidth' expand u
  have ht := physicalRetainedGround_mass_test b n level heightAbove hb base root ghost axis hroot hface x mean hη
  have he : (∑ z, mass z * mean z)^2 ≤ S * η^level * (D*E) := by
    have hh' := ht.trans (mul_le_mul_of_nonneg_left hcomp (by
      have : 0 ≤ η := by dsimp [η]; positivity
      change 0 ≤ η^level * S
      exact mul_nonneg (pow_nonneg this _) (sq_nonneg _)))
    calc
      _ ≤ η^level*S*(D*E) := hh'
      _ = _ := by ring
  have hfaceErr : (∑ z, (face z - mean z)^2) ≤ D*E := by
    simpa only [D,E,face,mean,Function.Embedding.refl_apply,show n+3-1=n+2 by omega] using X.completeFaceAverage_error B hcut flags known hW A J
      hmark hknown (Function.Embedding.refl real) axisAt side K M h α β hK hM hmarks hα hβ hh
      hwidth' hports expand u
  have hgoodRoot : physicalTileGood b good H root := groundAugmentedGood_roots hb₀ base root ghost hroot
    root (by simp)
  have hx : x.val ∈ physicalTileFrontier b H good {root} heightAbove :=
    (physicalTileFrontier_mono_base hb₀ (fun _ hx => Or.inl hx) {root} heightAbove) x.property
  have hgoodX : physicalTileGood b good level x.val := by
    simpa only [show H-heightAbove = level by dsimp [H]; omega] using
      physicalTileFrontier_good hb₀ good {root} (by simpa using hgoodRoot)
        heightAbove (by dsimp [H]; omega) x.val hx
  have hrad : 0 < b^(n+3)-1 := by
    have hn : b ≤ b^(n+3) := by
      simpa using Nat.pow_le_pow_right hb₀ (show 1 ≤ n+3 by omega)
    omega
  have hmass : ∑ z : real, (mass z)^2 ≤ 1/((b^(n+3)-1 : ℕ):ℝ)^level :=
    physicalTileMass_sq_on_le hb₀ hrad good x.val hgoodX real
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact retained_face_dual_of_mean_and_error mass face mean D E S _ _
    (by dsimp [D]; positivity) hE (sq_nonneg _) (pow_nonneg hη₀ _) (by positivity) he hmass hfaceErr

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open scoped Classical BigOperators

set_option maxHeartbeats 700000 in
/-- The centre-cell face estimate is the height-zero unit-mass case
of the actual physical midpoint dual. -/
theorem centreCompleteFace_dual
    (b n H : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base H root) (hface : axisStep root ghost axis)
    (x : ↥(physicalTileFrontier b H base {root} H))
    {width : ℕ} [NeZero width] {V : CutVolume (n+3)}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond (n+3)))) (hcut : ∀ b, V.cut b = false)
    {mark : Site (n+3) → Bool} (flags : ↥V.sites → Bool)
    (known : ↥V.sites → Port (n+3) → Option (Port (n+3)))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width
      (physicalTileFrontier b H base {root} H))
      (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
      (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
      (volume : ∀ z ∈ V.sites, ∃ y : Site (n+3), (tileParent b)^[H] y ∈ ({root} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner X.origin width y) width)
      (K : ℝ) (hK : 0 < K)
      (shared : ∀ (i j : ↥(physicalTileFrontier b H base {root} H)) a, j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
      (outer : ∀ (i : ↥(physicalTileFrontier b H base {root} H)) (v : Port (n+3)), (tileParent b)^[H] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
        K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) v.1).card)
      (axisAt : ↥(physicalTileFrontier b H base {root} H) → Fin (n+3)) (side : Bool)
      (hports : ∀ i : ↥(physicalTileFrontier b H base {root} H), K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) (axisAt i)).card)
      (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
      (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(n+2) ≤ K)
      (expand : X.Expands h) :
    let real := physicalTileFrontier b H base {root} H
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (B.physicalContactCompression flags known hW X.origin width).graph
    let D := (8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * (M/(width:ℝ)^(n+2))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → ∀ u : G.OccupiedSite → ℝ,
      (X.completeFaceAverage B hcut flags known hW A J hmark hknown x (axisAt x) side u)^2 ≤
        (4 * max S 1) * D * G.supportGraph.edgeEnergy u := by
  intro real η G D S hη u
  let F := X.completeFaceAverage B hcut flags known hW A J hmark hknown x (axisAt x) side u
  let mean := X.refinedMean B flags known hW A J u x
  have hmean : mean^2 ≤ S * (D * G.supportGraph.edgeEnergy u) :=
    refinedMean_single_cell b n H hb base root ghost axis hroot hface B hcut flags known hW
      A J X hmark hknown volume K hK shared outer M h α β hM hmarks hα hβ hh hwidth expand hη u x
  let owner : Unit ↪ real := ⟨fun _ => x,fun i j _ => Subsingleton.elim i j⟩
  have hwidth' : β*(width:ℝ)^((n+3)-1) ≤ K := by
    simpa only [show n+3-1=n+2 by omega] using hwidth
  have hf := X.completeFaceAverage_error B hcut flags known hW A J hmark hknown owner
    (fun _ => axisAt x) side K M h α β hK hM hmarks hα hβ hh hwidth'
    (fun _ => hports x) expand u
  have herr : (F-mean)^2 ≤ D * G.supportGraph.edgeEnergy u := by
    change (∑ _ : Unit, (F-mean)^2) ≤ _ at hf
    simpa only [Fintype.sum_unique,show n+3-1=n+2 by omega] using hf
  have hE : 0 ≤ D*G.supportGraph.edgeEnergy u := by
    have henergy : 0 ≤ G.supportGraph.edgeEnergy u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [D]
    positivity
  change F^2 ≤ _
  calc
    _ ≤ 2*(mean^2+(F-mean)^2) := by nlinarith only [sq_nonneg (2*mean-F)]
    _ ≤ 2*(max S 1*(D*G.supportGraph.edgeEnergy u)+max S 1*(D*G.supportGraph.edgeEnergy u)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (hmean.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hE))
        (herr.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right S 1) hE)))
        (by norm_num)
    _ = _ := by ring

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
