import LorentzMirror.Escape.RootLate.ActualFaceDuals
import LorentzMirror.Escape.RootLate.ContactPathTail
import LorentzMirror.Escape.RootLate.RetainedFairAveraging
import LorentzMirror.Escape.RootLate.LongRootPhysicalBlock

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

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

include hcut
/-- Applying the refined path count to the exact complete-port
probability weights requires neither replacing the observation nor
altering the fair conditional law. -/
theorem goodExterior_half_of_completeFaceAverage
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (i : real) (axis : Fin d) (side : Bool)
    (hnonempty : 0 < Fintype.card (X.CompleteFace i axis))
    (hp : 0 < p) (K κ : ℝ) (hK : 0 ≤ K) (k : ℕ) {window : ℕ} (Q : LongRootBox d window)
    (hd : 0 < d) (hbox : Q.keep = (↑V.sites : Set (Site d)))
    (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0)
    (hthreshold : (Fintype.card (Port d) : ℝ)*κ*(window:ℝ)^(d-1)/(p*window) ≤ (k+1:ℕ))
    (hdual : ∀ u : (C).graph.OccupiedSite → ℝ,
      (X.completeFaceAverage B hcut flags known hW A J hmark hknown i axis side u)^2 ≤
        K * (C).graph.supportGraph.edgeEnergy u)
    (hkept : ∀ a : X.CompleteFace i axis,
      physicalBond (B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val)
        ∈ keptBonds V.sites ∅)
    (hobs : ∀ a : X.CompleteFace i axis,
      (B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val).1 ∈
        gridRegion Q.low Q.sign window ∨
      (reverseState (B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val)).1 ∈
        gridRegion Q.low Q.sign window)
    (hratio : 4*K*k ≤ 1/2) :
    let outside := V.sites \ gridRegion Q.low Q.sign window
    (1/2 : ℝ≥0∞) ≤ (fairProfileLaw V.sites ∅ p)[
      {u | outside.restrict (profileEnvironment V.sites u.1) ∈ goodRootExteriorReports Q V.sites p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))] := by
  intro outside
  let T := X.CompleteFace i axis
  let get (a : T) := X.completeFaceContact B hcut flags known hW A J hmark hknown a side
  have hinj : Function.Injective get := by
    intro a b h
    have hba := X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a side
    have hbb := X.completeFaceContact_bond B hcut flags known hW A J hmark hknown b side
    rw [show X.completeFaceContact B hcut flags known hW A J hmark hknown a side =
      X.completeFaceContact B hcut flags known hW A J hmark hknown b side from h] at hba
    have he : X.faceDart b side = X.faceDart a side := by
      rcases physicalBond_eq_iff.mp (hba.symm.trans hbb) with he | he
      · exact he
      · have hc : side = !side := congrArg (fun z : State d => z.2.2) he
        cases side <;> contradiction
    exact Subtype.ext (Subtype.ext (CellLine.eq_of_site_eq_of_axis_eq
      (congrArg Prod.fst he.symm) (a.val.property.trans b.val.property.symm)))
  let port : T ↪ ↥contacts := ⟨get,hinj⟩
  let w (_ : T) := 1/(Fintype.card T : ℝ)
  have hw : (∑ a : T, w a) = 1 := by
    have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast hnonempty.ne'
    simp [w,nsmul_eq_mul,hn]
  have hb (u : (C).graph.OccupiedSite → ℝ) :
      (∑ a, w a * u (B.physicalContactSite flags known hW X.origin width (port a)))^2 ≤
        K * (C).graph.supportGraph.edgeEnergy u := by
    have he : (∑ a, w a * u (B.physicalContactSite flags known hW X.origin width (port a))) =
        X.completeFaceAverage B hcut flags known hW A J hmark hknown i axis side u := by
      unfold completeFaceAverage
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      change (1/(Fintype.card T : ℝ)) * u (B.physicalContactSite flags known hW X.origin width (port a)) =
        u (B.physicalContactSite flags known hW X.origin width (port a)) / (Fintype.card T : ℝ)
      ring
    rw [he]
    exact hdual u
  exact B.inactiveSlice_good_exterior_face_contacts_half flags known hW X.origin width p J hpos
    port w Q hd rfl hbox κ hp K k hthreshold (fun _ => by dsimp [w]; positivity) hK
    (by rw [hw]; exact zero_lt_one) hb hkept hobs (by simpa only [hw,one_pow,div_one] using hratio)

/-- A complete port on the observed cell supplies a visit in either
fair orientation. An in-volume face neighbor makes its bond kept. -/
theorem completeFaceContact_kept_and_visits
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {i : real} {axis : Fin d} (a : X.CompleteFace i axis) (side : Bool)
    (obs : Finset (Site d)) (hcell : cellSites (X.corner i) width ⊆ obs)
    (hneighbor : (reverseState (X.faceDart a side)).1 ∈ V.sites) :
    let s := B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val
    physicalBond s ∈ keptBonds V.sites ∅ ∧ (s.1 ∈ obs ∨ (reverseState s).1 ∈ obs) := by
  intro s
  have hb : physicalBond s = physicalBond (X.faceDart a side) :=
    X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a side
  have hsite : (X.faceDart a side).1 ∈ cellSites (X.corner i) width :=
    a.val.val.site_mem_cell _ _
  constructor
  · rw [hb, physicalBond_mem_keptBonds]
    exact ⟨by simp, X.inside i hsite, hneighbor⟩
  · rcases physicalBond_eq_iff.mp hb with h | h
    · exact Or.inl (h ▸ hcell hsite)
    · exact Or.inr (h ▸ hcell hsite)

omit hcut in
/-- The concrete adjacent grid cell contains the arrival of every
complete port across its shared face. -/
theorem completeFace_arrival_mem_neighbor {i : real} {axis : Fin d}
    (a : X.CompleteFace i axis) (side : Bool) :
    (reverseState (X.faceDart a side)).1 ∈
      cellSites (scaledCellCorner X.origin width (GridLink.head (i.val, (axis, side)))) width := by
  let L := a.val.val
  let k : Fin width := if side then ⟨width-1, by have := NeZero.pos width; omega⟩ else 0
  have ha : L.axis = axis := a.val.property
  have hk : if side then k.val+1 = width else k.val = 0 := by
    cases side <;> simp [k, Nat.sub_add_cancel (NeZero.pos width)]
  have h := scaledFace_step_in_neighbor X.origin i.val L k side hk
  rw [ha] at h
  exact h

/-- The actual neighboring cell supplies both endpoint conditions in
the conditional exterior estimate without choosing the fair signs. -/
theorem goodExterior_half_of_interior_completeFace
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (i : real) (axis : Fin d) (side : Bool)
    (hnonempty : 0 < Fintype.card (X.CompleteFace i axis))
    (hp : 0 < p) (K κ : ℝ) (hK : 0 ≤ K) (k : ℕ) (Q : LongRootBox d width)
    (hd : 0 < d) (hbox : Q.keep = (↑V.sites : Set (Site d)))
    (hcell : cellSites (X.corner i) width ⊆ gridRegion Q.low Q.sign width)
    (hneighbor : cellSites (scaledCellCorner X.origin width
      (GridLink.head (i.val, (axis, side)))) width ⊆ V.sites)
    (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0)
    (hthreshold : (Fintype.card (Port d) : ℝ)*κ*(width:ℝ)^(d-1)/(p*width) ≤ (k+1:ℕ))
    (hdual : ∀ u : (C).graph.OccupiedSite → ℝ,
      (X.completeFaceAverage B hcut flags known hW A J hmark hknown i axis side u)^2 ≤
        K * (C).graph.supportGraph.edgeEnergy u)
    (hratio : 4*K*k ≤ 1/2) :
    let outside := V.sites \ gridRegion Q.low Q.sign width
    (1/2 : ℝ≥0∞) ≤ (fairProfileLaw V.sites ∅ p)[
      {u | outside.restrict (profileEnvironment V.sites u.1) ∈ goodRootExteriorReports Q V.sites p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))] := by
  have hcontact (a : X.CompleteFace i axis) :=
    X.completeFaceContact_kept_and_visits B hcut flags known hW A J hmark hknown a side
      _ hcell (hneighbor (completeFace_arrival_mem_neighbor B flags known A J X a side))
  exact X.goodExterior_half_of_completeFaceAverage B hcut flags known hW A J hmark hknown
    i axis side hnonempty hp K κ hK k Q hd hbox hpos hthreshold hdual
    (fun a => (hcontact a).1) (fun a => (hcontact a).2) hratio

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention
open scoped Classical

/-- The original inactive report with fair signs retains all active
marked junctions. No additional matching-entry reveal is needed for
the deterministic complete-face dual. -/
theorem inactiveOnlyFairReveal_known_active_none {d : ℕ} (outer : Finset (Site d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d))) (i : ↥outer) (v : Port d)
    (hv : v ∈ (actualFairOrientation u).portMask i) :
    knownFromFairReveal outer (readFairReveal outer (fun _ => ∅) u) i v = none := by
  change Active (profileEnvironment outer u.1) (keptBonds outer ∅) (i.val,v) at hv
  unfold knownFromFairReveal readFairReveal rootInactiveReport
  dsimp only
  rw [extendMarkedProfile_matching,ite_eq_left hv]
  simp

end LorentzMirror.Escape.RootLate

namespace LorentzMirror.Escape.RootLate

/-- The observable path threshold is the actual rounded finite-box
threshold. Choosing κ small enough for a normalized face dual makes
the conditional path-count error at most one half. -/
theorem centreFace_pathThreshold (d B : ℕ) (p K D κ : ℝ)
    (hp : 0 < p) (hB : 0 < B) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hdual : K ≤ D * (p*B)/(B:ℝ)^(d-1))
    (hκD : 8*(Fintype.card (Port d):ℝ)*κ*D ≤ 1) :
    ∃ k : ℕ, (Fintype.card (Port d):ℝ)*κ*(B:ℝ)^(d-1)/(p*B) ≤ (k+1:ℕ) ∧
      4*K*k ≤ 1/2 := by
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hP : 0 < p*(B:ℝ) := mul_pos hp hB'
  have hW : 0 < (B:ℝ)^(d-1) := pow_pos hB' _
  let T := (Fintype.card (Port d):ℝ)*κ*(B:ℝ)^(d-1)/(p*B)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let k := ⌊T⌋₊
  have hk : (k:ℝ) ≤ T := Nat.floor_le hT
  refine ⟨k,?_,?_⟩
  · have ht := (Nat.lt_floor_add_one T).le
    change T ≤ ((k+1:ℕ):ℝ)
    simpa only [Nat.cast_add,Nat.cast_one,k] using ht
  · calc
      4*K*k ≤ 4*K*T := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ 4*(D*(p*B)/(B:ℝ)^(d-1))*T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdual (by norm_num)) hT
      _ = (8*(Fintype.card (Port d):ℝ)*κ*D)/2 := by
        dsimp only [T]
        field_simp
        ring
      _ ≤ 1/2 := div_le_div_of_nonneg_right hκD (by norm_num)

end LorentzMirror.Escape.RootLate
