import LorentzMirror.Escape.RootLate.ActualFaceObservation

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ e, V.cut e = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "C" => B.physicalContactCompression flags known hW X.origin width
local notation "contacts" => B.physicalFaceContacts X.origin width

/-- Convert a normalized finite sum of complete-face averages into the
literal physical terminal-path count with one weight on each original
contact. Common-side ports have distinct bonds across all sampled cells. -/
theorem inactiveSlice_few_weighted_completeFaces
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    {I : Type*} [Fintype I] (owner : I ↪ real) (axis : I → Fin d) (side : Bool)
    (mass : I → ℝ) (hmass : ∀ i, 0 ≤ mass i) (hnorm : ∑ i, mass i = 1)
    (hports : ∀ i, 0 < Fintype.card (X.CompleteFace (owner i) (axis i)))
    (p : ℝ) (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0)
    (sites : Finset (Site d)) (K : ℝ) (k : ℕ) (hK : 0 ≤ K)
    (hdual : ∀ u : (C).graph.OccupiedSite → ℝ,
      (∑ i, mass i * X.completeFaceAverage B hcut flags known hW A J hmark hknown
        (owner i) (axis i) side u)^2 ≤ K * (C).graph.supportGraph.edgeEnergy u)
    (hkept : ∀ i (a : X.CompleteFace (owner i) (axis i)),
      physicalBond (B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val) ∈
        keptBonds V.sites ∅)
    (hseen : ∀ i (a : X.CompleteFace (owner i) (axis i)),
      B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a side).val ∈
        touchingObservation sites) :
    ((fairProfileLaw V.sites ∅ p)[
      {v | ¬ ObservesPaths (profileEnvironment V.sites v.1) (keptBonds V.sites ∅)
        (touchingObservation sites) (k+1)} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))]).toReal ≤ 4*K*k := by
  let T := Σ i, X.CompleteFace (owner i) (axis i)
  let get (a : T) := X.completeFaceContact B hcut flags known hW A J hmark hknown a.2 side
  let port : T ↪ ↥contacts := by
    refine ⟨get, ?_⟩
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    have hb := (X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a side).symm.trans
      ((congrArg (fun q : ↥contacts => physicalBond (B.travel q.val)) h).trans
        (X.completeFaceContact_bond B hcut flags known hW A J hmark hknown c side))
    have hs : X.faceDart c side = X.faceDart a side := by
      rcases physicalBond_eq_iff.mp hb with h | h
      · exact h
      · have he : side = !side := congrArg (fun s : State d => s.2.2) h
        cases side <;> contradiction
    have hx := congrArg Prod.fst hs
    have hij : i = j := by
      let off : Fin width := if side then ⟨width-1,by have := NeZero.pos width; omega⟩ else 0
      change c.val.val.site (X.corner (owner j)) off = a.val.val.site (X.corner (owner i)) off at hx
      by_contra hn
      have hj : X.corner (owner j) ≠ X.corner (owner i) := fun he =>
        hn (owner.injective (X.corner_injective he)).symm
      exact (Finset.disjoint_left.mp (X.corners_disjoint _ (X.corner_mem (owner j)) _
        (X.corner_mem (owner i)) hj)) (c.val.val.site_mem_cell _ _) (hx.symm ▸ a.val.val.site_mem_cell _ _)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext
      (CellLine.eq_of_site_eq_of_axis_eq hx.symm (a.val.property.trans c.val.property.symm))))
  let N (i : I) : ℝ := Fintype.card (X.CompleteFace (owner i) (axis i))
  let w (a : T) := mass a.1 / N a.1
  have hn (i : I) : 0 < N i := Nat.cast_pos.mpr (hports i)
  have hw : ∑ a : T, w a = 1 := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, mass i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change N i * (mass i / N i) = mass i
        rw [mul_comm]; exact div_mul_cancel₀ _ (hn i).ne'
      _ = 1 := hnorm
  have he (u : (C).graph.OccupiedSite → ℝ) :
      ∑ a : T, w a * u (B.physicalContactSite flags known hW X.origin width (port a)) =
        ∑ i, mass i * X.completeFaceAverage B hcut flags known hW A J hmark hknown
          (owner i) (axis i) side u := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    unfold completeFaceAverage
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change mass i / N i * u (B.physicalContactSite flags known hW X.origin width (get ⟨i,a⟩)) =
      mass i * (u (B.physicalContactSite flags known hW X.origin width (get ⟨i,a⟩)) / N i)
    ring
  have hb := B.inactiveSlice_few_face_contact_paths flags known hW X.origin width p J hpos
    port w (touchingObservation sites) K k (fun a => div_nonneg (hmass _) (hn _).le) hK
    (by rw [hw]; norm_num) (fun u => by rw [he]; exact hdual u)
    (fun a => hkept a.1 a.2) (fun a => hseen a.1 a.2)
  simpa only [hw, one_pow, div_one] using hb

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
