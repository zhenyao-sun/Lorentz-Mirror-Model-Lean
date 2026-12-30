import LorentzMirror.Affine.OrderedSourceTrial
import LorentzMirror.Affine.ProjectedTraceScale

open MeasureTheory Filter Set
open scoped Classical Topology ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale Homogenization

noncomputable section

/-- The reference-length majorant appearing in the finite four-term
estimate obeys the same ordered density bound as the projected trace. -/
theorem eventually_ordered_traceReference_le_density (n b : ℕ)
    (hb : 16*(3^(n+3)+2) ≤ b) (s : ℝ) (hs : 0 < s)
    (witness : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (s*p*(box p:ℝ)) (ENNReal.ofReal (p^2))) :
    ∃ T : ℝ, 0 ≤ T ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let L := lineMarkQuota p
      let K := expansionSliceQuota p
      let M := sourceTrailMarkQuota (n+3) p
      let slope := s*p*(B:ℝ)
      let sites (top : ℕ) := CutVolume.cellSites anchor (B*b^top)
      let select (top : ℕ) := fullBoxMomentCoreRule (B := B) (top := top) anchor
        ((show 0 < 16*(3^(n+3)+2) by positivity).trans_le hb) L K M slope
      ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I), Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
        OrderedUpper cuts (fun top i => sourceTraceMultiplier n B b L K slope *
          (annealedTraceReferenceSquare (sites top) p axis (rate i) (select top) / (p*(sites top).card)))
          (T*p) := by
  obtain ⟨T,hT,hscale⟩ := sourceTraceOrderedBound_le_density_eventually n b s hs
  refine ⟨T,hT,?_⟩
  filter_upwards [witness,hscale,eventually_fullBoxTraceReferenceSquare_le n b hb,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hw hbound hsq hp
  intro _ anchor axis B L K M slope sites select Λ cuts rate hr
  have hb₁ : 1 < b := (by decide : 1 < 16*2).trans_le
    ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hb)
  let F := sourceTraceMultiplier n B b L K slope
  let d := n+3
  let A : ℝ := 4 + (2*3^d : ℕ)*2
  let C := 2*b*B
  let short := (p*(((C*b : ℕ) : ℝ)+2))^2
  let long := (2*p)^2 * (4*(d : ℝ) * (((C*b : ℕ) : ℝ)^2 * (2*A*(b : ℝ)^2*(p^2)^2)))
  let q : I := ⟨p,hp.1.le,hp.2.le⟩
  let budget (z : ℝ × ℝ) := F*z.2
  have hF : 0 ≤ F := by dsimp [F,sourceTraceMultiplier,projectedCellCosts,projectedCellFactor]; positivity
  have hcont : Continuous budget := by unfold budget; fun_prop
  have hordered := ordered_marked_source_budget anchor 0 B b (NeZero.pos B) hb₁ p 0 short long hp.1
    cuts rate hr budget hcont
    (fun top i => F*(annealedTraceReferenceSquare (sites top) p axis (rate i) (select top)/(p*(sites top).card)))
  have hreference := hordered (fun top i _ => by
    apply mul_le_mul_of_nonneg_left _ hF
    apply div_le_div_of_nonneg_right _ (mul_nonneg hp.1.le (Nat.cast_nonneg _))
    refine (hsq anchor top q (rate i) rfl slope (hw anchor top) axis).trans_eq ?_
    dsimp only [q,short,long,A,C,d,sites,CutVolume.cellSites]
    ring)
  intro eps heps
  exact (hreference eps heps).mono (fun _ h => h.mono (fun _ hv => hv.trans (add_le_add_left hbound eps)))

end
end LorentzMirror.Affine.Raw
