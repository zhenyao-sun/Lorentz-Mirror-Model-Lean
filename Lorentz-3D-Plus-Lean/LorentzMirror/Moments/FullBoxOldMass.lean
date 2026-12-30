import LorentzMirror.Moments.FullBoxWitnessTransfer

namespace LorentzMirror.Moments
open CutVolume LorentzMirror.Retention MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

variable {d b top : ℕ}

/-- The pre-cut destination mass for the all-ones grounding comparison.
Every physical bottom cell is assigned its full volume before cuts. -/
noncomputable def oldProjectedMassSq (hb : 0 < b) (hs : 3 ≤ b^d) (base : Site d → Prop)
    (v : ℝ) : ℝ :=
  if good : physicalTileGood b base top 0 then
    let roots : Finset (Site d) := {0}
    letI := fullBottomFintype (top := top) hb roots
    let q := retainedProjection hb hs base roots
      (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ good)
    ∑ y, (pushCellMass (fun x => (q x).target) (fun _ => v) y)^2
  else 0

theorem oldProjectedMassSq_le_depth (hb : 2 ≤ b) (hs : 3 ≤ b^d) (base : Site d → Prop) (v : ℝ) :
    oldProjectedMassSq (top := top) (by omega : 0 < b) hs base v ≤
      (2 * v^2) * projectionDepthTotal (top := top) (roots := ({0} : Finset (Site d)))
        (by omega : 0 < b) hs base ((b : ℝ)^(2*d+1)) := by
  unfold oldProjectedMassSq projectionDepthTotal
  split
  · rename_i good
    let roots : Finset (Site d) := {0}
    letI := fullBottomFintype (top := top) (by omega : 0 < b) roots
    let hg (x : Site d) (hx : x ∈ roots) : physicalTileGood b base top x :=
      (Finset.mem_singleton.mp hx).symm ▸ good
    let q := retainedProjection (by omega : 0 < b) hs base roots hg
    have h := retainedProjection_mass_sq_le_of_embedding hb (Function.Embedding.refl _)
      q (fun _ => v)
    change (∑ y, (pushCellMass (fun x => (q x).target) (fun _ => v) y)^2) ≤ _
    change _ ≤ 2 * ∑ x : FullBottom b top roots, (b : ℝ)^((2*d+1)*(q x).level) * v^2 at h
    refine h.trans_eq ?_
    have hlevel (x : FullBottom b top roots) :
        sampledProjectionDepth (by omega : 0 < b) hs base x = (q x).level := by
      rw [sampledProjectionDepth, dite_eq_left hg]
    simp only [hlevel, ← pow_mul]
    rw [← Finset.sum_mul]
    ring
  · positivity

/-- Average the actual old projection mass squared on the full original
marked-and-cut field. The domination is fixed before cuts. -/
theorem oldProjectedMassSq_integral_of_uncut_witness {B : ℕ} [NeZero B] (p : ℝ)
    (L K M : ℕ) (h κ : ℝ) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2) (hb : 2 ≤ b) (hs : 3 ≤ b^d) :
    ∃ C : ℝ, ∀ (anchor : Site d) (top : ℕ) (rate : I),
      FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      (∫ z, oldProjectedMassSq (top := top) (by omega : 0 < b) hs
        (sampledCellBase sites anchor B L K M h false z) ((B : ℝ)^d)
        ∂markedFiniteLaw sites p rate) ≤ C * (sites.card : ℝ) := by
  let r := (b : ℝ)^(2*d+1)
  have hr : 1 ≤ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  obtain ⟨C,hC⟩ := sampledCell_projectionDepthTotal_of_uncut_witness (B := B) p L K M h κ r hκ hr hsmall
    (by omega : 0 < b) hs
  let P := 2 * (((B : ℝ)^d)^2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨P*C, ?_⟩
  intro anchor top rate w sites
  let μ := markedFiniteLaw sites p rate
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ,markedFiniteLaw]
    infer_instance
  let depth z := projectionDepthTotal (top := top) (roots := ({0} : Finset (Site d)))
    (by omega : 0 < b) hs (sampledCellBase sites anchor B L K M h false z) r
  calc
    _ ≤ ∫ z, P * depth z ∂μ := integral_mono Integrable.of_finite Integrable.of_finite
      (fun z => oldProjectedMassSq_le_depth hb hs _ _)
    _ = P * ∫ z, depth z ∂μ := integral_const_mul _ _
    _ ≤ P * (C * (sites.card : ℝ)) := mul_le_mul_of_nonneg_left (hC anchor top rate false w) hP
    _ = _ := (mul_assoc _ _ _).symm

end LorentzMirror.Moments
