import LorentzMirror.Moments.OldSubnetworkGeometry
import LorentzMirror.Moments.GroundingDual

open scoped BigOperators unitInterval

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} {F : Type*} [Fintype F]

/-- A fixed representer for each old cell functional can be used on
every post-cut restriction. The old part of the grounding budget
costs the actual post-cut energy, and the freshly grounded cell
means enter through their summed local energy bound. -/
theorem oldCell_grounding_dual (sites : Finset (Site d)) (ω : Environment d)
    (mark : Site d → Bool) (cut cut' : PhysicalBond d → Bool)
    (hcut : ∀ b, cut b = true → cut' b = true)
    (old new : Finset (Site d)) (hrooms : old ⊆ new)
    (hold : ∀ c ∈ old, cellSites c B ⊆ sites)
    (hnew : ∀ c ∈ new, cellSites c B ⊆ sites) :
    let V₀ : CutVolume d := ⟨sites, cut⟩
    let V₁ : CutVolume d := ⟨sites, cut'⟩
    let core₀ := V₀.retainedCore ω mark old hold
    let core₁ := V₁.retainedCore ω mark new hnew
    ∀ (O₀ : V₀.Orientation ω core₀) (O₁ : V₁.Orientation ω core₁)
      (edge : Finset (V₀.Arrow ω core₀ O₀))
      (hgeom : ∀ e ∈ edge, OldSubnetworkEdge mark e.val)
      (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
      (f : F → (V₀.Interior ω core₀ → ℝ) →ₗ[ℝ] ℝ)
      (r : F → edge → ℝ)
      (hrep : ∀ i v, f i v = ∑ e, r i e *
        (V₀.directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend v) e.val)
      (rate : I) (mass : F → ℝ) (bond : F → PhysicalBond d) (K : ℝ)
      (u : V₁.Interior ω core₁ → ℝ),
      let _ : Fintype (V₁.Arrow ω core₁ O₁) := V₁.instFintypeArrow ω core₁ O₁
      let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark cut cut' hcut old new hrooms hold hnew
      let energy := (V₁.directed ω core₁ O₁).energy u
      (∑ i, (if cut' (bond i) then f i u₀ else 0)^2) ≤ K * energy →
        (∑ i, mass i * f i u₀)^2 ≤ groundingBudget rate mass r (fun i => cut' (bond i)) K * energy := by
  classical
  intro V₀ V₁ core₀ core₁ O₀ O₁ edge hgeom hblank f r hrep rate mass bond K u iF u₀ energy hsum
  let g (e : edge) := (V₀.directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e.val
  have hg : (∑ e, (g e)^2) ≤ 4 * energy := by
    calc
      _ = ∑ e ∈ edge, ((V₀.directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e)^2 :=
        (Finset.sum_subtype edge (fun _ => Iff.rfl)
          (fun e => ((V₀.directed ω core₀ O₀).gradient (DirectedNetwork.zeroExtend u₀) e)^2)).symm
      _ ≤ _ := oldSubnetwork_energy_le sites ω mark cut cut' hcut old new hrooms hold hnew
        O₀ O₁ edge hgeom hblank u
  exact grounding_split_sq_le rate mass (fun i => f i u₀) r (fun i => cut' (bond i))
    g energy K (fun i => hrep i u₀) hg hsum

end LorentzMirror.Moments.CutVolume
