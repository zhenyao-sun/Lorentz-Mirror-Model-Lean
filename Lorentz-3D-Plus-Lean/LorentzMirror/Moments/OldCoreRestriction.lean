import LorentzMirror.Moments.CellGroundingBond
import LorentzMirror.Moments.OldGradientRepresenter

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators

variable {d B : ℕ} (sites : Finset (Site d)) (ω : Environment d) (mark : Site d → Bool)
variable (cut cut' : PhysicalBond d → Bool) (hcut : ∀ b, cut b = true → cut' b = true)
variable (old new : Finset (Site d)) (hrooms : old ⊆ new)
variable (hold : ∀ c ∈ old, cellSites c B ⊆ sites)
variable (hnew : ∀ c ∈ new, cellSites c B ⊆ sites)

local notation "V₀" => (CutVolume.mk sites cut)
local notation "V₁" => (CutVolume.mk sites cut')
local notation "core₀" => retainedCore V₀ ω mark old hold
local notation "core₁" => retainedCore V₁ ω mark new hnew

include hcut hrooms

/-- Every old retained mark is still core after increasing the cut set
and the retained cells. Its old complete line is still complete. -/
theorem retainedCore_mono_cuts : core₀ ⊆ core₁ := by
  intro x hx
  obtain ⟨_, hm, c, hc, L, k, hL, rfl⟩ := Finset.mem_filter.mp hx
  exact (V₁).line_mark_mem_retainedCore ω mark new hnew (hrooms hc) L k
    (completeLine_mono_cuts sites ω cut cut' hcut (hnew c (hrooms hc)) L hL) hm

/-- The old network embeds at the same physical interior sites,
regardless of how its old jumps split under the extra cuts. -/
noncomputable def oldCoreVertexEmbedding : (V₀).Interior ω core₀ ↪ (V₁).Interior ω core₁ where
  toFun x := ⟨x.val, by
    obtain ⟨e, he⟩ := x.property
    cases hd : e.val.val with
    | inr t => simp [tail, endpoint, hd] at he
    | inl a =>
      have hax : a.1 = x.val := by simpa [tail, endpoint, hd] using he
      have hstop : (V₀).exposedTurn ω core₀ (.inl a) = .inl a := by
        have hp := congrArg (fun x : (V₀).ActiveDart ω => x.val) e.property
        change (V₀).exposedTurn ω core₀ e.val.val = e.val.val at hp
        rwa [hd] at hp
      have hmem : a.1.val ∈ core₀ := by
        by_contra hn
        simp only [exposedTurn, ite_eq_right hn, scatter, Sum.inl.injEq] at hstop
        exact (ω a.1.val).apply_ne a.2 (congrArg Prod.snd hstop)
      have ha₀ : (V₀).Active ω (.inl a) := by simpa only [hd] using e.val.property
      have ha₁ : (V₁).Active ω (.inl a) := active_mono_cuts ω sites cut cut' hcut _ ha₀
      have ha := retainedCore_mono_cuts sites ω mark cut cut' hcut old new hrooms hold hnew hmem
      let f : (V₁).Jump ω core₁ := ⟨⟨.inl a, ha₁⟩, Subtype.ext (by
        change (V₁).exposedTurn ω core₁ (Sum.inl a) = Sum.inl a
        simp [exposedTurn, ha])⟩
      exact ⟨f, congrArg Sum.inl hax⟩⟩
  inj' := by
    intro x y he
    exact Subtype.ext (congrArg (fun x : (V₁).Interior ω core₁ => x.val) he)

theorem oldCoreVertexEmbedding_markedLine (c : Site d) (hc : c ∈ old) (L : CellLine d B)
    (hL : (V₀).CompleteLine ω (hold c hc) L) (k : Fin B) (hk : mark (L.site c k) = true) :
    oldCoreVertexEmbedding sites ω mark cut cut' hcut old new hrooms hold hnew
      ((V₀).markedLineVertex ω mark old hold hc L hL k hk) =
    (V₁).markedLineVertex ω mark new hnew (hrooms hc) L
      (completeLine_mono_cuts sites ω cut cut' hcut (hnew c (hrooms hc)) L hL) k hk :=
  Subtype.ext rfl

/-- Testing an old gradient representer on a post-cut potential uses
the restriction along the physical embedding. The representer depends
only on the old network and its old gradient bound. -/
theorem oldCore_gradient_representer (O : (V₀).Orientation ω core₀)
    (oldEdges : Finset ((V₀).Arrow ω core₀ O))
    (f : ((V₀).Interior ω core₀ → ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u, (f u)^2 ≤ C * ∑ e ∈ oldEdges,
      (((V₀).directed ω core₀ O).gradient (DirectedNetwork.zeroExtend u) e)^2) :
    ∃ r : oldEdges → ℝ, (∑ e, (r e)^2) ≤ C ∧
      ∀ u : (V₁).Interior ω core₁ → ℝ,
        let u₀ := u ∘ oldCoreVertexEmbedding sites ω mark cut cut' hcut old new hrooms hold hnew
        f u₀ = ∑ e : oldEdges, r e * ((V₀).directed ω core₀ O).gradient (DirectedNetwork.zeroExtend u₀) e :=
  by
    obtain ⟨r, hr, he⟩ := ((V₀).directed ω core₀ O).restricted_gradient_representer oldEdges f hC hbound
    exact ⟨r, hr, fun _ => he _⟩

end LorentzMirror.Moments.CutVolume
