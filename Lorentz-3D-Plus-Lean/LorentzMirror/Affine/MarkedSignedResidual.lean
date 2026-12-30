import LorentzMirror.Affine.MarkedSignedBulk
import LorentzMirror.Moments.CoreMarkSelection

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)

def residualAt (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (S : V.PathSigns ω) (axis : Fin d) (p : ℝ) (k : ℕ) (x : V.sites) : ℝ :=
  let G := V.directed ω core (V.orientationFromSigns ω core S)
  let inc := CutVolume.increment V ω core S axis p
  ∑ i : V.Interior ω core, if i.val = x then remaining G inc k i else 0

/-- The actual directed residual at a uniform physical site. The sum
is zero off the retained core and reads its unique vertex otherwise. -/
def actualMarkedResidual (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p : ℝ) (k : ℕ) (w : MarkedRootSample sites) (u : ℕ → Bool) : ℝ :=
  let V := sampleVolume sites w.1.2
  let ω := profileEnvironment sites w.1.1
  let S := V.signsOfCoins ω (fun j => u (embed w.1.2 j.val.val.val))
  residualAt V ω (markedBulkCore corners inside w.1) S axis p k w.2

theorem residualAt_power_sum (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (S : V.PathSigns ω) (axis : Fin d) (p : ℝ) (k r : ℕ) (hr : r ≠ 0) :
    let G := V.directed ω core (V.orientationFromSigns ω core S)
    let a := CutVolume.increment V ω core S axis p
    (∑ x : V.sites, (residualAt V ω core S axis p k x)^r) = ∑ i, (remaining G a k i)^r := by
  intro G a
  let f := remaining G a k
  have he (x : V.sites) : (residualAt V ω core S axis p k x)^r =
      ∑ i : V.Interior ω core, if i.val = x then (f i)^r else 0 := by
    change (∑ i : V.Interior ω core, if i.val = x then f i else 0)^r = _
    by_cases hx : ∃ i : V.Interior ω core, i.val = x
    · obtain ⟨i,rfl⟩ := hx
      have h (j : V.Interior ω core) : j.val = i.val ↔ j = i :=
        ⟨Subtype.ext,congrArg Subtype.val⟩
      simp_rw [h]
      simp
    · have h (i : V.Interior ω core) : i.val ≠ x := fun hi => hx ⟨i,hi⟩
      simp [h,hr]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp [f]

theorem actualMarkedResidual_fourth_sum (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p : ℝ) (k : ℕ) (w : MarkedSample sites × CutSample sites) (u : ℕ → Bool) :
    let V := sampleVolume sites w.2
    let ω := profileEnvironment sites w.1
    let S := V.signsOfCoins ω (fun j => u (embed w.2 j.val.val.val))
    let core := markedBulkCore corners inside w
    let a := CutVolume.increment V ω core S axis p
    (∑ x : sites, (actualMarkedResidual corners inside embed axis p k (w,x) u)^4) ≤
      (8*(d : ℝ)^3 * (((k : ℝ)+1)^4+(k : ℝ)^4)) * ∑ e, (a e)^4 := by
  intro V ω S core a
  change (∑ x : V.sites, (residualAt V ω core S axis p k x)^4) ≤ _
  rw [residualAt_power_sum V ω core S axis p k 4 (by decide)]
  exact CutVolume.physical_remaining_fourth_le V ω core S a k

private theorem actualMarkedResidual_zero_unmarked
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) (axis : Fin d)
    (p : ℝ) (k : ℕ) (w : MarkedRootSample sites) (hw : w ∉ finiteRootMarked sites) (u : ℕ → Bool) :
    actualMarkedResidual corners inside embed axis p k w u = 0 := by
  unfold actualMarkedResidual residualAt
  apply Finset.sum_eq_zero
  intro x _
  have hx : x.val ≠ w.2 := by
    intro he
    have hcore := Moments.CutVolume.interior_site_mem_core x
    rw [he] at hcore
    have hm : finiteMarkField w.1.1 w.2.val = true := by
      classical
      have hh := hcore
      simp only [markedBulkCore, Moments.CutVolume.retainedCore, Finset.mem_filter] at hh
      exact hh.2.1
    exact hw (by simpa [finiteRootMarked,finiteMarkField,w.2.property] using hm)
  exact if_neg hx

/-- The signed original residual on each successful root is the
full-tree last increment multiplied by the physical degree. -/
theorem actualMarkedResidual_signed_match
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ v ∈ cells, x ∈ CutVolume.cellSites v B)
    (a : sites) (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (z : MarkedSignedSection sites a.val K)
    (hgood : (markedSignedBase z,a) ∉ markedReplayFailure corners inside cells cutoff K)
    (axis : Fin d) (p : I) (m : ℕ) (hm : m+1 ≤ K) (k : ℕ) (hk : k ≤ m+1)
    (rank : StagePort (initialMarked a.val K) ↪ ℕ) (fallback : StageScans (initialMarked a.val K)) :
    actualMarkedResidual corners inside embed axis (p : ℝ) k
        (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j)) =
      (d : ℝ) * idealRootScore p axis k
        (IdealDecoratedTree.level (K+1) k (by omega) (markedSignedTree cutoff n rank embed z)) := by
  let w := markedExperimentProject (markedSignedBase z,a)
  let V := sampleVolume sites w.1.2
  let ω := profileEnvironment sites w.1.1
  let S := V.signsOfCoins ω (fun j => z.2.1.2.1 (.inl (embed z.1 j.val.val.val)))
  let core := markedBulkCore corners inside w.1
  let G := V.directed ω core (V.orientationFromSigns ω core S)
  let inc := CutVolume.increment V ω core S axis (p : ℝ)
  have heω : (fun y => (extendMarkedTable w.1.1 y).2) = ω := by
    funext y
    by_cases hy : y ∈ sites <;> simp [extendMarkedTable, profileEnvironment,ω,hy]
  have h := markedExperiment_padded_scores corners inside cells hcover cutoff n K hc hn
    (markedSignedBase z,a) hgood z.2.1.1.2.2 axis p m hm k hk rank (embed z.1)
    z.2.1.2 z.2.2 fallback
  dsimp only at h
  change ∃ x : V.Interior (fun y => (extendMarkedTable w.1.1 y).2) core, x.val = a ∧ _ at h
  rw [heω] at h
  obtain ⟨x,hx,_,he⟩ := h
  change residualAt V ω core S axis (p : ℝ) k w.2 = _
  have hxx : x.val = w.2 := hx
  rw [← hxx, residualAt]
  have hEq (i : V.Interior ω core) : i.val = x.val ↔ i = x := ⟨Subtype.ext,congrArg Subtype.val⟩
  simp_rw [hEq]
  rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x)]
  have hEta (v : MidpointRawDraw (initialMarked a.val K) ×
      StageForestTape (initialMarked a.val K) K) :
      (((v.1.1.1,(v.1.1.2.1,v.1.1.2.2)),v.1.2),v.2) = v := by
    rcases v with ⟨⟨⟨flags,⟨table,fresh⟩⟩,source⟩,unused⟩
    rfl
  simp only [markedSignedTree,markedSignedBase,markedExperimentProject,markedBulkCore,V,w,core,S,hEta] at he ⊢
  convert he using 1 <;> rfl

theorem actualMarkedResidual_section_payoff
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p : ℝ) (k r : ℕ) (w : MarkedRootSample sites) :
    let f := fun u => (actualMarkedResidual corners inside embed axis p k w u)^r
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    Measurable f ∧ Integrable f coins := by
  intro f coins
  let V := sampleVolume sites w.1.2
  let ω := profileEnvironment sites w.1.1
  let g (c : V.PathRepresentative ω → Bool) :=
    (residualAt V ω (markedBulkCore corners inside w.1) (V.signsOfCoins ω c) axis p k w.2)^r
  let read (u : ℕ → Bool) (j : V.PathRepresentative ω) := u (embed w.1.2 j.val.val.val)
  have h : MeasurePreserving read coins (V.pathCoinLaw ω) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),ambient_physical_coins_law V ω (embed w.1.2)⟩
  exact ⟨(measurable_of_countable g).comp h.measurable,
    (h.integrable_comp (measurable_of_countable g).aestronglyMeasurable).2 Integrable.of_finite⟩

theorem actualMarkedResidual_signed_payoff_integrable
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p rate : I) (K k r : ℕ) (a : sites) :
    Integrable (fun z : MarkedSignedSection sites a.val K =>
      (actualMarkedResidual corners inside embed axis (p : ℝ) k
        (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j)))^r)
      (markedSignedSectionLaw sites a.val K p rate) :=
  markedSigned_payoff_integrable p rate K a _ (fun w =>
    (actualMarkedResidual_section_payoff corners inside embed axis (p : ℝ) k r w).1) (fun w =>
    (actualMarkedResidual_section_payoff corners inside embed axis (p : ℝ) k r w).2)

/-- Exact physical normalization for the residual-square payoff, before
any matching success test. -/
theorem actualMarkedResidual_from_signedSections [Nonempty sites]
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis : Fin d) (p rate : I) (hp : 0 < (p : ℝ)) (K k r : ℕ) (hr : r ≠ 0) :
    let X := actualMarkedResidual corners inside embed axis (p : ℝ) k
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    (∑ a : sites, ∫ z : MarkedSignedSection sites a.val K,
        (X (markedExperimentProject (markedSignedBase z,a)) (fun j => z.2.1.2.1 (.inl j)))^r
          ∂markedSignedSectionLaw sites a.val K p rate) / sites.card =
      (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^r ∂coins ∂markedFiniteLaw sites p rate) / ((p : ℝ)*sites.card) := by
  intro X coins
  let f (w : MarkedRootSample sites) (u : ℕ → Bool) := (X w u)^r
  have hs (w : MarkedRootSample sites) (hw : w ∉ finiteRootMarked sites) : f w = 0 := by
    funext u
    have he := actualMarkedResidual_zero_unmarked corners inside embed axis (p : ℝ) k w hw u
    simp [f,X,he,hr]
  have hf (w : MarkedRootSample sites) := actualMarkedResidual_section_payoff corners inside embed axis (p : ℝ) k r w
  have h := integral_markedRoot_from_signedSections p rate hp K f (fun w => (hf w).1)
    (fun w => (hf w).2) hs
  dsimp only at h
  rw [integral_conditioned_finiteRoot sites (p : ℝ) rate hp p.property.2 _ (fun w hw => by simp [hs w hw])] at h
  exact h.symm

/-- The fourth residual payoff on the full physical law is charged
to its actual reference-oriented coordinate fourth moment. -/
theorem actualMarkedResidual_fourth_le_reference [Nonempty sites]
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) (axis : Fin d)
    (p rate : I) (k : ℕ) :
    let X := actualMarkedResidual corners inside embed axis (p : ℝ) k
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let ref (w : MarkedSample sites × CutSample sites) :=
      let V := sampleVolume sites w.2
      let ω := profileEnvironment sites w.1
      let c := markedBulkCore corners inside w
      let S := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
      ∑ e, (CutVolume.increment V ω c S axis (p : ℝ) e)^4
    (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^4 ∂coins ∂markedFiniteLaw sites p rate) ≤
      (8*(d : ℝ)^3 * (((k : ℝ)+1)^4+(k : ℝ)^4)) * ∫ w, ref w ∂markedFiniteLaw sites p rate := by
  intro X coins ref
  let C : ℝ := 8*(d : ℝ)^3 * (((k : ℝ)+1)^4+(k : ℝ)^4)
  haveI : IsProbabilityMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  rw [← integral_const_mul]
  have hf (w : MarkedSample sites × CutSample sites) (x : sites) :
      Integrable (fun u => (X (w,x) u)^4) coins :=
    (actualMarkedResidual_section_payoff corners inside embed axis (p : ℝ) k 4 (w,x)).2
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro w
  change (∑ x : sites, ∫ u, (X (w,x) u)^4 ∂coins) ≤ C * ref w
  rw [← integral_finsetSum _ (fun x _ => hf w x)]
  have hi := integrable_finsetSum (Finset.univ : Finset sites) (fun x _ => hf w x)
  rw [← show (∫ _u : ℕ → Bool, C * ref w ∂coins) = C * ref w by simp [measureReal_def]]
  apply integral_mono hi (integrable_const _)
  intro u
  let V := sampleVolume sites w.2
  let ω := profileEnvironment sites w.1
  let c := markedBulkCore corners inside w
  let S := V.signsOfCoins ω (fun q => u (embed w.2 q.val.val.val))
  let R := V.pathSignsOfHalfSigns ω (V.markedProfileReferenceSigns w.1)
  have hh : (∑ e, (CutVolume.increment V ω c S axis (p : ℝ) e)^4) = ref w :=
    coordinateFourth_orientation V ω c S R axis p
  rw [← hh]
  exact actualMarkedResidual_fourth_sum corners inside embed axis (p : ℝ) k w u

end
end LorentzMirror.Affine.Raw
