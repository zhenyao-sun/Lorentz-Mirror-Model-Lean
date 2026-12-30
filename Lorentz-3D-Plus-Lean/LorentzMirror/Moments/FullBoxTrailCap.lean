import LorentzMirror.Moments.FullBoxHierarchy
import LorentzMirror.Escape.Retention.ClippedProbeTrailScale
import LorentzMirror.Escape.Retention.MarkedExposure

namespace LorentzMirror.Moments
open CutVolume LorentzMirror.Retention LorentzMirror.Retention.ClippedProbeScale MeasureTheory
open scoped Classical ENNReal unitInterval Topology

private noncomputable def tripleStarts {d : ℕ} (corner : Site d) (B : ℕ) :
    Finset (State d) :=
  (cellSites (fun i => corner i - B) (3*B)).product Finset.univ

private theorem mem_tripleStarts {d B : ℕ} {corner x : Site d} {sites : Finset (Site d)}
    (hc : InClippedTriple sites corner x B) (v : Port d) : (x,v) ∈ tripleStarts corner B := by
  apply Finset.mem_product.mpr
  refine ⟨?_,Finset.mem_univ _⟩
  let q (i : Fin d) := x i - (corner i - (B : ℤ))
  have h₀ (i) : 0 ≤ q i := sub_nonneg.mpr (hc.2 i).1
  have h₁ (i) : q i < ((3*B : ℕ) : ℤ) := by
    have h := (hc.2 i).2
    push_cast
    dsimp [q]
    omega
  let t (i : Fin d) : Fin (3*B) := ⟨(q i).toNat, by
    have h := h₁ i
    rw [← Int.toNat_of_nonneg (h₀ i)] at h
    exact_mod_cast h⟩
  refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,funext fun i => ?_⟩
  change corner i - (B : ℤ) + ((q i).toNat : ℤ) = x i
  rw [Int.toNat_of_nonneg (h₀ i)]
  dsimp [q]
  ring

private theorem tripleStarts_card_le {d : ℕ} (corner : Site d) (B : ℕ) :
    (tripleStarts corner B).card ≤ 2*d*(3*B)^d := by
  have hc : (cellSites (fun i : Fin d => corner i - B) (3*B)).card ≤ (3*B)^d := by
    exact Finset.card_image_le.trans (by simp)
  have hp : Fintype.card (Port d) = 2*d := by simp [Port, Nat.mul_comm]
  change ((cellSites (fun i => corner i - B) (3*B)) ×ˢ (Finset.univ : Finset (Port d))).card ≤ _
  rw [Finset.card_product, Finset.card_univ, hp, Nat.mul_comm (2*d)]
  exact Nat.mul_le_mul_right _ hc

/-- The original-law short-trail bound pays the exact clipped
trail-mark test on the finite marked box of the moments construction. -/
theorem markedBoxLaw_tripleTrail_cap_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ (sites : Finset (Site d)) (corner : Site d),
      let B := box p
      let M := ⌈trailEncounterConstant d * p * (B : ℝ)⌉₊
      markedBoxLaw sites p {z | ¬ TripleTrailMarkCap sites corner B M (sampleMark z)} ≤
        ENNReal.ofReal (Real.exp (-p*(B:ℝ))) := by
  filter_upwards [measure_excessTrailEncounters_eventually d hd] with p hp sites corner
  intro B M
  let bad : Set (MarkedSample sites) := {z | ¬ TripleTrailMarkCap sites corner B M (sampleMark z)}
  change markedBoxLaw sites p bad ≤ _
  have hmap : (markedEnvironmentLaw d p).map sites.restrict = markedBoxLaw sites p :=
    markedEnvironmentLaw_map_profile p sites
  rw [← hmap, Measure.map_apply sites.measurable_restrict (Set.toFinite _).measurableSet]
  refine (measure_mono ?_).trans (hp (tripleStarts corner B) (tripleStarts_card_le corner B))
  intro η hη
  change ¬ TripleTrailMarkCap sites corner B M (sampleMark (sites.restrict η)) at hη
  unfold TripleTrailMarkCap at hη
  push Not at hη
  obtain ⟨m, hm, trail, hc, hs, ht⟩ := hη
  have hmark (j : Fin (m+1)) :
      sampleMark (sites.restrict η) (trail.state j).1 = (η (trail.state j).1).1 := by
    simp only [sampleMark,dite_eq_left (hc j).1]
    rfl
  simp_rw [hmark] at hs ht
  refine ⟨m,hm.trans (Nat.le_succ _),trail,mem_tripleStarts (hc 0) _,?_ ,hs⟩
  have ht' : (M : ℝ) < ((Finset.univ.filter
      fun j : Fin m => (η (trail.state j.succ).1).1 = true).card : ℝ) := by exact_mod_cast ht
  have hm' : trailEncounterConstant d * p * (B : ℝ) ≤ M := Nat.le_ceil _
  simpa only [LinkedBondTrail.markedTimes, Fin.isLt, true_and] using hm'.trans_lt ht'

end LorentzMirror.Moments
