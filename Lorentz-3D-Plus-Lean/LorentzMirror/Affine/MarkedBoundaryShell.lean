import LorentzMirror.Affine.MarkedIdealFailure
import LorentzMirror.Affine.MarkedDrawLaw
import LorentzMirror.Escape.Retention.ClippedTripleGeometry

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical Topology unitInterval ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ}

/-- Physical candidate roots whose one-bond inspection shell reaches
the exterior of the observation box. -/
noncomputable def markedShellBoundary (anchor : Site d) (side radius : ℕ) : Finset (Site d) :=
  (CutVolume.cellSites anchor side).filter
    fun x => ¬ HasShell (CutVolume.cellSites anchor side) (inspectionBox x radius)

private theorem cell_card (anchor : Site d) (side : ℕ) :
    (CutVolume.cellSites anchor side).card = side^d := by
  rw [CutVolume.cellSites,Finset.card_image_of_injective]
  · simp
  · intro u v he
    funext i
    apply Fin.ext
    have h := congrFun he i
    change anchor i + ((u i).val : ℤ) = anchor i + ((v i).val : ℤ) at h
    omega

/-- A width-(radius+1) margin leaves space for every inspected
coordinate and its incident physical bond. -/
theorem markedShellBoundary_card_le (anchor : Site d) (side radius : ℕ)
    (hs : 2*(radius+1) ≤ side) :
    (markedShellBoundary anchor side radius).card ≤ side^d-(side-2*(radius+1))^d := by
  let outer := CutVolume.cellSites anchor side
  let lo : Site d := fun i => anchor i + (radius : ℤ) + 1
  let inner := CutVolume.cellSites lo (side-2*(radius+1))
  have hcast : ((side-2*(radius+1) : ℕ) : ℤ) = (side : ℤ)-2*((radius : ℤ)+1) := by
    rw [Nat.cast_sub hs]
    push_cast
    ring
  have hinner : inner ⊆ outer := by
    intro x hx
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hi := mem_cellSites_iff_coordinates.mp hx i
    change anchor i + radius + 1 ≤ x i ∧
      x i < anchor i + radius + 1 + ((side-2*(radius+1) : ℕ) : ℤ) at hi
    rw [hcast] at hi
    omega
  have hgood (x : Site d) (hx : x ∈ inner) : HasShell outer (inspectionBox x radius) := by
    have hcoord (y : Site d) (hy : y ∈ inspectionBox x radius) (i : Fin d) :
        anchor i + 1 ≤ y i ∧ y i < anchor i + (side : ℤ) - 1 := by
      have hxi := mem_cellSites_iff_coordinates.mp hx i
      change anchor i + radius + 1 ≤ x i ∧
        x i < anchor i + radius + 1 + ((side-2*(radius+1) : ℕ) : ℤ) at hxi
      rw [hcast] at hxi
      have hyi := abs_le.mp (mem_inspectionBox.mp hy i)
      omega
    constructor
    · exact fun y hy => mem_cellSites_iff_coordinates.mpr fun i => by
        obtain ⟨hlo,hhi⟩ := hcoord y hy i
        omega
    · intro y hy v
      apply mem_cellSites_iff_coordinates.mpr
      intro i
      obtain ⟨hlo,hhi⟩ := hcoord y hy i
      have hv : -1 ≤ v.displacement i ∧ v.displacement i ≤ 1 := by
        unfold Port.displacement
        by_cases h : i = v.1 <;> cases v.2 <;> simp [h]
      change anchor i ≤ y i + v.displacement i ∧ y i + v.displacement i < anchor i + (side : ℤ)
      omega
  have hsub : markedShellBoundary anchor side radius ⊆ outer \ inner := by
    intro x hx
    obtain ⟨hxo,hbad⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxo,fun hxi => hbad (hgood x hxi)⟩
  exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_sdiff_of_subset hinner,cell_card,cell_card])

/-- The physical root boundary fraction disappears in the volume limit
at every fixed inspection radius. -/
theorem markedShellBoundary_fraction_tendsto (anchor : Site d) (radius : ℕ) :
    Tendsto (fun side : ℕ => (markedShellBoundary anchor side radius).card / (side : ℝ)^d)
      atTop (𝓝 0) := by
  let A : ℝ := (2*(radius+1) : ℕ)
  have hlim : Tendsto (fun side : ℕ => 1-(1-A/(side : ℝ))^d) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat A
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h₁ := (hOne.sub h).pow d
    simpa using hOne.sub h₁
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop (2*(radius+1))] with side hs
  have hpos : 0 < (side : ℝ) := by exact_mod_cast (show 0 < side by omega)
  have hb : ((markedShellBoundary anchor side radius).card : ℝ) ≤
      (side : ℝ)^d - ((side-2*(radius+1) : ℕ) : ℝ)^d := by
    have hpow := Nat.pow_le_pow_left (Nat.sub_le side (2*(radius+1))) d
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_sub hpow]
    exact_mod_cast (show (markedShellBoundary anchor side radius).card ≤ _ from
      markedShellBoundary_card_le anchor side radius hs)
  have he : ((side-2*(radius+1) : ℕ) : ℝ)/(side : ℝ) = 1-A/(side : ℝ) := by
    rw [Nat.cast_sub hs,sub_div,div_self hpos.ne']
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
  rw [sub_div,div_self (pow_ne_zero _ hpos.ne'),← div_pow,he]

/-- Conditioning the uniformly sampled vertex on its original mark
keeps the boundary-shell weight equal to its physical volume fraction. -/
theorem integral_markedShellBoundary (anchor : Site d) (side radius : ℕ)
    [Nonempty (CutVolume.cellSites anchor side)] (p rate : I) (hp : 0 < (p : ℝ)) :
    let sites := CutVolume.cellSites anchor side
    let E := {z : MarkedRootSample sites |
      z ∈ finiteRootMarked sites ∧ z.2.val ∈ markedShellBoundary anchor side radius}
    (∫ z, E.indicator (1 : MarkedRootSample sites → ℝ) z
        ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) =
      (markedShellBoundary anchor side radius).card / (side : ℝ)^d := by
  intro sites E
  let f := E.indicator (1 : MarkedRootSample sites → ℝ)
  have hf (z : MarkedRootSample sites) (hz : z ∉ finiteRootMarked sites) : f z = 0 :=
    indicator_of_notMem (fun h => hz h.1) _
  change (∫ z, f z ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) = _
  rw [integral_markedRoot_by_tag p rate hp f hf]
  let A (root : sites) : Set (MarkedSample sites) := {z | (z root).1 = true}
  have hr (root : sites) (cuts : CutSample sites) :
      (∫ z, f ((z,cuts),root) ∂cond (markedBoxLaw sites p) (A root)) =
        if root.val ∈ markedShellBoundary anchor side radius then 1 else 0 := by
    by_cases h : root.val ∈ markedShellBoundary anchor side radius
    · have he : (fun z => f ((z,cuts),root)) = (A root).indicator (1 : MarkedSample sites → ℝ) := by
        funext z
        simp [f,E,A,finiteRootMarked,Set.indicator_apply,h]
      rw [if_pos h,he,integral_indicator_one (Set.toFinite _).measurableSet]
      change ((cond (markedBoxLaw sites p) (A root)) (A root)).toReal = 1
      rw [cond_apply (Set.toFinite _).measurableSet,Set.inter_self,markedBoxLaw_root_marked_mass,
        ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top,ENNReal.toReal_one]
    · simp [f,E,Set.indicator_apply,h]
  change (∑ root : sites, ∫ cuts, ∫ z, f ((z,cuts),root)
    ∂cond (markedBoxLaw sites p) (A root) ∂cutLaw sites rate) / sites.card = _
  simp_rw [hr]
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  let T := markedShellBoundary anchor side radius
  have hc : Finset.univ.filter (fun x : sites => x.val ∈ T) = T.subtype (· ∈ sites) := by
    ext x
    simp
  have hs : T.filter (· ∈ sites) = T :=
    Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.mp hx).1
  have hn : (Finset.univ.filter (fun x : sites => x.val ∈ T)).card = T.card := by
    rw [hc,Finset.card_subtype,hs]
  rw [← Nat.cast_pow,← cell_card anchor]
  change (∑ root : sites, if root.val ∈ T then (1 : ℝ) else 0) / sites.card = T.card / sites.card
  rw [← hn,Finset.card_filter,Nat.cast_sum]
  simp

end LorentzMirror.Affine.Raw
