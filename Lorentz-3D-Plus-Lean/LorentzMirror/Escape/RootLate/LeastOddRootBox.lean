import LorentzMirror.Escape.RootLate.FixedObservationExhaustion
import LorentzMirror.Escape.RootLate.LongRootPhysicalBlock
import LorentzMirror.Escape.Retention.ClippedProbeLogScales

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments CutVolume
open Filter
open scoped Classical Topology

variable {d : ℕ}

private theorem odd_width_eq {width : ℕ} (hw : Odd width) :
    (width : ℤ) = 2*((width : ℤ)/2)+1 := by
  obtain ⟨m,hm⟩ := hw
  have h : (width : ℤ) = 2*(m : ℤ)+1 := by exact_mod_cast hm
  omega

/-- The centred corner uses the negative of the positive half width.
The order of negation and division is significant at odd width. -/
def centeredOddCorner (width : ℕ) : Site d := fun _ => -((width : ℤ)/2)

noncomputable def centeredOddOuter (b width above : ℕ) : Finset (Site d) :=
  rootTileSites b above width (fixedObservationOrigin b 0 width above (centeredOddCorner width)) 0

/-- For odd branching the translated exhaustion is exactly the
source's centred enclosing cube at every scale. -/
theorem fixedObservationOuter_eq_centered {b width : ℕ} (hb : 0 < b)
    (hodd : Odd b) (hw : 0 < width) (j above : ℕ) :
    rootTileSites b (j+above) width
      (fixedObservationOrigin b j width above (centeredOddCorner (width*b^j) : Site d)) 0 =
      cellSites (centeredOddCorner (width*b^(j+above))) (width*b^(j+above)) := by
  rw [rootTileSites_eq_cellSites hb hw]
  congr 1
  funext i
  have hodd' := odd_width_eq (hodd.pow (n := above))
  rw [Nat.cast_pow] at hodd'
  let W : ℤ := (width*b^j : ℕ)
  let q : ℤ := (b : ℤ)^above
  have hsize : ((width*b^(j+above) : ℕ):ℤ) = W*q := by
    simp only [W,q,Nat.cast_mul,Nat.cast_pow,pow_add,mul_assoc]
  simp only [scaledCellCorner, Pi.zero_apply, mul_zero, add_zero, fixedObservationOrigin,
    centeredOddCorner, hsize]
  change -(W/2) - W*(q/2) = -(W*q/2)
  have hq : q = 2*(q/2)+1 := hodd'
  have he : W*q = (W*(q/2))*2 + W := by nth_rw 1 [hq]; ring
  rw [he, Int.mul_add_ediv_right _ _ (by decide : (2:ℤ) ≠ 0)]
  ring

/-- Construct the actual long-root box on each canonical enclosing
tile at the source's odd elementary width. -/
noncomputable def centeredOddLongRootBox (hd : 0 < d) {b width above : ℕ}
    (hb : 3 ≤ b) (ha : 0 < above) (hwidth : 3 ≤ width) (hodd : Odd width) : LongRootBox d width := by
  let low : Site d := centeredOddCorner width
  let sign : Fin d → Bool := fun _ => true
  let s := reverseState (root hd)
  let hi := (width : ℤ)/2
  have hwidth' : (3 : ℤ) ≤ width := by exact_mod_cast hwidth
  have hodd' : (width : ℤ) = 2*hi+1 := odd_width_eq hodd
  have hstart : s.1 ∈ gridRegion low sign width := by
    rw [mem_gridRegion_iff]
    intro i
    have hcoord : 0 ≤ s.1 i ∧ s.1 i ≤ 1 := by
      by_cases he : i = (⟨0,hd⟩ : Fin d) <;>
        simp [s, reverseState, root, Port.first, Port.displacement, he]
    change -hi ≤ s.1 i ∧ s.1 i < -hi+(width:ℤ)
    omega
  have ht := (centreTile_neighbor_ancestor hb ha (Port.first hd)).1
  let origin : Site d := fixedObservationOrigin b 0 width above low
  have hcell : cellSites low width ⊆ centeredOddOuter b width above := by
    intro z hz
    apply (mem_rootTileSites_iff (by omega) above width origin 0 z).2
    refine ⟨fun _ => (b : ℤ)^above/2, Finset.mem_singleton.mpr ht, ?_⟩
    have he : scaledCellCorner origin width (fun _ => (b : ℤ)^above/2) = low := by
      funext i
      simp [scaledCellCorner,origin,fixedObservationOrigin]
    rwa [he]
  exact {
    low := low
    sign := sign
    exterior := fun _ => Matching.straight d
    keep := (↑(centeredOddOuter (d := d) b width above) : Set (Site d))
    start := (⟨s.1,hstart⟩,s.2)
    root := root hd
    lo := -hi
    hi := hi
    keepsInterior := by
      intro z hz
      change z ∈ centeredOddOuter b width above
      apply hcell
      rwa [cellSites_eq_gridRegion low sign width]
    coordinateBox := fun z => by
      rw [mem_gridRegion_iff]
      exact forall_congr' fun i => by
        change (-hi ≤ z i ∧ z i < -hi+(width:ℤ)) ↔ -hi ≤ z i ∧ z i ≤ hi
        omega
    rootBond := rfl
    width := by omega
    positive := by omega }

theorem leastOddRootWidth_eventually : ∀ᶠ p : ℝ in 𝓝[>] 0,
    Odd (ClippedProbeScale.box p) ∧ 3 ≤ ClippedProbeScale.box p ∧
    (-Real.log p)^4 ≤ p*(ClippedProbeScale.box p : ℝ) ∧
    p*(ClippedProbeScale.box p : ℝ) ≤ 2*(-Real.log p)^4 := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
    ClippedProbeScale.logDensity_tendsto.eventually_ge_atTop 2] with p hp hp₁ hlog
  change 0 < p at hp
  obtain ⟨_, _, hlo, hhi⟩ := ClippedProbeScale.room hp hp₁.2.le hlog
  have hb : (3:ℝ) ≤ ClippedProbeScale.box p := by
    have hc := mul_le_mul_of_nonneg_right hp₁.2.le
      (show (0:ℝ) ≤ ClippedProbeScale.box p by positivity)
    have hfour := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hlog 4
    change (2:ℝ)^4 ≤ (-Real.log p)^4 at hfour
    change (-Real.log p)^4 ≤ p*(ClippedProbeScale.box p : ℝ) at hlo
    linarith
  exact ⟨ClippedProbeScale.odd_box p, by exact_mod_cast hb, hlo, hhi⟩

end LorentzMirror.Escape.RootLate
