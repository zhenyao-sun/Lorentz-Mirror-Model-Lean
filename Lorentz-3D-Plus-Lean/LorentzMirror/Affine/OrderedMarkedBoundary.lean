import LorentzMirror.Affine.MarkedBoundaryShell
import LorentzMirror.Affine.TerminalDensity

open Filter
open scoped Classical Topology

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- Each exterior port belongs to a site excluded by the one-bond
inspection shell. This compares the two boundary errors used in
the original-law marked score estimate on the same physical box. -/
theorem markedExteriorPortCount_le (anchor : Site d) (side : ℕ) :
    exteriorPortCount (CutVolume.cellSites anchor side) ≤
      (markedShellBoundary anchor side 0).card * (2*d) := by
  let sites := CutVolume.cellSites anchor side
  let S := (Finset.univ : Finset (sites × Port d)).filter
    (fun a => a.1.val + a.2.displacement ∉ sites)
  let f (a : sites × Port d) : Site d × Port d := (a.1.val,a.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg (fun w : Site d × Port d => w.1) h))
      (congrArg (fun w : Site d × Port d => w.2) h)
  have hs (a : sites × Port d) (ha : a ∈ S) :
      f a ∈ markedShellBoundary anchor side 0 ×ˢ (Finset.univ : Finset (Port d)) := by
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨a.1.property,?_⟩,Finset.mem_univ _⟩
    intro h
    have hi : a.1.val ∈ inspectionBox a.1.val 0 :=
      mem_inspectionBox.mpr (by intro i; simp)
    exact (Finset.mem_filter.mp ha).2 (h.2 a.1.val hi a.2)
  have hc := Finset.card_le_card_of_injOn f hs hf.injOn
  simpa [S,sites,exteriorPortCount,Finset.card_product,Port,Fintype.card_prod,Nat.mul_comm] using hc

/-- The exterior-port fraction on the original full box vanishes in
the volume limit at a fixed cut rate. The shell estimate uses no
properties of the sampled marks or cuts. -/
theorem markedExteriorPort_fraction_tendsto (anchor : Site d) :
    Tendsto (fun side : ℕ => (exteriorPortCount (CutVolume.cellSites anchor side) : ℝ) / (side : ℝ)^d)
      atTop (𝓝 0) := by
  have h := (markedShellBoundary_fraction_tendsto anchor 0).mul_const (((2*d : ℕ) : ℝ))
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity) ?_
  intro side
  dsimp only
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast markedExteriorPortCount_le anchor side

/-- Along the actual full-box hierarchy both marked boundary
contributions vanish in the first, fixed-rate volume limit. -/
theorem markedBoundary_fractions_tendsto_fullBox
    (anchor : Site d) (radius B b : ℕ) (hB : 0 < B) (hb : 1 < b) :
    Tendsto (fun top : ℕ => ((markedShellBoundary anchor (B*b^top) radius).card : ℝ) / ((B*b^top : ℕ) : ℝ)^d)
      atTop (𝓝 0) ∧
    Tendsto (fun top : ℕ => (exteriorPortCount (CutVolume.cellSites anchor (B*b^top)) : ℝ) /
      ((B*b^top : ℕ) : ℝ)^d) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb
  have hside : Tendsto (fun top : ℕ => B*b^top) atTop atTop :=
    tendsto_atTop_mono (fun top => Nat.le_mul_of_pos_left _ hB) hpow
  exact ⟨(markedShellBoundary_fraction_tendsto anchor radius).comp hside,
    (markedExteriorPort_fraction_tendsto anchor).comp hside⟩

/-- At positive density the explicit failure and normalized reference
moment budgets used in the marked source estimate have the displayed
volume limit. The cut rate is a fixed input for this limit. -/
theorem markedSource_statistics_volume_limit
    (anchor : Site d) (radius B b : ℕ) (hB : 0 < B) (hb : 1 < b)
    (p rate raw short long : ℝ) (hp : 0 < p) :
    let E := (((2*radius+1)^d : ℕ) : ℝ)*(2*d : ℕ)
    let P (top : ℕ) := raw + E*rate +
      ((markedShellBoundary anchor (B*b^top) radius).card : ℝ) / ((B*b^top : ℕ) : ℝ)^d
    let Q (top : ℕ) :=
      let sites := CutVolume.cellSites anchor (B*b^top)
      (short*(2*(d : ℝ)*(p+rate)*sites.card+exteriorPortCount sites)+long*sites.card) / (p*sites.card)
    Tendsto (fun top => (P top,Q top)) atTop
      (𝓝 (raw+E*rate, (short*(2*(d : ℝ)*(p+rate))+long)/p)) := by
  intro E P Q
  obtain ⟨hShell,hExt⟩ := markedBoundary_fractions_tendsto_fullBox anchor radius B b hB hb
  have hP : Tendsto P atTop (𝓝 (raw+E*rate)) := by
    simpa only [P,add_zero] using hShell.const_add (raw+E*rate)
  have hQ : Tendsto Q atTop (𝓝 ((short*(2*(d : ℝ)*(p+rate))+long)/p)) := by
    have h := (((hExt.const_add (2*(d : ℝ)*(p+rate))).const_mul short).add_const long).div_const p
    simp only [add_zero] at h
    convert h using 2
    rename_i top
    let V := CutVolume.cellSites anchor (B*b^top)
    letI : NeZero B := ⟨hB.ne'⟩
    have hV : V.card = (B*b^top)^d := fullBox_card anchor
    have hV' : (0 : ℝ) < V.card := by rw [hV]; exact_mod_cast Nat.pow_pos (Nat.mul_pos hB (Nat.pow_pos (by omega)))
    change (short*(2*(d : ℝ)*(p+rate)*V.card+exteriorPortCount V)+long*V.card) / (p*V.card) =
      (short*(2*(d : ℝ)*(p+rate)+(exteriorPortCount V : ℝ)/((B*b^top : ℕ) : ℝ)^d)+long)/p
    rw [← Nat.cast_pow,← hV]
    field_simp [hp.ne',hV'.ne']
  exact hP.prodMk_nhds hQ

/-- The second limit removes the cut rate from the already
volume-limited marked budgets. -/
theorem markedSource_statistics_cut_limit
    (E p raw short long : ℝ) :
    Tendsto (fun rate : ℝ =>
      (raw+E*rate, (short*(2*(d : ℝ)*(p+rate))+long)/p)) (𝓝[>] 0)
      (𝓝 (raw, (short*(2*(d : ℝ)*p)+long)/p)) := by
  have h : Continuous (fun rate : ℝ =>
      (raw+E*rate, (short*(2*(d : ℝ)*(p+rate))+long)/p)) := by fun_prop
  simpa only [mul_zero, add_zero] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

end LorentzMirror.Affine.Raw
