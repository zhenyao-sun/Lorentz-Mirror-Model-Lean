import LorentzMirror.Affine.OriginalMarkedExterior
import LorentzMirror.Affine.FullBoxMarkedDefect

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

/-- Extend the finite original marked table to an ambient field. The
extension is used only to name flags and the physical matching field
inside the observation volume. -/
def extendMarkedTable (f : MarkedSample sites) (x : Site d) : Bool × Matching d :=
  if h : x ∈ sites then f ⟨x,h⟩ else (false,Matching.straight d)

def originalMarkedExteriorFailure (cutoff K : ℕ) : Set (MarkedRootSample sites) :=
  {w | extendMarkedTable w.1.1 ∈ markedSelectedExterior (sampleVolume sites w.1.2) w.2 cutoff K}

theorem originalMarkedExteriorFailure_marked (cutoff K : ℕ)
    {w : MarkedRootSample sites} (hw : w ∈ originalMarkedExteriorFailure cutoff K) :
    w ∈ finiteRootMarked sites := by
  have hm := hw.1
  simpa [finiteRootMarked,extendFlags,extendMarkedTable,w.2.property,sampleVolume] using hm

/-- Defects created on a fixed flagged report are visits in the actual
marked-root gap graph of the forced sample. -/
theorem markedWindowDefect_gapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff K : ℕ) (hc : 1 < cutoff)
    (w : MarkedRootSample sites)
    (hw : extendMarkedTable w.1.1 ∈ flagWindowDefect (sampleVolume sites w.1.2)
      (markedDefectWindow (sampleVolume sites w.1.2) w.2 cutoff K)) :
    w ∈ originalMarkedGapHit corners inside cells (K+1) := by
  let V := sampleVolume sites w.1.2
  let f := fun x : V.sites => (extendMarkedTable w.1.1 x.val).1
  obtain ⟨⟨x,u⟩,hx,_,ha⟩ := hw
  change x.val ∈ markedDefectWindow V w.2 cutoff K f at hx
  have hgood : markedErasedGood V w.2 cutoff K f := by
    by_contra hn
    simp [markedDefectWindow,hn] at hx
  simp only [markedDefectWindow,if_pos hgood] at hx
  obtain ⟨hmark,hintact,h⟩ := hgood
  have hfield : extendFlags V f = finiteMarkField w.1.1 := by
    funext y
    by_cases hs : y ∈ sites <;> simp [extendFlags,finiteMarkField,extendMarkedTable,V,f,sampleVolume,hs]
  let flags := markedStoppedFlags cutoff w.2.val K (finiteMarkField w.1.1)
  have hi : Intact V (transcriptFootprint cutoff (initialMarked w.2.val K) flags) := by
    simpa only [hfield,flags] using hintact
  have hfit : transcriptErased cutoff (initialMarked w.2.val K) flags ⊆ V.sites :=
    fun y hy => (hi y (Finset.mem_union_right _ hy)).choose
  have hmarked : w ∈ finiteRootMarked sites := by
    simpa [f,extendMarkedTable,finiteRootMarked,w.2.property] using hmark
  have hh : x.val ∈ transcriptErased cutoff (initialMarked w.2.val K) flags := by
    simpa only [markedErased,hfield,flags] using hx
  have he : (fun x => (extendMarkedTable w.1.1 x).2) = profileEnvironment sites w.1.1 := by
    funext x
    by_cases hx : x ∈ sites <;> simp [extendMarkedTable,profileEnvironment,hx]
  refine markedReport_erased_defect_gapHit corners inside cells K cutoff hc w hmarked flags hcover
    (markedStoppedFlags_report cutoff w.2.val K _) hi (by simpa only [hfield,flags] using h)
    hfit x hh (Or.inr ⟨u,?_⟩)
  rwa [he] at ha

/-- The exterior test and the local gap charge are compared before
the sampled vertex is conditioned. This is the finite observation
of the original single-root shape partition. -/
theorem markedExterior_gapHit_fixed
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff K : ℕ) (hc : 1 < cutoff) (p : I) (hp : 0 < (p : ℝ))
    (cuts : CutSample sites) (root : sites) (v : Port d) :
    let A := originalMarkedExteriorFailure (sites := sites) cutoff K
    let D := originalMarkedGapHit corners inside cells (K+1)
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1))^(2*K+3)) *
      markedBoxLaw sites p {z | ((z,cuts),root) ∈ A} ≤
      markedBoxLaw sites p {z | ((z,cuts),root) ∈ D} := by
  intro A D
  let V := sampleVolume sites cuts
  let μ := markedEnvironmentLaw d (p : ℝ)
  have hm := markedEnvironmentLaw_map_profile (p : ℝ) sites
  have ha : sites.restrict ⁻¹' {z : MarkedSample sites | ((z,cuts),root) ∈ A} = markedSelectedExterior V root cutoff K := by
    ext η
    change extendMarkedTable (sites.restrict η) ∈ markedSelectedExterior V root cutoff K ↔
      η ∈ markedSelectedExterior V root cutoff K
    apply markedSelectedExterior_congr V root cutoff K
    intro x hx
    have hx' : x ∈ sites := hx
    simp [extendMarkedTable,hx',Finset.restrict]
  have hd : flagWindowDefect V (markedDefectWindow V root cutoff K) ⊆
      sites.restrict ⁻¹' {z : MarkedSample sites | ((z,cuts),root) ∈ D} := by
    intro η hη
    apply markedWindowDefect_gapHit corners inside cells hcover cutoff K hc
    let ζ := extendMarkedTable (sites.restrict η)
    have hloc (x : Site d) (hx : x ∈ V.sites) : ζ x = η x := by
      have hx' : x ∈ sites := hx
      simp [ζ,extendMarkedTable,hx',Finset.restrict]
    have he : (fun x : V.sites => (ζ x.val).1) = fun x => (η x.val).1 :=
      funext fun x => congrArg Prod.fst (hloc x.val x.property)
    obtain ⟨a,ha,hmark,hinactive⟩ := hη
    refine ⟨a,he.symm ▸ ha,congrArg Prod.fst (hloc a.1.val a.1.property) |>.trans hmark,?_⟩
    have hscatter : V.scatter (fun x => (ζ x).2) = V.scatter (fun x => (η x).2) := by
      funext x
      cases x with
      | inl x => simp [CutVolume.scatter,hloc _ x.1.property]
      | inr x => rfl
    rwa [V.active_eq_of_scatter_eq hscatter]
  have hmap : μ.map sites.restrict = markedBoxLaw sites p := hm
  rw [← hmap, Measure.map_apply sites.measurable_restrict (Set.toFinite _).measurableSet,
    Measure.map_apply sites.measurable_restrict (Set.toFinite _).measurableSet,ha]
  exact (markedSelectedExterior_charge V root cutoff K v hp p.property.2).trans (measure_mono hd)

/-- Averaging the fixed-root comparison under the independent cut and
vertex sampling preserves the original marked-root normalization. -/
theorem markedExterior_gapHit_conditioned [Nonempty sites]
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff K : ℕ) (hc : 1 < cutoff) (p rate : I) (hp : 0 < (p : ℝ)) (v : Port d) :
    let A := originalMarkedExteriorFailure (sites := sites) cutoff K
    let D := originalMarkedGapHit corners inside cells (K+1)
    (1 / (2 * (d : ℝ) - 1))^(2*K+3) *
        (∫ w, A.indicator (1 : MarkedRootSample sites → ℝ) w
          ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) ≤
      ∫ w, D.indicator (1 : MarkedRootSample sites → ℝ) w
          ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites) := by
  intro A D
  let c : ℝ := (1 / (2 * (d : ℝ) - 1))^(2*K+3)
  let f := A.indicator (1 : MarkedRootSample sites → ℝ)
  let g := D.indicator (1 : MarkedRootSample sites → ℝ)
  have hs (w) (hw : w ∉ finiteRootMarked sites) : f w = 0 :=
    Set.indicator_of_notMem (fun h => hw (originalMarkedExteriorFailure_marked cutoff K h)) _
  have ht (w) (hw : w ∉ finiteRootMarked sites) : g w = 0 :=
    Set.indicator_of_notMem (fun h => hw h.1) _
  change c * (∫ w, f w ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) ≤
    ∫ w, g w ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)
  rw [integral_conditioned_finiteRoot sites p rate hp p.property.2 f hs,
    integral_conditioned_finiteRoot sites p rate hp p.property.2 g ht, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [markedFiniteLaw,integral_prod_symm _ Integrable.of_finite,
    integral_prod_symm _ Integrable.of_finite, ← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro cuts
  change c * (∫ z, ∑ root : sites, f ((z,cuts),root) ∂markedBoxLaw sites p) ≤
    ∫ z, ∑ root : sites, g ((z,cuts),root) ∂markedBoxLaw sites p
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro root _
  have ha : (fun z : MarkedSample sites => f ((z,cuts),root)) =
      {z : MarkedSample sites | ((z,cuts),root) ∈ A}.indicator (1 : MarkedSample sites → ℝ) := rfl
  have hb : (fun z : MarkedSample sites => g ((z,cuts),root)) =
      {z : MarkedSample sites | ((z,cuts),root) ∈ D}.indicator (1 : MarkedSample sites → ℝ) := rfl
  rw [ha,hb,integral_indicator_one (Set.toFinite _).measurableSet,
    integral_indicator_one (Set.toFinite _).measurableSet]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun hd => Fin.elim0 (hd ▸ v.1)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hc' : 0 ≤ c := pow_nonneg (one_div_nonneg.mpr hden.le) _
  have hfixed := markedExterior_gapHit_fixed corners inside cells hcover cutoff K hc p hp cuts root v
  have hreal := ENNReal.toReal_mono (measure_ne_top (markedBoxLaw sites p) _) hfixed
  change (ENNReal.ofReal c *
    markedBoxLaw sites p {z : MarkedSample sites | ((z,cuts),root) ∈ A}).toReal ≤
      (markedBoxLaw sites p {z : MarkedSample sites | ((z,cuts),root) ∈ D}).toReal at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc', Measure.real] using hreal

/-- On a completed intact chronological report the complement of the
original gap charge gives both literal core containment and activity.
No posterior assumption is used in this pointwise transfer. -/
theorem markedStopped_retained_active
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff K : ℕ) (hc : 1 < cutoff) (w : MarkedRootSample sites) (hm : w ∈ finiteRootMarked sites)
    (hn : w ∉ originalMarkedGapHit corners inside cells (K+1)) :
    let V := sampleVolume sites w.1.2
    let s := initialMarked w.2.val K
    let field := finiteMarkField w.1.1
    let ω := profileEnvironment sites w.1.1
    let flags := markedStoppedFlags cutoff w.2.val K field
    let erased := transcriptErased cutoff s flags
    Intact V (transcriptFootprint cutoff s flags) →
      CompleteFlags cutoff s flags →
      erased ⊆ V.retainedCore ω field (corners w.1) (inside w.1) ∧
        ∀ a : registeredPorts V erased, V.Active ω (.inl a.val) := by
  intro V s field ω flags erased hi h
  have hf : erased ⊆ V.sites := fun y hy => (hi y (Finset.mem_union_right _ hy)).choose
  have hcore x hx := markedReport_erased_defect_gapHit corners inside cells K cutoff hc w hm flags hcover
    (markedStoppedFlags_report cutoff w.2.val K field) hi h hf x hx
  exact ⟨fun x hx => by_contra fun he => hn (hcore ⟨x,hf hx⟩ hx (Or.inl he)),
    fun a => by_contra fun he => hn (hcore a.val.1 a.property (Or.inr ⟨a.val.2,he⟩))⟩

variable {b top : ℕ} [Nontrivial (Fin d)]

/-- The actual original-law exterior selection is controlled on the
same full box by the local defect charge and one matching-force cost. -/
theorem fullBox_markedExteriorFailure_le_of_witness
    (hd : 2 ≤ d) (haxis : Nonempty (Fin d)) (anchor : Site d)
    (p rate : I) (hp : 0 < (p : ℝ)) (htop : 0 < top) (hb : 0 < b)
    (L sliceCap M K cutoff : ℕ) (hc : 1 < cutoff) (h κ ζ : ℝ)
    (hL : (L : ℝ) ≤ 2*(p : ℝ)*B) (hK : (sliceCap : ℝ) ≤ ζ*B)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L sliceCap M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let sites := CutVolume.cellSites anchor (B*b^top)
    let A := originalMarkedExteriorFailure (sites := sites) cutoff K
    (∫ z, A.indicator (1 : MarkedRootSample sites → ℝ) z
        ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) ≤
      (2*(d : ℝ)-1)^(2*K+3) *
        ((((2*d+1)^(K+1) : ℕ) : ℝ) * (2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ))) := by
  intro sites A
  have hv : 0 < sites.card := by
    change 0 < (CutVolume.cellSites anchor (B*b^top)).card
    rw [fullBox_card (B := B) (b := b) (top := top) anchor]
    exact Nat.pow_pos (Nat.mul_pos (NeZero.pos B) (Nat.pow_pos hb))
  haveI : Nonempty sites := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_coe] using hv)
  let v : Port d := (Classical.choice haxis,true)
  obtain ⟨cells,hcover,hgap⟩ :=
    fullBox_originalMarkedGapHit_le_of_witness hd haxis anchor p rate hp htop hb L sliceCap M K h κ ζ hL hK hκ w
  let base := sampledCellBase sites anchor B L sliceCap M h true
  let corners z := frontierCorners anchor B b top (base z)
  let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
  have he := markedExterior_gapHit_conditioned corners inside cells hcover cutoff K hc p rate hp v
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 2*(d : ℝ)-1 := by linarith
  have he' := he.trans hgap
  rw [one_div,inv_pow,inv_mul_eq_div] at he'
  exact ((div_le_iff₀ (pow_pos hpos _)).mp he').trans_eq (mul_comm _ _)

/-- At the source slice quota the tagged exterior component has the
failure power of (38) with an explicit exponential depth multiplier. -/
theorem fullBox_markedExteriorFailure_sourcePower
    (hd : 2 ≤ d) (haxis : Nonempty (Fin d)) (anchor : Site d)
    (p rate : I) (hp : 0 < (p : ℝ)) (htop : 0 < top) (hb : 0 < b)
    (L sliceCap M K cutoff : ℕ) (hc : 1 < cutoff) (h κ : ℝ)
    (hL : (L : ℝ) ≤ 2*(p : ℝ)*B)
    (hK : (sliceCap : ℝ) ≤ (p : ℝ)^(1/20 : ℝ)*B)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (htail : Real.exp (-κ) ≤ (p : ℝ)^(21/20 : ℝ))
    (w : FullBoxWitnessBound anchor B b top p L sliceCap M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let sites := CutVolume.cellSites anchor (B*b^top)
    let A := originalMarkedExteriorFailure (sites := sites) cutoff K
    (∫ z, A.indicator (1 : MarkedRootSample sites → ℝ) z
        ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) ≤
      ((2*(d : ℝ)-1)^3 * (2*(d : ℝ)+1) * (2*(d : ℝ)+2)) *
        (((2*(d : ℝ)-1)^2 * (2*(d : ℝ)+1))^K * (p : ℝ)^(1/20 : ℝ)) := by
  intro sites A
  have ht : Real.exp (-κ)/(p : ℝ) ≤ (p : ℝ)^(1/20 : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    rw [← Real.rpow_add_one hp.ne', show (1/20 : ℝ) + 1 = 21/20 by norm_num]
    exact htail
  have hbase : 0 ≤ 2*(d : ℝ)-1 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (fullBox_markedExteriorFailure_le_of_witness hd haxis anchor p rate hp htop hb
    L sliceCap M K cutoff hc h κ ((p : ℝ)^(1/20 : ℝ)) hL hK hκ w).trans ?_
  push_cast
  calc
    _ ≤ (2*(d : ℝ)-1)^(2*K+3) * ((2*(d : ℝ)+1)^(K+1) *
        (2*(d : ℝ)*(p : ℝ)^(1/20 : ℝ) + 2*(p : ℝ)^(1/20 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hbase _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_div_assoc]
      linarith
    _ = _ := by
      rw [pow_add,pow_add,pow_mul,mul_pow]
      ring

end
end LorentzMirror.Affine.Raw
