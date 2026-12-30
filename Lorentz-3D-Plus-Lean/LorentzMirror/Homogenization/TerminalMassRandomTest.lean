import LorentzMirror.Homogenization.TerminalMassMesh
import LorentzMirror.Homogenization.RareRoot.RootedProjection

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open Moments Retention

noncomputable section
variable {d : ℕ}

/-- Atomic mass at one positive lattice site, summed over all coordinate bonds. -/
def terminalMassAtom (ε : ℝ) (rank : State d → ℕ) (z : DoubleSourceSample d) (x : Site d) : ℝ :=
  ε^(d-2) * ∑ i : Fin d, (doubleSourceEvent (x,(i,true)) rank).indicator (fun _ => 4) z

theorem terminalMassAtom_nonneg {ε : ℝ} (hε : 0 < ε) (rank : State d → ℕ)
    (z : DoubleSourceSample d) (x : Site d) : 0 ≤ terminalMassAtom ε rank z x :=
  mul_nonneg (pow_nonneg hε.le _) (Finset.sum_nonneg fun i _ => by
    by_cases hz : z ∈ doubleSourceEvent (x,(i,true)) rank <;> simp [hz])

theorem terminalBoxMass_eq_sum (ε : ℝ) (l u : Space d) (rank : State d → ℕ) (z : DoubleSourceSample d) :
    terminalBoxMass ε l u rank z = ∑ x ∈ terminalMassSites ε l u, terminalMassAtom ε rank z x := by
  simp only [terminalBoxMass,terminalBoxMassDirection,terminalMassAtom,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem measurable_terminalBoxMass (ε : ℝ) (l u : Space d) (rank : State d → ℕ) :
    Measurable (terminalBoxMass ε l u rank) := by
  unfold terminalBoxMass terminalBoxMassDirection
  exact Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
      measurable_const.indicator (measurableSet_doubleSourceEvent _ _))

/-- Pair the actual atom measure with a complex test at its physical
positions. The test may be chosen using the whole realized sample. -/
def terminalMassPairing (ε : ℝ) (l u : Space d) (rank : State d → ℕ) (z : DoubleSourceSample d)
    (g : Space d → ℂ) : ℂ :=
  ∑ x ∈ terminalMassSites ε l u, terminalMassAtom ε rank z x • g (terminalMassMeshPoint ε x)

private abbrev meshLo (l u : Space d) (m : ℕ) (j : Fin d → Fin m) :=
  terminalMassMeshCorner l u m (fun i => (j i).val)
private abbrev meshHi (l u : Space d) (m : ℕ) (j : Fin d → Fin m) :=
  terminalMassMeshCorner l u m (fun i => (j i).val+1)

private theorem terminalMeshSites_cover {ε : ℝ} (hε : 0 < ε) (l u : Space d) (m : ℕ)
    (hm : 0 < m) (hlu : ∀ i, l i < u i) :
    (Finset.univ.biUnion (fun j : Fin d → Fin m => terminalMassSites ε (meshLo l u m j) (meshHi l u m j))) =
      terminalMassSites ε l u := by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,mem_terminalMassSites hε]
  rw [← terminalMassMeshBox_cover l u m hm hlu,mem_iUnion]
  rfl

private theorem terminalMeshSites_disjoint {ε : ℝ} (hε : 0 < ε) (l u : Space d) (m : ℕ)
    (hm : 0 < m) (hlu : ∀ i, l i < u i) :
    Pairwise (fun j k : Fin d → Fin m =>
      Disjoint (terminalMassSites ε (meshLo l u m j) (meshHi l u m j))
        (terminalMassSites ε (meshLo l u m k) (meshHi l u m k))) := by
  intro j k hjk
  exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp
    (terminalMassMeshBox_disjoint l u m hm hlu hjk)
    ((mem_terminalMassSites hε _ _ x).1 hx) ((mem_terminalMassSites hε _ _ x).1 hy)

theorem terminalMassBox_measureReal (l u : Space d) (hlu : ∀ i, l i ≤ u i) :
    volume.real (terminalMassBox l u) = terminalMassBoxVolume l u := by
  rw [measureReal_def,terminalMassBox_volume l u hlu,ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hlu i)

private theorem terminalMeshBoxVolumes_sum (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) :
    ∑ j : Fin d → Fin m, terminalMassBoxVolume (meshLo l u m j) (meshHi l u m j) =
      terminalMassBoxVolume l u := by
  calc
    _ = ∑ j : Fin d → Fin m, volume.real (terminalMassMeshBox l u m j) :=
      Finset.sum_congr rfl fun j _ =>
        (terminalMassBox_measureReal _ _ (fun i => (terminalMassMeshBox_ordered l u m hm hlu j i).le)).symm
    _ = volume.real (⋃ j : Fin d → Fin m, terminalMassMeshBox l u m j) := by
      symm
      apply measureReal_iUnion_fintype (terminalMassMeshBox_disjoint l u m hm hlu)
        (terminalMassMeshBox_measurableSet l u m) (fun j => by
          unfold terminalMassMeshBox
          rw [terminalMassBox_volume _ _ (fun i => (terminalMassMeshBox_ordered l u m hm hlu j i).le)]
          exact ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [terminalMassMeshBox_cover l u m hm hlu,terminalMassBox_measureReal l u fun i => (hlu i).le]

/-- Freezing on a deterministic mesh costs only the oscillation times
the two total masses. The finite list of mass discrepancies multiplies
the bounded frozen values, even when those values are random. -/
theorem terminalMassPairing_mesh_bound (ε : ℝ) (hε : 0 < ε) (l u : Space d)
    (hlu : ∀ i, l i < u i) (m : ℕ) (hm : 0 < m)
    (rank : State d → ℕ) (z : DoubleSourceSample d) (g : Space d → ℂ)
    (ρ R δ : ℝ) (hρ : 0 ≤ ρ) (hg : IntegrableOn g (terminalMassBox l u))
    (hR : ∀ j : Fin d → Fin m, ‖g (meshLo l u m j)‖ ≤ R)
    (hosc : ∀ (j : Fin d → Fin m) x, x ∈ terminalMassMeshBox l u m j →
      ‖g x-g (meshLo l u m j)‖ ≤ δ) :
    ‖terminalMassPairing ε l u rank z g - ρ • (∫ x in terminalMassBox l u, g x)‖ ≤
      δ * (terminalBoxMass ε l u rank z + ρ * terminalMassBoxVolume l u) +
      R * ∑ j : Fin d → Fin m,
        |terminalBoxMass ε (meshLo l u m j) (meshHi l u m j) rank z -
          ρ * terminalMassBoxVolume (meshLo l u m j) (meshHi l u m j)| := by
  let lo := meshLo l u m
  let hi := meshHi l u m
  let MeshIdx := Fin d → Fin m
  let w := terminalMassAtom ε rank z
  let val (j : MeshIdx) := g (lo j)
  let mass (j : MeshIdx) := terminalBoxMass ε (lo j) (hi j) rank z
  let vol (j : MeshIdx) := terminalMassBoxVolume (lo j) (hi j)
  let F := terminalMassPairing ε l u rank z g
  let G := ∫ x in terminalMassBox l u, g x
  let A := ∑ j : MeshIdx, mass j • val j
  let B := ∑ j : MeshIdx, vol j • val j
  have hd := terminalMeshSites_disjoint hε l u m hm hlu
  have hsum (f : Site d → ℂ) :
      (∑ x ∈ terminalMassSites ε l u, f x) = ∑ j : MeshIdx, ∑ x ∈ terminalMassSites ε (lo j) (hi j), f x := by
    rw [← terminalMeshSites_cover hε l u m hm hlu]
    exact Finset.sum_biUnion (fun x _ y _ hxy => hd hxy)
  have hmass : ∑ j : MeshIdx, mass j = terminalBoxMass ε l u rank z := by
    simp only [mass,terminalBoxMass_eq_sum]
    rw [← terminalMeshSites_cover hε l u m hm hlu, Finset.sum_biUnion (fun x _ y _ hxy => hd hxy)]
  have hFA : ‖F-A‖ ≤ δ * terminalBoxMass ε l u rank z := by
    change ‖(∑ x ∈ terminalMassSites ε l u, w x • g (terminalMassMeshPoint ε x)) - A‖ ≤ _
    rw [hsum, ← hmass,Finset.mul_sum]
    simp only [A,mass,terminalBoxMass_eq_sum,Finset.sum_smul, ← Finset.sum_sub_distrib, w, ← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    refine (norm_sum_le _ _).trans ?_
    simp only [mass,terminalBoxMass_eq_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (terminalMassAtom_nonneg hε rank z x),mul_comm δ]
    exact mul_le_mul_of_nonneg_left
      (hosc j _ ((mem_terminalMassSites hε _ _ x).1 hx)) (terminalMassAtom_nonneg hε rank z x)
  have hGB : ‖G-B‖ ≤ δ * terminalMassBoxVolume l u := by
    have hInt (j : MeshIdx) : IntegrableOn g (terminalMassMeshBox l u m j) :=
      hg.mono_set (terminalMassMeshBox_subset l u m hm hlu j)
    have hG : G = ∑ j : MeshIdx, ∫ x in terminalMassMeshBox l u m j, g x := by
      unfold G
      rw [← terminalMassMeshBox_cover l u m hm hlu]
      exact integral_iUnion_fintype (terminalMassMeshBox_measurableSet l u m)
        (terminalMassMeshBox_disjoint l u m hm hlu) hInt
    rw [hG]
    unfold B
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← terminalMeshBoxVolumes_sum l u m hm hlu,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let ν := volume.restrict (terminalMassMeshBox l u m j)
    have hmj : (ν.real univ) = vol j := by
      rw [show ν = volume.restrict (terminalMassMeshBox l u m j) from rfl,measureReal_restrict_apply_univ]
      exact terminalMassBox_measureReal _ _ (fun i => (terminalMassMeshBox_ordered l u m hm hlu j i).le)
    haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
      change volume (terminalMassBox (lo j) (hi j)) ≠ ∞
      rw [terminalMassBox_volume _ _ (fun i => (terminalMassMeshBox_ordered l u m hm hlu j i).le)]
      exact ENNReal.ofReal_ne_top)
    change ‖(∫ x, g x ∂ν) - vol j • val j‖ ≤ δ * vol j
    rw [← hmj, ← integral_const, ← integral_sub (hInt j) (integrable_const _)]
    exact norm_integral_le_of_norm_le_const
      (ae_restrict_mem (μ := volume) (terminalMassMeshBox_measurableSet l u m j) |>.mono (hosc j))
  have hAB : ‖A-ρ • B‖ ≤ R * ∑ j : MeshIdx, |mass j - ρ * vol j| := by
    simp only [A,B,Finset.smul_sum,smul_smul,← Finset.sum_sub_distrib,← sub_smul,Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,Real.norm_eq_abs,mul_comm R]
    exact mul_le_mul_of_nonneg_left (hR j) (abs_nonneg _)
  change ‖F-ρ • G‖ ≤ _
  have he : F-ρ • G = (F-A) + (A-ρ • B) + ρ • (B-G) := by
    rw [smul_sub]
    abel
  rw [he]
  refine ((norm_add_le ((F-A)+(A-ρ • B)) (ρ • (B-G))).trans
    (add_le_add_left (norm_add_le (F-A) (A-ρ • B)) _)).trans ?_
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg hρ,norm_sub_rev B G]
  have hh := add_le_add (add_le_add hFA hAB) (mul_le_mul_of_nonneg_left hGB hρ)
  exact hh.trans_eq (by ring)

open scoped unitInterval

theorem terminalBoxMass_integrable (p ε : ℝ) (rate : I) (l u : Space d) (rank : State d → ℕ) :
    Integrable (terminalBoxMass ε l u rank) (doubleSourceSampleLaw d p rate) := by
  have : IsProbabilityMeasure (doubleSourceSampleLaw d p rate) := by
    unfold doubleSourceSampleLaw cutSampleLaw latticeCutLaw commonSignLaw
    infer_instance
  unfold terminalBoxMass terminalBoxMassDirection
  exact integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun x _ =>
    (integrable_const (4 : ℝ)).indicator (measurableSet_doubleSourceEvent (x,(i,true)) rank)).const_mul _

/-- Preserve the exact original cut and shared signs when testing
against the signed hierarchical sample. -/
theorem rootedTerminalBoxMass_L1_tendsto {b : ℕ} [NeZero b] (hd : 2 < d) (p : ℝ) (v : Port d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j < u j)
    (rank : State d → ℕ) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    Tendsto (fun k => ∫ z : RootedSignedSample b d,
      |terminalBoxMass (ε k) l u rank (rootedDoubleSourceProjection z) -
        ((d : ℝ)*terminalEscapeDensity p v)*terminalMassBoxVolume l u|
        ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate
  refine (terminalBoxMass_L1_tendsto hd p v ε hε hle hlim l u hlu rank).congr ?_
  intro k
  let f := fun z => |terminalBoxMass (ε k) l u rank z - ((d : ℝ)*terminalEscapeDensity p v)*terminalMassBoxVolume l u|
  have hf : Measurable f := by
    unfold f
    exact continuous_abs.measurable.comp
      ((measurable_terminalBoxMass (ε k) l u rank).sub measurable_const)
  have hp := rootedDoubleSourceProjection_preserves (b := b) (d := d) p (rate k)
  change (∫ y, f y ∂doubleSourceSampleLaw d p (rate k)) =
    ∫ z, f (rootedDoubleSourceProjection z) ∂rootedSignedLaw b d p (rate k)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

/-- The block replacement for a random field on the actual signed
hierarchy. The random field may use the cuts, signs, and matching
table that also define the empirical mass. The error allowance
covers the cell mesh term in the spatial oscillation estimate. -/
theorem rootedTerminalMassPairing_L1_tendsto {b : ℕ} [NeZero b] (hd : 2 < d)
    (p : ℝ) (v : Port d) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j < u j)
    (rank : State d → ℕ)
    (g : ℕ → RootedSignedSample b d → Space d → ℂ)
    (hg : ∀ k z, Measurable (g k z))
    (R L : ℝ) (hR0 : 0 ≤ R) (hL : 0 ≤ L)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ k z x, x ∈ terminalMassBox l u → ‖g k z x‖ ≤ R)
    (hosc : ∀ k z x y, x ∈ terminalMassBox l u → y ∈ terminalMassBox l u →
      ‖g k z x - g k z y‖ ≤ L * dist x y + e k) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    Tendsto (fun k => ∫ z : RootedSignedSample b d,
      ‖terminalMassPairing (ε k) l u rank (rootedDoubleSourceProjection z) (g k z) -
        ((d : ℝ)*terminalEscapeDensity p v) • (∫ x in terminalMassBox l u, g k z x)‖
        ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate
  let μ k := rootedSignedLaw b d p (rate k)
  let ρ := (d : ℝ)*terminalEscapeDensity p v
  let V := terminalMassBoxVolume l u
  let M (k : ℕ) (z : RootedSignedSample b d) :=
    terminalBoxMass (ε k) l u rank (rootedDoubleSourceProjection z)
  let error (k : ℕ) (z : RootedSignedSample b d) :=
    ‖terminalMassPairing (ε k) l u rank (rootedDoubleSourceProjection z) (g k z) -
      ρ • (∫ x in terminalMassBox l u, g k z x)‖
  have hρ : 0 ≤ ρ := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hV : 0 ≤ V := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hlu i).le
  have hM := rootedTerminalBoxMass_L1_tendsto (b := b) hd p v ε hε hle hlim l u hlu rank
  have hMI (k : ℕ) (a c : Space d) :
      Integrable (fun z => terminalBoxMass (ε k) a c rank (rootedDoubleSourceProjection z)) (μ k) :=
    (rootedDoubleSourceProjection_preserves (b := b) (d := d) p (rate k)).integrable_comp_of_integrable
      (terminalBoxMass_integrable p (ε k) (rate k) a c rank)
  have hprob (k : ℕ) : IsProbabilityMeasure (μ k) := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  apply tendsto_order.2
  refine ⟨fun x hx => Eventually.of_forall fun k => hx.trans_le (integral_nonneg fun _ => norm_nonneg _),?_⟩
  intro η hη
  obtain ⟨m,hm⟩ := exists_nat_gt (L*‖u-l‖*(2*ρ*V)/η)
  have hmR : 0 < (m : ℝ) := (by positivity : 0 ≤ L*‖u-l‖*(2*ρ*V)/η).trans_lt hm
  have hmN : 0 < m := by exact_mod_cast hmR
  let lo := meshLo l u m
  let hi := meshHi l u m
  let MeshIdx := Fin d → Fin m
  let δ k := L*(‖u-l‖ / m)+e k
  let H (j : MeshIdx) (k : ℕ) (z : RootedSignedSample b d) :=
    |terminalBoxMass (ε k) (lo j) (hi j) rank (rootedDoubleSourceProjection z) -
      ρ * terminalMassBoxVolume (lo j) (hi j)|
  have hδ : Tendsto δ atTop (𝓝 (L*(‖u-l‖ / m))) :=
    by simpa only [add_zero] using he.const_add (L*(‖u-l‖ / m))
  have Hlim (j : MeshIdx) : Tendsto (fun k => ∫ z, H j k z ∂μ k) atTop (𝓝 0) :=
    rootedTerminalBoxMass_L1_tendsto hd p v ε hε hle hlim (lo j) (hi j)
      (terminalMassMeshBox_ordered l u m hmN hlu j) rank
  have Hp (k : ℕ) (j : MeshIdx) : Integrable (H j k) (μ k) := by
    have := hprob k
    exact ((hMI k (lo j) (hi j)).sub (integrable_const _)).abs
  have hUpper (k : ℕ) : (∫ z, error k z ∂μ k) ≤
      δ k * ((∫ z, |M k z - ρ*V| ∂μ k) + 2*ρ*V) +
      R * ∑ j : MeshIdx, ∫ z, H j k z ∂μ k := by
    have := hprob k
    let upper (z : RootedSignedSample b d) := δ k * (|M k z - ρ*V|+2*ρ*V) +
      R * ∑ j : MeshIdx, H j k z
    have hMI' : Integrable (fun z => |M k z - ρ*V|) (μ k) :=
      ((hMI k l u).sub (integrable_const _)).abs
    have hSI := integrable_finsetSum (Finset.univ : Finset MeshIdx) (fun j _ => Hp k j)
    have hU : Integrable upper (μ k) :=
      ((hMI'.add (integrable_const _)).const_mul _).add (hSI.const_mul _)
    have hpt (z : RootedSignedSample b d) : error k z ≤ upper z := by
      have hj (j : MeshIdx) : lo j ∈ terminalMassBox l u :=
        terminalMassMeshBox_subset l u m hmN hlu j (fun i =>
          ⟨le_rfl,terminalMassMeshBox_ordered l u m hmN hlu j i⟩)
      have hG : IntegrableOn (g k z) (terminalMassBox l u) := by
        change Integrable (g k z) (volume.restrict (terminalMassBox l u))
        haveI : IsFiniteMeasure (volume.restrict (terminalMassBox l u)) :=
          isFiniteMeasure_restrict.mpr (by rw [terminalMassBox_volume l u fun i => (hlu i).le]; finiteness)
        exact Integrable.of_bound (hg k z).aestronglyMeasurable R
          ((ae_restrict_mem (μ := volume) (terminalMassBox_measurableSet l u)).mono (hbound k z))
      have ho (j : MeshIdx) (x : Space d) (hx : x ∈ terminalMassMeshBox l u m j) :
          ‖g k z x-g k z (lo j)‖ ≤ δ k :=
        (hosc k z x (lo j) (terminalMassMeshBox_subset l u m hmN hlu j hx) (hj j)).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (terminalMassMeshBox_dist_corner l u m hmN hlu j x hx) hL) _)
      have hh := terminalMassPairing_mesh_bound (ε k) (hε k) l u hlu m hmN rank
        (rootedDoubleSourceProjection z) (g k z) ρ R (δ k) hρ hG
        (fun j => hbound k z (lo j) (hj j)) ho
      have hδk : 0 ≤ δ k := by
        let j : MeshIdx := fun _ => ⟨0,hmN⟩
        have hn := ho j (lo j) (fun i => ⟨le_rfl,terminalMassMeshBox_ordered l u m hmN hlu j i⟩)
        simpa only [sub_self,norm_zero] using hn
      refine hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hδk) _)
      change M k z + ρ * V ≤ |M k z - ρ * V| + 2 * ρ * V
      linarith only [le_abs_self (M k z - ρ*V)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hU
      (Eventually.of_forall hpt)).trans_eq ?_
    have hplus : Integrable (fun z => |M k z - ρ*V| + 2*ρ*V) (μ k) :=
      hMI'.add (integrable_const _)
    have hleft : Integrable (fun z => δ k * (|M k z - ρ*V|+2*ρ*V)) (μ k) := hplus.const_mul _
    have hright : Integrable (fun z => R * ∑ j, H j k z) (μ k) := hSI.const_mul _
    unfold upper
    rw [integral_add hleft hright,
      integral_const_mul,integral_const_mul,integral_add hMI' (integrable_const (2*ρ*V)),
      integral_finsetSum _ (fun j _ => Hp k j)]
    simp [measureReal_def]
  have hsum := tendsto_finsetSum (Finset.univ : Finset MeshIdx) (fun j _ => Hlim j)
  have hMajor : Tendsto (fun k => δ k * ((∫ z, |M k z - ρ*V| ∂μ k) + 2*ρ*V) +
      R * ∑ j : MeshIdx, ∫ z, H j k z ∂μ k) atTop (𝓝 ((L*(‖u-l‖/m))*(2*ρ*V))) := by
    simpa only [zero_add,Finset.sum_const_zero,mul_zero,add_zero] using
      (hδ.mul (hM.add_const (2*ρ*V))).add (hsum.const_mul R)
  have hsmall : (L*(‖u-l‖/m))*(2*ρ*V) < η := by
    have hh := (div_lt_iff₀ hη).mp hm
    calc
      _ = (L*‖u-l‖*(2*ρ*V))/m := by ring
      _ < η := (div_lt_iff₀ hmR).2 (by simpa only [mul_comm η (m : ℝ)] using hh)
  filter_upwards [(tendsto_order.mp hMajor).2 η hsmall] with k hk
  exact (hUpper k).trans_lt hk

end
end LorentzMirror.Homogenization
