module

public import Lorentz.Exposure
public import Lorentz.LocalCounts.TerminalPaths
public import Lorentz.RouteInverse

@[expose] public section

namespace Lorentz.Exposure

open Function MeasureTheory
open scoped ENNReal

/-- Lattice centers for the test squares at a fixed dyadic scale. -/
def entranceCellCenter (origin : Vertex) (step : ℕ) (cell : Vertex) : Vertex :=
  (origin.1 + (step : ℤ) * cell.1, origin.2 + (step : ℤ) * cell.2)

/-- The fixed list of possible witness cells recovered from the modified
arrival site. The radius is measured in cell units. -/
def entranceCandidateCells (origin : Vertex) (step radius : ℕ) (arriving : Dart) : Finset Vertex :=
  square (((arriving.head.1 - origin.1) / (step : ℤ)),
    ((arriving.head.2 - origin.2) / (step : ℤ))) radius

private theorem cell_index_near_quotient {t i a r : ℤ} (ht : 0 < t)
    (hlo : a - t * r ≤ t * i) (hhi : t * i ≤ a + t * r) :
    a / t - r ≤ i ∧ i ≤ a / t + r := by
  have hsplit := Int.mul_ediv_add_emod a t
  have hr0 := Int.emod_nonneg a ht.ne'
  have hr1 := Int.emod_lt_of_pos a ht
  constructor
  · by_contra! h
    have hi : i ≤ a / t - r - 1 := by omega
    have hm := mul_le_mul_of_nonneg_left hi ht.le
    nlinarith only [hm, hsplit, hlo, hr0, ht]
  · by_contra! h
    have hi : a / t + r + 1 ≤ i := by omega
    have hm := mul_le_mul_of_nonneg_left hi ht.le
    nlinarith only [hm, hsplit, hhi, hr1]

theorem mem_entranceCandidateCells {origin cell : Vertex} {step radius : ℕ}
    {arriving : Dart} (hstep : 0 < step)
    (h : arriving.head ∈ square (entranceCellCenter origin step cell) (step * radius)) :
    cell ∈ entranceCandidateCells origin step radius arriving := by
  simp only [entranceCandidateCells, mem_square]
  simp only [entranceCellCenter, mem_square, Nat.cast_mul] at h
  have ht : 0 < (step : ℤ) := by exact_mod_cast hstep
  have hx := cell_index_near_quotient (r := (radius : ℤ)) ht
    (show arriving.head.1 - origin.1 - (step : ℤ) * radius ≤ (step : ℤ) * cell.1 by linarith [h.2.1])
    (show (step : ℤ) * cell.1 ≤ arriving.head.1 - origin.1 + (step : ℤ) * radius by linarith [h.1])
  have hy := cell_index_near_quotient (r := (radius : ℤ)) ht
    (show arriving.head.2 - origin.2 - (step : ℤ) * radius ≤ (step : ℤ) * cell.2 by linarith [h.2.2.2])
    (show (step : ℤ) * cell.2 ≤ arriving.head.2 - origin.2 + (step : ℤ) * radius by linarith [h.2.2.1])
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem entranceCandidateCells_card (origin : Vertex) (step radius : ℕ) (arriving : Dart) :
    (entranceCandidateCells origin step radius arriving).card = (2 * radius + 1) ^ 2 := by
  unfold entranceCandidateCells square
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, pow_two]
  congr 1 <;> omega

/-- In the radius-eight local test only 289 cells need be tried for a
modified first active arrival. This bound is independent of the scale. -/
theorem entranceCellAmbiguity {origin : Vertex} {step : ℕ} (hstep : 0 < step)
    (arriving : Dart) (candidates : Finset Vertex)
    (h : ∀ cell ∈ candidates,
      arriving.head ∈ square (entranceCellCenter origin step cell) (step * 8)) :
    candidates.card ≤ 289 := by
  calc
    _ ≤ (entranceCandidateCells origin step 8 arriving).card :=
      Finset.card_le_card fun cell hc ↦ mem_entranceCandidateCells hstep (h cell hc)
    _ = _ := by norm_num [entranceCandidateCells_card]

/-- Untouched tiles keep their complete nomination kernel, including the
empty outcome. -/
theorem NominationTile.mass_congr_on_sites (tile : NominationTile) (q : ℝ)
    (c : ℝ≥0∞) (old new : Config)
    (h : ∀ x ∈ tile.sites, old x = new x) (n : Option Vertex) :
    tile.mass q c old n = tile.mass q c new n := by
  have hchoices := tile.choices_congr h
  have hsite : ∀ x, tile.siteMass q c old x = tile.siteMass q c new x := by
    intro x
    unfold siteMass
    rw [← hchoices]
    split
    · rename_i hx
      rw [h x (tile.choices_subset old hx)]
    · rfl
  cases n with
  | none => simp only [mass, emptyMass, hsite]
  | some x => exact hsite x

private theorem one_le_finiteEnergy (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (1 : ℝ≥0∞) ≤ finiteEnergy q := by
  let w := ENNReal.ofReal (min (1 - q) (q / 2))
  have hw0 : w ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (lt_min (sub_pos.mpr hq.2) (half_pos hq.1))).ne'
  have hw1 : w ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    change ENNReal.ofReal (min (1 - q) (q / 2)) ≤ ENNReal.ofReal 1
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith [hq.1]))
  calc
    _ = w⁻¹ * w := (ENNReal.inv_mul_cancel hw0 ENNReal.ofReal_ne_top).symm
    _ ≤ w⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

/-- Input mass of one reconstructed physical field, summed over all restored
nominations. Cleared centers are distinct. Thus up to two switches give
the factor 4 times the square of the physical finite-energy factor. -/
theorem entrance_restored_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (old new : Config)
    (sites changes : Finset Vertex) (cleared : Finset ι) (tile : ι → NominationTile)
    (keep : ι → Option Vertex) (restored : ι → Finset (Option Vertex))
    (hchanges : changes ⊆ sites) (hc : changes.card ≤ 2) (hn : cleared.card ≤ 2)
    (hagree : ∀ x ∉ changes, old x = new x)
    (hkeep : ∀ i ∉ cleared, Disjoint (tile i).sites changes)
    (hsub : ∀ i ∈ cleared, restored i ⊆ insert none ((tile i).sites.image some))
    (hold : ∀ i ∈ cleared, (∑ x ∈ (tile i).sites, (tile i).siteMass q c old x) ≤ 1)
    (hnew : ∀ i ∈ cleared, (∑ x ∈ (tile i).sites, (tile i).siteMass q c new x) ≤ 1 / 2) :
    iidLaw q hq (patternCylinder sites old) *
      (∏ i ∈ Finset.univ \ cleared, (tile i).mass q c old (keep i)) *
      (∏ i ∈ cleared, ∑ x ∈ restored i, (tile i).mass q c old x) ≤
      4 * finiteEnergy q ^ 2 *
        (iidLaw q hq (patternCylinder sites new) *
          ∏ i, (tile i).mass q c new (if i ∈ cleared then none else keep i)) := by
  classical
  let P (ω : Config) := iidLaw q hq (patternCylinder sites ω)
  let U := Finset.univ \ cleared
  let R := ∏ i ∈ cleared, (tile i).mass q c new none
  let K := ∏ i ∈ U, (tile i).mass q c new (keep i)
  have hphys : P old ≤ finiteEnergy q ^ 2 * P new :=
    (patternCylinder_le_finiteEnergy q hq sites changes old new hagree hchanges).trans
      (mul_le_mul' (pow_le_pow_right₀ (one_le_finiteEnergy q hq) hc) le_rfl)
  have hnom : (∏ i ∈ cleared, ∑ x ∈ restored i, (tile i).mass q c old x) ≤ 4 * R :=
    (restoredMass_product_le cleared tile q c old new restored hsub hold hnew).trans
      (by
        have hh : (2 : ℝ≥0∞) ^ cleared.card ≤ 4 := by
          calc
            _ ≤ (2 : ℝ≥0∞) ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = _ := by norm_num
        gcongr)
  have hk : (∏ i ∈ U, (tile i).mass q c old (keep i)) = K := by
    apply Finset.prod_congr rfl
    intro i hi
    apply NominationTile.mass_congr_on_sites
    intro x hx
    exact hagree x (fun hx' ↦ Finset.disjoint_left.mp
      (hkeep i (Finset.mem_sdiff.mp hi).2) hx hx')
  have hnewFactors :
      (∏ i, (tile i).mass q c new (if i ∈ cleared then none else keep i)) = K * R := by
    have hUnion : U ∪ cleared = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    conv_lhs => rw [← hUnion, Finset.prod_union disjoint_sdiff_self_left]
    rw [show (∏ i ∈ U, (tile i).mass q c new (if i ∈ cleared then none else keep i)) = K by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]]
    rw [show (∏ i ∈ cleared, (tile i).mass q c new (if i ∈ cleared then none else keep i)) = R by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_left hi]]
  rw [hnewFactors, hk]
  calc
    _ ≤ (finiteEnergy q ^ 2 * P new) * K * (4 * R) := by
      gcongr
    _ = _ := by dsimp [P]; ac_rfl

/-- Clearing affected nominations cannot create activity. The separation
tests depend only on the clocks. At every retained nominee the short-return
search reads only sites away from the changed pairings. -/
theorem sampledActive_clear_iff {ι : Type*} [DecidableEq ι]
    (lifetime : ι → ℝ) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (z : ι → ℝ)
    (S s α : ℝ) (nomination : ι → Option Vertex) (inside : Set Vertex)
    (old new : Config) (changes : Finset Vertex) (cleared : Finset ι) (i : ι)
    (hagree : ∀ y ∉ changes, old y = new y)
    (hmiss : i ∉ cleared → Eligible lifetime distance g z S s i →
      ∀ x ∈ inside, nomination i = some x → ∀ y ∈ inside, y ≠ x →
        dist x.toPoint y.toPoint ≤ α * (g s * Real.exp (-z i)) → y ∉ changes) :
    SampledActive lifetime distance g z S s α
      (fun j ↦ if j ∈ cleared then none else nomination j) new inside i ↔
      i ∉ cleared ∧ SampledActive lifetime distance g z S s α nomination old inside i := by
  classical
  unfold SampledActive
  by_cases hi : i ∈ cleared
  · simp [hi]
  · simp only [hi, not_false_eq_true, true_and]
    apply and_congr_right
    intro he
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hn
    rw [shortReturn_iff_in_ball new x, shortReturn_iff_in_ball old x]
    apply not_congr
    exact ReturnWithin.congr fun y hy hyx ↦ (hagree y (hmiss hi he x hx hn y hy.1 hyx hy.2)).symm

/-- Every changed site within a retained nominee's inspection ball would
force clearing that center under the source's radius rule. -/
theorem changed_outside_retained_inspection {center nominee changed : Point}
    {d ball proximity α : ℝ} (hd : 0 ≤ d)
    (hnear : dist center nominee ≤ d)
    (hball : ball ≤ α * proximity)
    (hretain : 2 * d + 2 + α * proximity < dist center changed) :
    ball < dist nominee changed := by
  have ht := dist_triangle center nominee changed
  linarith

/-- Number of steps from the first dart to the last dart of a spliced wire. -/
noncomputable def WireEnd.stopIndex {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) : ℕ :=
  if h : a.dart.head ∈ spliceInterior inside active then
    (CutStub.mk a.dart h a.atStop).exitIndex ω
  else 0

theorem WireEnd.head_before_stopIndex {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) {n : ℕ} (hn : n < a.stopIndex ω) :
    ((successor ω)^[n] a.dart).head ∈ spliceInterior inside active := by
  classical
  unfold stopIndex at hn
  split at hn
  · exact CutStub.head_before_exitIndex _ _ hn
  · omega

theorem WireEnd.lastDart_eq_at_stopIndex {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) :
    a.lastDart ω = (successor ω)^[a.stopIndex ω] a.dart := by
  classical
  unfold lastDart stopIndex
  split <;> simp [*]

/-- Hitting a core before either plane activity or departure from the
auxiliary square. The witness is indexed by its oriented inward dart. -/
def reachesCore {auxiliary : Finset Vertex} (stub : CutStub auxiliary)
    (ω : Config) (core : Set Vertex) (planeActive : Set Vertex) : Prop :=
  ∃ n, ((successor ω)^[n] stub.dart).head ∈ core ∧
    ∀ k ≤ n, ((successor ω)^[k] stub.dart).head ∈ auxiliary ∧
      ((successor ω)^[k] stub.dart).head ∉ planeActive

/-- When the tail of the first active arrival lies in the target core,
the modified entrance reached the core on the preceding inactive step. -/
theorem reachesCore_of_firstActiveArrival_tail {outer core active : Finset Vertex}
    (start : CutStub outer) (ω : Config) (arriving : Dart) (hcore : core ⊆ outer)
    (htail : arriving.tail ∈ core) (harrive : firstActiveArrival active start ω = some arriving) :
    reachesCore start ω core active := by
  obtain ⟨n, hn, hp⟩ := firstActiveArrival_first start ω harrive
  have hpos : 0 < n := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz, iterate_zero_apply] at hn
    exact start.tail_outside (hcore (hn.symm ▸ htail))
  refine ⟨n-1, ?_, fun j hj ↦ hp j (by omega)⟩
  have he : ((successor ω)^[n-1] start.dart).head = arriving.tail := by
    have hh := congrArg Dart.tail hn
    rw [show n = n-1+1 by omega, iterate_succ_apply', successor_tail] at hh
    exact hh
  exact he ▸ htail

/-- A directed dart strictly inside a spliced wire determines its oriented
starting incidence. Parallel wires and a double visit at a vertex remain
distinct by their darts. -/
theorem WireEnd.eq_of_eq_internal_dart {inside active : Finset Vertex}
    (a b : WireEnd inside active) (ω : Config) {i j : ℕ}
    (hi : i < a.stopIndex ω) (hj : j < b.stopIndex ω)
    (h : (successor ω)^[i] a.dart = (successor ω)^[j] b.dart) : a = b := by
  let ca : CutStub (spliceInterior inside active) :=
    ⟨a.dart, by simpa using a.head_before_stopIndex ω (n := 0) (by omega), a.atStop⟩
  let cb : CutStub (spliceInterior inside active) :=
    ⟨b.dart, by simpa using b.head_before_stopIndex ω (n := 0) (by omega), b.atStop⟩
  have hia : i ≤ ca.exitIndex ω := by
    have he : a.stopIndex ω = ca.exitIndex ω := by simp [stopIndex, ca, ca.head_inside]
    rw [← he]
    exact hi.le
  have hjb : j ≤ cb.exitIndex ω := by
    have he : b.stopIndex ω = cb.exitIndex ω := by simp [stopIndex, cb, cb.head_inside]
    rw [← he]
    exact hj.le
  have ha := recoverLocalStub_eq ω ca hia
  have hb := recoverLocalStub_eq ω cb hjb
  change recoverLocalStub (spliceInterior inside active) ω ((successor ω)^[i] a.dart) = some ca at ha
  change recoverLocalStub (spliceInterior inside active) ω ((successor ω)^[j] b.dart) = some cb at hb
  rw [h, hb] at ha
  exact WireEnd.dart_injective (congrArg CutStub.dart (Option.some.inj ha).symm)

/-- Take the last entrance into the auxiliary square before reaching its
core along the wire. The visited portion lies in the original inactive
interior and therefore misses every plane-active site. The auxiliary square
need not be contained in the original cut. -/
theorem WireEnd.exists_last_entrance {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) (auxiliary : Finset Vertex)
    (core planeActive : Set Vertex) (hcore : core ⊆ auxiliary)
    (hcut : ∀ x ∈ spliceInterior inside active, x ∉ planeActive)
    {j : ℕ} (hj : j < a.stopIndex ω)
    (hinner : ((successor ω)^[j] a.dart).head ∈ core)
    (hout : ∃ k < j, ((successor ω)^[k] a.dart).head ∉ auxiliary) :
    ∃ (stub : CutStub auxiliary) (i : ℕ), i ≤ j ∧
      stub.dart = (successor ω)^[i] a.dart ∧ reachesCore stub ω core planeActive := by
  classical
  let outside := (Finset.range j).filter fun k ↦ ((successor ω)^[k] a.dart).head ∉ auxiliary
  have hnonempty : outside.Nonempty := by
    obtain ⟨k, hk, hn⟩ := hout
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hn⟩⟩
  let k := outside.max' hnonempty
  have hk := Finset.mem_filter.mp (outside.max'_mem hnonempty)
  have hkj : k < j := Finset.mem_range.mp hk.1
  have hstay (l : ℕ) (hkl : k < l) (hlj : l ≤ j) :
      ((successor ω)^[l] a.dart).head ∈ auxiliary := by
    by_cases he : l = j
    · rw [he]
      exact hcore hinner
    · by_contra! hn
      have hl : l ∈ outside := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
      exact (not_le_of_gt hkl) (outside.le_max' l hl)
  let entry : CutStub auxiliary :=
    ⟨(successor ω)^[k + 1] a.dart, hstay (k + 1) (by omega) (by omega),
      by rw [iterate_succ_apply', successor_tail]; exact hk.2⟩
  refine ⟨entry, k + 1, by omega, rfl, j - (k + 1), ?_, ?_⟩
  · change ((successor ω)^[j - (k + 1)] ((successor ω)^[k + 1] a.dart)).head ∈ core
    rwa [← iterate_add_apply, show j - (k + 1) + (k + 1) = j by omega]
  · intro l hl
    change ((successor ω)^[l] ((successor ω)^[k + 1] a.dart)).head ∈ auxiliary ∧
      ((successor ω)^[l] ((successor ω)^[k + 1] a.dart)).head ∉ planeActive
    rw [← iterate_add_apply]
    exact ⟨hstay _ (by omega) (by omega), hcut _ (a.head_before_stopIndex ω (by omega))⟩

noncomputable def coreEntranceStarts (auxiliary : Finset Vertex)
    (ω : Config) (core planeActive : Set Vertex) : Finset (CutStub auxiliary) := by
  classical
  exact Finset.univ.filter fun a ↦ reachesCore a ω core planeActive

/-- The last-entrance assignment is injective on oriented wires. The input
condition says to follow the wire toward the selected endpoint, with a
vertex in the core before the stop and an earlier vertex outside the
auxiliary square. -/
theorem wireEnds_card_le_coreEntranceStarts {inside active : Finset Vertex}
    (ends : Finset (WireEnd inside active)) (ω : Config) (auxiliary : Finset Vertex)
    (core planeActive : Set Vertex) (hcore : core ⊆ auxiliary)
    (hcut : ∀ x ∈ spliceInterior inside active, x ∉ planeActive)
    (hreach : ∀ a ∈ ends, ∃ j < a.stopIndex ω, ((successor ω)^[j] a.dart).head ∈ core ∧
      ∃ k < j, ((successor ω)^[k] a.dart).head ∉ auxiliary) :
    ends.card ≤ (coreEntranceStarts auxiliary ω core planeActive).card := by
  classical
  have hentry (a : ends) : ∃ (stub : CutStub auxiliary) (i : ℕ),
      i < a.val.stopIndex ω ∧ stub.dart = (successor ω)^[i] a.val.dart ∧
      reachesCore stub ω core planeActive := by
    obtain ⟨j, hj, hi, ho⟩ := hreach a a.property
    obtain ⟨stub, i, hij, he, hr⟩ :=
      a.val.exists_last_entrance ω auxiliary core planeActive hcore hcut hj hi ho
    exact ⟨stub, i, hij.trans_lt hj, he, hr⟩
  choose entry i hi he hr using hentry
  have hInj : Injective entry := by
    intro a b hab
    have hh := congrArg CutStub.dart hab
    rw [he a, he b] at hh
    exact Subtype.ext (a.val.eq_of_eq_internal_dart b.val ω (hi a) (hi b) hh)
  rw [← Finset.card_attach (s := ends)]
  exact Finset.card_le_card_of_injOn entry (fun a _ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hr a⟩) hInj.injOn

theorem WireEnd.trace_eq_prefix {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) :
    a.trace ω = dartPrefix ω a.dart (a.stopIndex ω) := by
  classical
  unfold trace stopIndex
  split
  · rfl
  · simp [dartPrefix, List.ofFn_succ]

private theorem dart_tail_in_enlarged_square {e : Dart} {c : Vertex} {r : ℕ}
    (h : e.head ∈ square c r) : e.tail ∈ square c (r + 1) := by
  rcases e with ⟨x, dir⟩
  cases dir <;>
    simp only [Dart.head, Direction.step, Prod.fst_add, Prod.snd_add, mem_square,
      Nat.cast_add, Nat.cast_one] at h ⊢ <;> omega

theorem CutStub.tail_mem_enlarged_square {c : Vertex} {r : ℕ} (a : CutStub (square c r)) :
    a.dart.tail ∈ square c (r + 1) :=
  dart_tail_in_enlarged_square a.head_inside

theorem WireEnd.lastDart_head_mem_enlarged_square {active : Finset Vertex}
    {c : Vertex} {r : ℕ} (a : WireEnd (square c r) active) (ω : Config) :
    (a.lastDart ω).head ∈ square c (r + 1) := by
  rcases a.lastDart_crossesOrInside ω with h | h
  · have hr : (a.lastDart ω).reverse.head ∈ square c r := by
      simpa only [Dart.head_reverse] using h
    exact dart_tail_in_enlarged_square hr
  · exact square_mono c (Nat.le_succ r) h

/-- Coordinate bounds for every interpolated point on a bond whose endpoints
are in the same closed lattice square. -/
private theorem dart_point_square_bounds {e : Dart} {c : Vertex} {r : ℕ}
    (htail : e.tail ∈ square c r) (hhead : e.head ∈ square c r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (c.1 : ℝ) - r ≤ (e.point t).1 ∧ (e.point t).1 ≤ (c.1 : ℝ) + r ∧
      (c.2 : ℝ) - r ≤ (e.point t).2 ∧ (e.point t).2 ≤ (c.2 : ℝ) + r := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := (mem_square _ _ _).mp htail
  obtain ⟨hx0', hx1', hy0', hy1'⟩ := (mem_square _ _ _).mp hhead
  have htx0 : (c.1 : ℝ) - r ≤ e.tail.1 := by exact_mod_cast hx0
  have htx1 : (e.tail.1 : ℝ) ≤ (c.1 : ℝ) + r := by exact_mod_cast hx1
  have hty0 : (c.2 : ℝ) - r ≤ e.tail.2 := by exact_mod_cast hy0
  have hty1 : (e.tail.2 : ℝ) ≤ (c.2 : ℝ) + r := by exact_mod_cast hy1
  have hhx0 : (c.1 : ℝ) - r ≤ e.head.1 := by exact_mod_cast hx0'
  have hhx1 : (e.head.1 : ℝ) ≤ (c.1 : ℝ) + r := by exact_mod_cast hx1'
  have hhy0 : (c.2 : ℝ) - r ≤ e.head.2 := by exact_mod_cast hy0'
  have hhy1 : (e.head.2 : ℝ) ≤ (c.2 : ℝ) + r := by exact_mod_cast hy1'
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  simp only [Dart.point, Vertex.toPoint, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left htx0 hs, mul_le_mul_of_nonneg_left hhx0 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left htx1 hs, mul_le_mul_of_nonneg_left hhx1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hty0 hs, mul_le_mul_of_nonneg_left hhy0 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hty1 hs, mul_le_mul_of_nonneg_left hhy1 ht.1]

private theorem euclideanDistance_le_sum_abs (p q : Point) :
    euclideanDistance p q ≤ |p.1 - q.1| + |p.2 - q.2| := by
  rw [euclideanDistance, Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  rw [← sq_abs (p.1 - q.1), ← sq_abs (p.2 - q.2)]
  nlinarith only [mul_nonneg (abs_nonneg (p.1 - q.1)) (abs_nonneg (p.2 - q.2))]

theorem wire_span_le_of_heads_in_square {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) (c : Vertex) (r : ℕ)
    {u v span : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hspan : a.hasSpan ω u v span)
    (hheads : ∀ i ≤ a.stopIndex ω, ((successor ω)^[i] a.dart).head ∈ square c r) :
    span ≤ 4 * (r + 1 : ℕ) := by
  obtain ⟨p, hp, q, hq, hle⟩ := hspan
  rw [a.trace_eq_prefix ω] at hp hq
  have hb (z : Point) (hz : z ∈ TraceSegment.trimmedPoints
      (dartPrefix ω a.dart (a.stopIndex ω)) u v) :
      (c.1 : ℝ) - (r + 1 : ℕ) ≤ z.1 ∧ z.1 ≤ (c.1 : ℝ) + (r + 1 : ℕ) ∧
      (c.2 : ℝ) - (r + 1 : ℕ) ≤ z.2 ∧ z.2 ≤ (c.2 : ℝ) + (r + 1 : ℕ) := by
    obtain ⟨i, t, ht, rfl⟩ := hz
    have hi : i.val ≤ a.stopIndex ω := by
      have := i.isLt
      simp [dartPrefix] at this
      omega
    have hlo : 0 ≤ TraceSegment.lower u i.val := by
      unfold TraceSegment.lower
      split
      · exact hu
      · exact le_rfl
    have hup : TraceSegment.upper v (dartPrefix ω a.dart (a.stopIndex ω)).length i.val ≤ 1 := by
      unfold TraceSegment.upper
      split
      · exact hv
      · exact le_rfl
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo.trans ht.1, ht.2.trans hup⟩
    have he : (dartPrefix ω a.dart (a.stopIndex ω)).get i =
        (successor ω)^[i.val] a.dart := by
      change (List.ofFn (fun k : Fin (a.stopIndex ω + 1) ↦ (successor ω)^[k.val] a.dart))[i.val] =
        (successor ω)^[i.val] a.dart
      exact List.getElem_ofFn i.isLt
    rw [he]
    exact dart_point_square_bounds (dart_tail_in_enlarged_square (hheads _ hi))
      (square_mono c (Nat.le_succ _) (hheads _ hi)) ht'
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hb p hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hb q hq
  have hx : |p.1 - q.1| ≤ 2 * (r + 1 : ℕ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |p.2 - q.2| ≤ 2 * (r + 1 : ℕ) := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith only [hle, euclideanDistance_le_sum_abs p q, hx, hy]

/-- A long wire whose ending incidence lies near the center yields an
entrance reaching the inner half-square before any plane activity. The
extra unit in the endpoint assumption allows for a cut point on a bond. -/
theorem WireEnd.longWire_has_coreEntrance {inside active : Finset Vertex}
    (a : WireEnd inside active) (ω : Config) (c : Vertex) {r : ℕ} (hr : 4 ≤ r)
    (planeActive : Set Vertex) (hcut : ∀ x ∈ spliceInterior inside active, x ∉ planeActive)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hspan : a.hasSpan ω u v (20 * (r : ℝ)))
    (hnear : (a.lastDart ω).head ∈ square c (r / 8 + 1)) :
    ∃ (stub : CutStub (square c r)) (i : ℕ), i < a.stopIndex ω ∧
      stub.dart = (successor ω)^[i] a.dart ∧
      reachesCore stub ω (↑(square c (r / 2)) : Set Vertex) planeActive := by
  classical
  have hlast : ((successor ω)^[a.stopIndex ω] a.dart).head ∈ square c r :=
    square_mono c (by omega) (a.lastDart_eq_at_stopIndex ω ▸ hnear)
  have hfar : ∃ k < a.stopIndex ω, ((successor ω)^[k] a.dart).head ∉ square c r := by
    by_contra! hall
    have hh (k : ℕ) (hk : k ≤ a.stopIndex ω) :
        ((successor ω)^[k] a.dart).head ∈ square c r := by
      rcases lt_or_eq_of_le hk with (hlt | rfl)
      · exact hall _ hlt
      · exact hlast
    have hb := wire_span_le_of_heads_in_square a ω c r hu hv hspan hh
    have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast at hb
    linarith
  let j := a.stopIndex ω - 1
  have hj : j < a.stopIndex ω := by
    obtain ⟨k, hk, _⟩ := hfar
    dsimp [j]
    omega
  have hnear' : ((successor ω)^[j] a.dart).head ∈ square c (r / 2) := by
    have ht := dart_tail_in_enlarged_square hnear
    rw [a.lastDart_eq_at_stopIndex, show a.stopIndex ω = j + 1 by dsimp [j]; omega,
      iterate_succ_apply', successor_tail] at ht
    exact square_mono c (by omega) ht
  obtain ⟨k, hk, hko⟩ := hfar
  have hkj : k < j := by
    by_contra! hh
    have he : k = j := by dsimp [j] at *; omega
    exact hko (he ▸ square_mono c (by omega) hnear')
  obtain ⟨stub, i, hi, hd, he⟩ := a.exists_last_entrance ω (square c r)
    (↑(square c (r / 2)) : Set Vertex) planeActive (square_mono c (by omega))
    hcut hj hnear' ⟨k, hkj, hko⟩
  exact ⟨stub, i, hi.trans_lt hj, hd, he⟩

/-- The deterministic wire-to-entrance cover transfers any bound on
the covered entrance events to the event that some cut wire is long. The
law can be the finite joint exposure law. -/
theorem measure_has_longWire_le_entrance_cover {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (inside : Finset Vertex)
    (active : Ω → Finset Vertex) (field : Ω → Config) (planeActive : Ω → Set Vertex)
    (centers : Finset Vertex) {r : ℕ} (hr : 4 ≤ r)
    (hcut : ∀ σ, ∀ x ∈ spliceInterior inside (active σ), x ∉ planeActive σ)
    (hcover : ∀ σ (a : WireEnd inside (active σ)), ∃ c ∈ centers,
      (a.lastDart (field σ)).head ∈ square c (r / 8 + 1)) :
    μ.real {σ | ∃ (a : WireEnd inside (active σ)) (u v : ℝ),
        0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (field σ) u v (20 * (r : ℝ))} ≤
      ∑ c ∈ centers, μ.real {σ |
        (coreEntranceStarts (square c r) (field σ) (square c (r / 2)) (planeActive σ)).Nonempty} := by
  classical
  let bad (c : Vertex) : Set Ω := {σ |
    (coreEntranceStarts (square c r) (field σ) (square c (r / 2)) (planeActive σ)).Nonempty}
  have hsub : {σ | ∃ (a : WireEnd inside (active σ)) (u v : ℝ),
        0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (field σ) u v (20 * (r : ℝ))} ⊆ ⋃ c ∈ centers, bad c := by
    rintro σ ⟨a, u, v, hu, hv, hs⟩
    obtain ⟨c, hc, hnear⟩ := hcover σ a
    obtain ⟨stub, _, _, _, hreach⟩ := a.longWire_has_coreEntrance (field σ) c hr (planeActive σ)
      (hcut σ) hu hv hs hnear
    exact Set.mem_iUnion₂.mpr ⟨c, hc, ⟨stub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩⟩⟩
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le centers bad)

/-- The earlier traversal records its outgoing window as the orientation
of the sole leftover. The fresh traversal records both leftover stubs,
including the gap and the roles via the integrated decoder. -/
inductive EntranceLeftovers (inside : Finset Vertex)
  | earlier (leftover : CutStub inside)
  | fresh (record : Surgery.TwoSwitchRecord inside)

noncomputable def EntranceLeftovers.candidates {inside : Finset Vertex}
    (record : EntranceLeftovers inside) (output : Config) (joined : Finset Vertex) : Finset Config :=
  match record with
  | .earlier left => Surgery.oneSwitchCandidates left output joined
  | .fresh r => r.candidates output joined none

/-- Recover the joined path separately for every proposed cell. It is
computed from the modified large-square entrance, before either undo. -/
noncomputable def entranceJoined {outer : Finset Vertex} (localRegion active : Finset Vertex)
    (start : CutStub outer) (output : Config) : Option (CutStub localRegion) := do
  let arriving ← firstActiveArrival active start output
  recoverLocalStub localRegion output arriving

theorem entranceJoined_eq {outer localRegion active : Finset Vertex}
    (start : CutStub outer) (output : Config) (joined : CutStub localRegion) (i : ℕ)
    (hi : i ≤ joined.exitIndex output)
    (harrival : firstActiveArrival active start output = some ((successor output)^[i] joined.dart)) :
    entranceJoined localRegion active start output = some joined := by
  simp [entranceJoined, harrival, recoverLocalStub_eq output joined hi]

noncomputable def entranceDecodedFields {outer localRegion : Finset Vertex}
    (active : Finset Vertex) (start : CutStub outer) (output : Config)
    (record : EntranceLeftovers localRegion) : Finset Config :=
  match entranceJoined localRegion active start output with
  | none => ∅
  | some joined => record.candidates output (Surgery.terminalSites joined output)

/-- The stored leftover at the recorded window is the original route
stub when read in the restored field. -/
def EntranceLeftovers.route {inside : Finset Vertex} : EntranceLeftovers inside → CutStub inside
  | .earlier leftover => leftover
  | .fresh record => record.left

/-- Read the marked-path contact using the same search and correct old
first pairing as the field decoder. The role bit identifies the contact
with the original marked terminal path. -/
noncomputable def EntranceLeftovers.markedContactAtSites {inside : Finset Vertex}
    (record : EntranceLeftovers inside) (old output : Config) (joined : Finset Vertex) :
    Option Surgery.Arrival :=
  match record with
  | .earlier leftover => Surgery.contactWith joined (Surgery.indexedArrivals (leftover.trace output).dropLast)
  | .fresh record => do
    let first ← record.first output joined
    if record.leftIsFirstRole then record.second output first (old first.site) none else some first

noncomputable def entranceMarkedContact {outer inside : Finset Vertex}
    (active : Finset Vertex) (start : CutStub outer) (old output : Config)
    (record : EntranceLeftovers inside) : Option Surgery.Arrival := do
  let joined ← entranceJoined inside active start output
  record.markedContactAtSites old output (Surgery.terminalSites joined output)

theorem entranceDecodedFields_card_le {outer localRegion : Finset Vertex}
    (active : Finset Vertex) (start : CutStub outer) (output : Config)
    (record : EntranceLeftovers localRegion) :
    (entranceDecodedFields active start output record).card ≤ 4 := by
  unfold entranceDecodedFields
  split
  · simp
  · rename_i joined _
    cases record with
    | earlier left => exact (Surgery.oneSwitchCandidates_card_le left output _).trans (by decide)
    | fresh r => exact r.candidates_card_le output _ none

theorem entranceDecodedFields_earlier {outer localRegion active : Finset Vertex}
    (start : CutStub outer) (leftover joined : CutStub localRegion) (old : Config)
    (a : Surgery.Arrival) (p : Pairing) (i : ℕ)
    (hp : p ≠ old a.site)
    (hi : i ≤ joined.exitIndex (Surgery.switch old a.site p))
    (harrival : firstActiveArrival active start (Surgery.switch old a.site p) =
      some ((successor (Surgery.switch old a.site p))^[i] joined.dart))
    (cert : Surgery.ContactPrefix (Surgery.terminalSites joined (Surgery.switch old a.site p))
      (Surgery.indexedArrivals (leftover.trace (Surgery.switch old a.site p)).dropLast) a) :
    old ∈ entranceDecodedFields active start (Surgery.switch old a.site p) (.earlier leftover) := by
  rw [entranceDecodedFields, entranceJoined_eq start _ joined i hi harrival]
  exact Surgery.mem_oneSwitchCandidates leftover old _ a p hp cert

theorem entranceDecodedFields_fresh {outer localRegion active : Finset Vertex}
    (start : CutStub outer) (record : Surgery.TwoSwitchRecord localRegion)
    (joined : CutStub localRegion) (old output : Config) (i : ℕ)
    (hi : i ≤ joined.exitIndex output)
    (harrival : firstActiveArrival active start output = some ((successor output)^[i] joined.dart))
    (cert : Surgery.TwoSwitchCertificate record old output (Surgery.terminalSites joined output) none) :
    old ∈ entranceDecodedFields active start output (.fresh record) := by
  rw [entranceDecodedFields, entranceJoined_eq start output joined i hi harrival]
  exact cert.mem_candidates

/-- Combining switch-choice multiplicity with the nomination and physical
weight penalties, one output record receives at most the displayed weight.
Each field's input weight here is already summed over its restored
nominations. -/
theorem entrance_record_weight_le {outer localRegion : Finset Vertex}
    (active : Finset Vertex) (start : CutStub outer) (output : Config)
    (record : EntranceLeftovers localRegion) (oldFields : Finset Config)
    (weight : Config → ℝ≥0∞) (outputMass : ℝ≥0∞) (q : ℝ)
    (hsub : oldFields ⊆ entranceDecodedFields active start output record)
    (hweight : ∀ ω ∈ oldFields, weight ω ≤ 4 * finiteEnergy q ^ 2 * outputMass) :
    (∑ ω ∈ oldFields, weight ω) ≤ 16 * finiteEnergy q ^ 2 * outputMass := by
  calc
    _ ≤ ∑ _ω ∈ oldFields, 4 * finiteEnergy q ^ 2 * outputMass := Finset.sum_le_sum hweight
    _ = (oldFields.card : ℝ≥0∞) * (4 * finiteEnergy q ^ 2 * outputMass) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ≥0∞) * (4 * finiteEnergy q ^ 2 * outputMass) := by
      gcongr
      exact_mod_cast (Finset.card_le_card hsub).trans (entranceDecodedFields_card_le _ _ _ _)
    _ = (4 * 4 : ℝ≥0∞) * finiteEnergy q ^ 2 * outputMass := by ac_rfl
    _ = _ := by norm_num

/-- Enumerate actual oriented leftover records. The earlier case has one
long stub, and the fresh case has an ordered pair plus the gap and role bit. -/
noncomputable def entranceRecords {inside : Finset Vertex}
    (long : Finset (CutStub inside)) (gaps : Finset ℕ) :
    Finset (ℕ × EntranceLeftovers inside) := by
  classical
  exact ((gaps ×ˢ long).image fun a ↦ (a.1, .earlier a.2)) ∪
    ((Surgery.twoSwitchRecords long long gaps).image fun r ↦ (r.gap, .fresh r))

theorem entranceRecords_card_le {inside : Finset Vertex}
    (long : Finset (CutStub inside)) (gaps : Finset ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hlong : long.card ≤ k) (hgap : gaps.card ≤ 9) :
    (entranceRecords long gaps).card ≤ 27 * k ^ 2 := by
  classical
  have ha : (gaps ×ˢ long).card ≤ 9 * k := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul hgap hlong
  have hb := Surgery.twoSwitchRecords_card_le_of_caps long long gaps hlong hlong hgap
  have hbound : 9 * k ≤ 9 * k ^ 2 := by
    have hkk := Nat.mul_le_mul_right k hk
    rw [one_mul, ← pow_two] at hkk
    exact Nat.mul_le_mul_left 9 hkk
  unfold entranceRecords
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_image_le.trans ha) (Finset.card_image_le.trans hb)).trans
      (by nlinarith only [hbound]))

/-- The inverse weight for a *single modified start*. The cell candidates
come from its actual arriving dart. Each cell contributes only long
leftover stubs in the output, and each record contributes at most four
physical antecedents after restored nominations have been summed. -/
theorem entrance_output_inverse_weight_le {outer : Finset Vertex}
    (start : CutStub outer) (active : Finset Vertex) (output : Config)
    (region : Vertex → Finset Vertex) (origin : Vertex) (step : ℕ) (hstep : 0 < step)
    (cells : Finset Vertex) (gaps : Finset ℕ) (arriving : Dart)
    (hcell : firstActiveArrival active start output = some arriving ∧
      ∀ cell ∈ cells, arriving.head ∈ square (entranceCellCenter origin step cell) (step * 8))
    (long : (cell : Vertex) → Finset (CutStub (region cell))) {k : ℕ} (hk : 1 ≤ k)
    (hlong : ∀ cell ∈ cells, (long cell).card ≤ k) (hgaps : gaps.card ≤ 9)
    (oldFields : (cell : Vertex) → (ℕ × EntranceLeftovers (region cell)) → Finset Config)
    (weight : (cell : Vertex) → (ℕ × EntranceLeftovers (region cell)) → Config → ℝ≥0∞)
    (q : ℝ) (outputMass : ℝ≥0∞)
    (hdecode : ∀ cell ∈ cells, ∀ code ∈ entranceRecords (long cell) gaps,
      oldFields cell code ⊆ entranceDecodedFields active start output code.2)
    (hweight : ∀ cell ∈ cells, ∀ code ∈ entranceRecords (long cell) gaps,
      ∀ ω ∈ oldFields cell code, weight cell code ω ≤ 4 * finiteEnergy q ^ 2 * outputMass) :
    (∑ cell ∈ cells, ∑ code ∈ entranceRecords (long cell) gaps,
      ∑ ω ∈ oldFields cell code, weight cell code ω) ≤
      124848 * (k : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * outputMass := by
  classical
  have hc := entranceCellAmbiguity hstep arriving cells hcell.2
  let W := (16 : ℝ≥0∞) * finiteEnergy q ^ 2 * outputMass
  have hlocal (cell : Vertex) (hcell : cell ∈ cells) :
      (∑ code ∈ entranceRecords (long cell) gaps,
        ∑ ω ∈ oldFields cell code, weight cell code ω) ≤
        ((27 * k ^ 2 : ℕ) : ℝ≥0∞) * W := by
    calc
      _ ≤ ∑ _code ∈ entranceRecords (long cell) gaps, W := by
        apply Finset.sum_le_sum
        intro code hcode
        exact entrance_record_weight_le active start output code.2 _ _ outputMass q
          (hdecode cell hcell code hcode) (hweight cell hcell code hcode)
      _ = _ * W := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast entranceRecords_card_le (long cell) gaps hk (hlong cell hcell) hgaps
  calc
    _ ≤ ∑ _cell ∈ cells, ((27 * k ^ 2 : ℕ) : ℝ≥0∞) * W := Finset.sum_le_sum hlocal
    _ = (cells.card : ℝ≥0∞) * (((27 * k ^ 2 : ℕ) : ℝ≥0∞) * W) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (289 : ℝ≥0∞) * (((27 * k ^ 2 : ℕ) : ℝ≥0∞) * W) := by
      gcongr
      exact_mod_cast hc
    _ = _ := by
      push_cast
      dsimp [W]
      calc
        _ = ((289 : ℝ≥0∞) * 27 * 16) * (k : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * outputMass := by ring
        _ = _ := by norm_num

/-- The finite one-step entrance estimate. The lower input is the number
of concrete good-cell witnesses per long entrance. The upper input is
the grouping of those witnesses under their actual modified output and
decoded record, bounded by `entrance_output_inverse_weight_le`.
The factor k² cancels entirely. -/
theorem entrance_step_weight_le {I O W : Type*} [DecidableEq I] [DecidableEq O]
    (goodInputs : Finset I) (shortOutputs : Finset O) (witnesses : Finset W)
    (source : W → I) (image : W → O)
    (inMass : I → ℝ≥0∞) (outMass : O → ℝ≥0∞) (q : ℝ) (w k : ℕ) (hk : 0 < k)
    (hsource : ∀ a ∈ witnesses, source a ∈ goodInputs)
    (himage : ∀ a ∈ witnesses, image a ∈ shortOutputs)
    (hforward : ∀ x ∈ goodInputs, w * k ^ 2 ≤ (witnesses.filter fun a ↦ source a = x).card)
    (hinverse : ∀ y ∈ shortOutputs,
      (∑ a ∈ witnesses.filter (fun a ↦ image a = y), inMass (source a)) ≤
        124848 * (k : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * outMass y) :
    (w : ℝ≥0∞) * ∑ x ∈ goodInputs, inMass x ≤
      124848 * finiteEnergy q ^ 2 * ∑ y ∈ shortOutputs, outMass y := by
  have hlow := Surgery.mul_sum_le_weighted_witnesses goodInputs witnesses source inMass
    (w * k ^ 2) hsource hforward
  have hup :
      (∑ a ∈ witnesses, inMass (source a)) ≤
        124848 * (k : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * ∑ y ∈ shortOutputs, outMass y := by
    rw [← Finset.sum_fiberwise_of_maps_to himage (fun a ↦ inMass (source a)), Finset.mul_sum]
    exact Finset.sum_le_sum hinverse
  have hknz : (k : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  have hkfin : (k : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (by simp)
  apply (ENNReal.mul_le_mul_iff_right hknz hkfin).mp
  calc
    (k : ℝ≥0∞) ^ 2 * ((w : ℝ≥0∞) * ∑ x ∈ goodInputs, inMass x) =
        ((w * k ^ 2 : ℕ) : ℝ≥0∞) * ∑ x ∈ goodInputs, inMass x := by
      rw [Nat.cast_mul, Nat.cast_pow]
      ac_rfl
    _ ≤ _ := hlow
    _ ≤ _ := hup
    _ = _ := by ac_rfl

/-- Cauchy–Schwarz gives the contribution of exceptional fields in one
entrance step from the actual second moment of the long entrance count. -/
theorem entrance_exceptional_contribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : Set Ω) (hbad : MeasurableSet bad)
    (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal 2) μ) (hn : 0 ≤ᵐ[μ] f) :
    (∫ σ in bad, f σ ∂μ) ≤ Real.sqrt (∫ σ, f σ ^ 2 ∂μ) * Real.sqrt (μ.real bad) := by
  classical
  let ind : Ω → ℝ := bad.indicator (fun _ ↦ 1)
  have hi : MemLp ind (ENNReal.ofReal 2) μ :=
    (memLp_const (1 : ℝ)).indicator hbad.nullMeasurableSet
  have hin : 0 ≤ᵐ[μ] ind :=
    Filter.Eventually.of_forall fun σ ↦ by by_cases h : σ ∈ bad <;> simp [ind, h]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr
    ⟨by norm_num, by norm_num⟩
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hn hin hf hi
  have hm : (fun σ ↦ f σ * ind σ) = bad.indicator f := by
    funext σ
    by_cases h : σ ∈ bad <;> simp [ind, h]
  have hs : (fun σ ↦ (ind σ) ^ (2 : ℝ)) = ind := by
    funext σ
    by_cases h : σ ∈ bad <;> simp [ind, h]
  have hind : (∫ σ, ind σ ∂μ) = μ.real bad := integral_indicator_one hbad
  rw [hm, integral_indicator hbad, hs, hind] at hb
  simpa only [← Real.sqrt_eq_rpow, Real.rpow_two] using hb

/-- Combine the forward/inverse good-field estimate with the second moment
and exceptional probability used by the entrance recurrence. -/
theorem entrance_expectation_step {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : Set Ω) (hbad : MeasurableSet bad)
    (long short : Ω → ℝ) (ratio B ε : ℝ)
    (hf : Integrable long μ) (h₂ : MemLp long (ENNReal.ofReal 2) μ)
    (hn : 0 ≤ᵐ[μ] long)
    (hgood : (∫ σ in badᶜ, long σ ∂μ) ≤ ratio * (∫ σ, short σ ∂μ))
    (hmoment : (∫ σ, long σ ^ 2 ∂μ) ≤ B)
    (hprob : μ.real bad ≤ ε) :
    (∫ σ, long σ ∂μ) ≤ ratio * (∫ σ, short σ ∂μ) + Real.sqrt B * Real.sqrt ε := by
  have he := entrance_exceptional_contribution μ bad hbad long h₂ hn
  have hbad' : (∫ σ in bad, long σ ∂μ) ≤ Real.sqrt B * Real.sqrt ε :=
    he.trans (mul_le_mul (Real.sqrt_le_sqrt hmoment) (Real.sqrt_le_sqrt hprob)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← integral_add_compl hbad hf, add_comm]
  exact add_le_add hgood hbad'

/-- Bounding the expected entrance count on each auxiliary square suffices
for the probability of any long wire in the actual exposure. -/
theorem measure_has_longWire_le_mean_entrances {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (inside : Finset Vertex)
    (active : Ω → Finset Vertex) (field : Ω → Config) (planeActive : Ω → Set Vertex)
    (centers : Finset Vertex) {r : ℕ} (hr : 4 ≤ r)
    (hcut : ∀ σ, ∀ x ∈ spliceInterior inside (active σ), x ∉ planeActive σ)
    (hcover : ∀ σ (a : WireEnd inside (active σ)), ∃ c ∈ centers,
      (a.lastDart (field σ)).head ∈ square c (r / 8 + 1))
    (B : ℝ≥0∞)
    (hmean : ∀ c ∈ centers, (∫⁻ σ, ((coreEntranceStarts (square c r)
      (field σ) (square c (r / 2)) (planeActive σ)).card : ℝ≥0∞) ∂μ) ≤ B)
    (hmeas : ∀ c ∈ centers, MeasurableSet {σ |
      (coreEntranceStarts (square c r) (field σ) (square c (r / 2)) (planeActive σ)).Nonempty}) :
    μ {σ | ∃ (a : WireEnd inside (active σ)) (u v : ℝ),
      0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (field σ) u v (20 * (r : ℝ))} ≤ (centers.card : ℝ≥0∞) * B := by
  classical
  let bad := {σ | ∃ (a : WireEnd inside (active σ)) (u v : ℝ),
      0 ≤ u ∧ v ≤ 1 ∧ a.hasSpan (field σ) u v (20 * (r : ℝ))}
  let test (c : Vertex) := {σ |
    (coreEntranceStarts (square c r) (field σ) (square c (r / 2)) (planeActive σ)).Nonempty}
  have hsum := measure_has_longWire_le_entrance_cover μ inside active field planeActive
    centers hr hcut hcover
  change (μ bad).toReal ≤ ∑ c ∈ centers, (μ (test c)).toReal at hsum
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] at hsum
  have ht : (∑ c ∈ centers, μ (test c)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun c hc ↦ measure_ne_top μ _)
  have hb := (ENNReal.toReal_le_toReal (measure_ne_top μ bad) ht).mp hsum
  refine hb.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  calc
    _ = ∫⁻ σ, (test c).indicator (fun _ ↦ (1 : ℝ≥0∞)) σ ∂μ := by
      rw [lintegral_indicator_const (hmeas c hc), one_mul]
    _ ≤ ∫⁻ σ, ((coreEntranceStarts (square c r)
          (field σ) (square c (r / 2)) (planeActive σ)).card : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro σ
      by_cases h : σ ∈ test c
      · rw [Set.indicator_of_mem h]
        have hcount : 1 ≤ (coreEntranceStarts (square c r) (field σ)
            (square c (r / 2)) (planeActive σ)).card := Finset.card_pos.mpr h
        change (1 : ℝ≥0∞) ≤ ((coreEntranceStarts (square c r) (field σ)
          (square c (r / 2)) (planeActive σ)).card : ℝ≥0∞)
        exact_mod_cast hcount
      · simp [Set.indicator_of_notMem h]
    _ ≤ B := hmean c hc

end Lorentz.Exposure
