import LorentzMirror.Homogenization.RareRoot.AnchorStability
import LorentzMirror.Homogenization.CanonicalFiniteGeometry
import LorentzMirror.Homogenization.RootedCoreShift
import LorentzMirror.Homogenization.PhysicalReportCore
import LorentzMirror.Moments.FullBoxWitnessTransfer
import LorentzMirror.Escape.Retention.WitnessRetentionTail
import LorentzMirror.Escape.Retention.MarkedExposure

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open LorentzMirror.Moments.CutVolume.RouteSection
open LorentzMirror.Escape.Coefficient

variable {d B b : ℕ} [NeZero B]

def rootedBoxAnchor (B : ℕ) (digits : Fin d → ℕ → Fin b) (top : ℕ) : Site d :=
  - gridCellCorner B (tileOrigin digits 0 top)

private theorem digitRootBox_eq_anchorSites (digits : Fin d → ℕ → Fin b) (top : ℕ) :
    digitRootBox B digits top = cellSites (rootedBoxAnchor B digits top) (B * b ^ top) := by
  let side := B * b^top
  have hsites : cube d side = cellSites (fun _ => -((side / 2 : ℕ) : ℤ)) side := by
    unfold cube cellSites
    rw [Finset.map_eq_image]
    congr 1
    funext x i
    change (x i : ℤ) - ((side / 2 : ℕ) : ℤ) = -((side / 2 : ℕ) : ℤ) + (x i : ℤ)
    ring
  unfold digitRootBox
  change rebaseBox (cube d side) _ = _
  rw [hsites,← cellSites_rebase]
  congr 1
  funext j
  simp [rootedBoxAnchor,gridCellCorner,tileOrigin,ambientCellCorner,side]
  ring

private theorem uncutCellBase_imp_rooted (L K M : ℕ) (h : ℝ)
    (digits : Fin d → ℕ → Fin b) (top : ℕ) (η : (Site d → Bool × Matching d)) (x : Site d) :
    uncutCellBase (cellSites (rootedBoxAnchor B digits top) (B * b^top))
      (rootedBoxAnchor B digits top) B L K M h
      ((cellSites (rootedBoxAnchor B digits top) (B * b^top)).restrict η) x →
    finiteMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)
      digits (fun _ => false) top x := by
  let sites := digitRootBox B digits top
  let anchor := rootedBoxAnchor B digits top
  have hsv : cellSites anchor (B * b ^ top) = sites := (digitRootBox_eq_anchorSites digits top).symm
  rw [hsv]
  let V : CutVolume d := ⟨sites,fun _ => false⟩
  let z := sites.restrict η
  let frozen := extendSample sites (fun i => (z i).2)
  change momentCellBase V frozen (Moments.sampleMark z) anchor B L K M h x → _
  rintro ⟨inside,hgood⟩
  let corner := tileLower anchor B x
  have hcorner : corner = rootedCorner (B := B) digits top x := by
    funext i
    simp only [corner,tileLower,anchor,rootedBoxAnchor,rootedCorner,gridCellCorner,Pi.neg_apply,Pi.sub_apply]
    ring
  have hm (y : Site d) (hy : y ∈ sites) : Moments.sampleMark z y = (η y).1 := by
    simp [Moments.sampleMark,z,hy]
  have hpair (y : Site d) (hy : y ∈ V.sites) : frozen y = (η y).2 := by
    simp [frozen,extendSample,z,show y ∈ sites from hy]
  have hd := (markedCellGood_iff_momentCellGood V frozen (Moments.sampleMark z)
    corner inside L K M h).mpr hgood
  have he := (markedCellGood_agrees L M K h corner sites inside hm
    (active_boxMatching_congr V frozen (fun y => (η y).2) hpair)).mp hd
  rwa [hcorner] at he

/-- An actual finite digit-rooted ancestor has the original witness
tail budget, by summing highest-bad events of the source hierarchy
before using monotonicity of base-cell tests. -/
theorem finiteAlignedAncestor_bad_le (hb : 0 < b) (L K M : ℕ) (h p : ℝ)
    (digits : Fin d → ℕ → Fin b) (top j : ℕ) (hj : j ≤ top) (q : Site d)
    (hroot : physicalAncestor b (q + tileOrigin digits 0 top) top = 0)
    (r : ℝ≥0∞) (hr : r ≤ 1 / 2)
    (w : FullBoxWitnessBound (rootedBoxAnchor B digits top) B b top p L K M h r) :
    markedEnvironmentLaw d p {η | ¬ goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (fun x => finiteMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)
        digits (fun _ => false) top (x + tileOrigin digits 0 top)) j
      (alignedAncestor digits q j)} ≤ 2 * r ^ (2 ^ j) := by
  let anchor := rootedBoxAnchor B digits top
  let sites := cellSites anchor (B * b^top)
  let base := uncutCellBase sites anchor B L K M h
  let x := physicalAncestor b (q + tileOrigin digits 0 top) j
  let good (z : MarkedSample sites) (i : ℕ) :=
    physicalTileGood b (base z) (j + i) ((tileParent b)^[i] x)
  have hx : (tileParent b)^[top-j] x = 0 := by
    change (tileParent b)^[top-j] ((tileParent b)^[j] (q + tileOrigin digits 0 top)) = 0
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj]
    exact hroot
  let r₀ := r ^ (2 ^ j)
  have hr₀ : r₀ ≤ 1 / 2 := by
    apply le_trans (pow_le_pow_of_le_one zero_le (hr.trans (by norm_num)) (Nat.one_le_pow j 2 (by decide)))
    simpa using hr
  have hbound := measure_not_retained_le_two_mul (markedBoxLaw sites p) good
    (bottom := 0) (top := top-j) hr₀ (fun i hi => by
      change markedBoxLaw sites p (highestBadOnChain (b := b) (top := top) base j x i) ≤
        (r ^ (2 ^ j)) ^ (2 ^ i)
      rw [← pow_mul,← pow_add]
      exact w j x hj hx i hi)
  let F : Set (MarkedSample sites) := {z | ¬ ∀ i ∈ Finset.Icc 0 (top-j), good z i}
  have hm : MeasurableSet F := MeasurableSet.of_discrete
  have hmap := markedEnvironmentLaw_map_profile p sites
  have hpre : (markedEnvironmentLaw d p) (sites.restrict ⁻¹' F) ≤ 2 * r ^ (2 ^ j) := by
    rw [← Measure.map_apply sites.measurable_restrict hm,hmap]
    exact hbound
  refine (measure_mono ?_).trans hpre
  intro η hη hF
  apply hη
  let P := finiteMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)
    digits (fun _ => false) top
  have hmono : ∀ t, base (sites.restrict η) t → P t :=
    fun t => uncutCellBase_imp_rooted L K M h digits top η t
  have hbase : physicalTileGood b (base (sites.restrict η)) j x := by
    have h0 := hF 0 (Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩)
    simpa [good] using h0
  have halign := physicalAncestor_aligned hb digits q hj
  rw [show x = _ from halign] at hbase
  have hAligned := (physicalTileGood_aligned hb digits (base (sites.restrict η)) hj
    (alignedAncestor digits q j)).mp hbase
  exact goodAt_mono (L := fun _ => Site d) (alignedTileChildren digits)
    (fun x h => hmono (x + tileOrigin digits 0 top) h) j (alignedAncestor digits q j) hAligned

private theorem physicalAncestor_eq_root_of_gridCorner_mem
    (digits : Fin d → ℕ → Fin b) (top : ℕ) (q : Site d)
    (hq : gridCellCorner B q ∈ digitRootBox B digits top) :
    physicalAncestor b (q + tileOrigin digits 0 top) top = 0 := by
  funext j
  have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  obtain ⟨hlo,hhi⟩ := (mem_digitRootBox B digits top _).mp hq j
  rw [physicalAncestor_eq_div]
  simp only [Pi.add_apply,tileOrigin,pow_zero,Int.ediv_one,Pi.zero_apply]
  have hlow : 0 ≤ q j + ((digitAmbientRoot digits top j).val : ℤ) := by
    apply (mul_nonneg_iff_of_pos_left hB).mp
    simpa only [mul_add,gridCellCorner] using (show
      0 ≤ gridCellCorner B q j + (B : ℤ) * ((digitAmbientRoot digits top j).val : ℤ) by linarith)
  have hhigh : q j + ((digitAmbientRoot digits top j).val : ℤ) < (b : ℤ)^top := by
    apply (mul_lt_mul_iff_of_pos_left hB).mp
    push_cast at hhi
    simp only [mul_add,gridCellCorner] at *
    linarith
  exact Int.ediv_eq_zero_of_lt hlow hhigh

/-- The bad-ancestor probability on the actual zero-cut infinite grid
inherits the finite-box witness at the same scale. -/
theorem zeroCutAlignedAncestor_bad_le (hb : 0 < b) (L K M : ℕ) (h p : ℝ)
    (digits : Fin d → ℕ → Fin b) (j : ℕ) (q : Site d)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (r : ℝ≥0∞) (hr : r ≤ 1 / 2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    markedEnvironmentLaw d p {η | ¬ goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) j
      (alignedAncestor digits q j)} ≤ 2 * r ^ (2 ^ j) := by
  let μ := markedEnvironmentLaw d p
  let E (n : ℕ) : Set ((Site d → Bool × Matching d)) := {η |
    ¬ goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (fun x => finiteMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)
        digits (fun _ => false) n (x + tileOrigin digits 0 n)) j
      (alignedAncestor digits q j)}
  let G (k : ℕ) := ⋂ n : ℕ, ⋂ (_ : k ≤ n), E n
  have hmono : Monotone G := by
    intro k l hkl η hη
    simp only [G,mem_iInter] at hη ⊢
    exact fun n hln => hη n (hkl.trans hln)
  have htail : ∀ᶠ n in atTop, μ (E n) ≤ 2 * r ^ (2 ^ j) := by
    filter_upwards [eventually_ge_atTop j,hex (gridCellCorner B q)] with n hjn hq
    exact finiteAlignedAncestor_bad_le hb L K M h p digits n j hjn q
      (physicalAncestor_eq_root_of_gridCorner_mem digits n q hq) r hr (w _ n)
  have hsub : {η | ¬ goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) j
      (alignedAncestor digits q j)} ⊆ ⋃ k, G k := by
    intro η hη
    have hgood := zeroCutAlignedGood_eventually L M K h (fun y => (η y).1) (fun y => (η y).2)
      digits (fun _ _ => false) hex (fun _ => Eventually.of_forall fun _ => rfl)
      j (alignedAncestor digits q j)
    obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp hgood
    refine Set.mem_iUnion.mpr ⟨k,?_⟩
    simp only [G,mem_iInter]
    exact fun n hkn h => hη ((hk n hkn).mp h)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro k
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp htail
  refine (measure_mono (s := G k) (t := E (max N k)) ?_).trans (hN _ (le_max_left _ _))
  intro η hη
  simp only [G,mem_iInter] at hη
  exact hη _ (le_max_right _ _)

/-- The first retained ancestor exists almost surely under the
original marked environment law on any exhausting digit grid. -/
theorem zeroCutAlignedAncestor_eventually_good_ae
    (hb : 0 < b) (L K M : ℕ) (h p : ℝ) (digits : Fin d → ℕ → Fin b) (q : Site d)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (r : ℝ≥0∞) (hr : r ≤ 1 / 2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∀ᵐ η ∂markedEnvironmentLaw d p, ∀ᶠ j in atTop,
      goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) j
        (alignedAncestor digits q j) := by
  let bad (j : ℕ) : Set (Site d → Bool × Matching d) := {η | ¬ goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) j
      (alignedAncestor digits q j)}
  have hs : (∑' j, markedEnvironmentLaw d p (bad j)) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun j : ℕ => 2 * r^j) fun j => ?_) ?_
    · refine (zeroCutAlignedAncestor_bad_le hb L K M h p digits j q hex r hr w).trans ?_
      exact mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le (hr.trans (by norm_num))
        (Nat.lt_two_pow_self (n := j)).le)
    · rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
      have hr' : r < 1 := hr.trans_lt (by norm_num)
      exact ENNReal.mul_lt_top (by simp) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr').ne').lt_top
  exact (ae_eventually_notMem hs).mono fun η hη => hη.mono fun _ hj => not_not.mp hj

/-- The full upper tail for the first retained ancestor, including
possible failures at any higher level on the infinite hierarchy. -/
theorem zeroCutAlignedAncestor_tail_le
    (hb : 0 < b) (L K M : ℕ) (h p : ℝ) (digits : Fin d → ℕ → Fin b) (q : Site d)
    (j : ℕ) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (r : ℝ≥0∞) (hr : r ≤ 1 / 2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    markedEnvironmentLaw d p {η | ¬ ∀ k ≥ j,
      goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) k
        (alignedAncestor digits q k)} ≤ 4 * r ^ (2^j) := by
  let μ := markedEnvironmentLaw d p
  let bad (k : ℕ) : Set (Site d → Bool × Matching d) := {η |
    ¬ goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) k
      (alignedAncestor digits q k)}
  let t := r ^ (2 ^ j)
  have ht : t ≤ 1 / 2 := by
    calc
      t ≤ r ^ 1 := pow_le_pow_of_le_one zero_le (hr.trans (by norm_num)) (Nat.one_le_pow j 2 (by decide))
      _ ≤ _ := by simpa using hr
  have hsub : {η | ¬ ∀ k ≥ j,
      goodAt (L := fun _ => Site d) (alignedTileChildren digits)
        (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) k
        (alignedAncestor digits q k)} ⊆ ⋃ i, bad (j+i) := by
    intro η hη
    push Not at hη
    obtain ⟨k,hkj,hk⟩ := hη
    exact mem_iUnion.mpr ⟨k-j,by rwa [Nat.add_sub_of_le hkj]⟩
  have htInv : (1 - t)⁻¹ ≤ 2 := by
    have hl : (1/2:ℝ≥0∞) ≤ 1-t := by
      have hz := tsub_le_tsub_left ht (1 : ℝ≥0∞)
      norm_num at hz
      simpa only [one_div] using hz
    have hz := ENNReal.inv_le_inv.mpr hl
    norm_num at hz
    exact hz
  calc
    _ ≤ μ (⋃ i, bad (j+i)) := measure_mono hsub
    _ ≤ ∑' i, μ (bad (j+i)) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, 2 * (t * t^i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine (zeroCutAlignedAncestor_bad_le hb L K M h p digits (j+i) q hex r hr w).trans ?_
      rw [← pow_succ',show t ^ (i+1) = r^((2^j)*(i+1)) by rw [pow_mul]]
      refine mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le (hr.trans (by norm_num)) ?_)
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := i)))
    _ = 2*t*(1-t)⁻¹ := by
      simp_rw [← mul_assoc]
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    _ ≤ _ := by
      calc
        _ ≤ 2*t*2 := mul_le_mul' le_rfl htInv
        _ = _ := by dsimp only [t]; ring

/-- The actual lexicographic anchor is available by the observed
height except on the same quantitative ancestor tail event. -/
theorem zeroCutAnchor_unavailable_le
    (hb : 0 < b) (hsize : 2 ≤ b^d) (L K M : ℕ) (h p : ℝ)
    (i k : Fin d) (hik : i ≠ k) (hcap : (K : ℝ) + 1 < B) (hexp : 0 < h)
    (digits : Fin d → ℕ → Fin b) (q : Site d) (j : ℕ)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    markedEnvironmentLaw d p {η | ¬ ∃ m ≤ j, ∃ a,
      zeroCutAnchor (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2) digits q =
        some (m,a)} ≤ 4 * r ^ (2^j) := by
  refine (measure_mono ?_).trans (zeroCutAlignedAncestor_tail_le hb L K M h p digits q j hex r hr w)
  intro η hη hj
  let G (k : ℕ) := goodAt (L := fun _ => Site d) (alignedTileChildren digits)
    (zeroCutMarkedGridBase (B := B) L M K h (fun y => (η y).1) (fun y => (η y).2)) k
    (alignedAncestor digits q k)
  have hExists : ∃ m, ∀ k ≥ m, G k := ⟨j,hj⟩
  obtain ⟨m,a,ha,hm,_⟩ := zeroCutAnchor_exists (B := B) L M K h
    (fun y => (η y).1) (fun y => (η y).2) digits hb hsize i k hik hcap hexp q hExists
  have hmj : m ≤ j := by
    rw [hm]
    exact Nat.find_min' hExists hj
  exact hη ⟨m,hmj,a,ha⟩

end LorentzMirror.Homogenization
