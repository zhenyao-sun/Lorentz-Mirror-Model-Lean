import LorentzMirror.Homogenization.CellRootNormalization
import LorentzMirror.Moments.FiniteWalkSampling
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.UniformOn
import Mathlib.Probability.ProductMeasure

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology unitInterval

/-- Read the (n) hierarchy digits with the highest place first.
The low-place digits are kept unchanged when the hierarchy grows. -/
def gridDigitPrefix {b : ℕ} (digits : ℕ → Fin b) : (n : ℕ) → ChoiceTape (Fin b) n
  | 0 => PUnit.unit
  | n + 1 => (digits n,gridDigitPrefix digits n)

theorem gridDigitPrefix_eq_iff {b : ℕ} (a c : ℕ → Fin b) (n : ℕ) :
    gridDigitPrefix a n = gridDigitPrefix c n ↔ ∀ k < n, a k = c k := by
  induction n with
  | zero => exact ⟨fun _ _ hk => by omega,fun _ => rfl⟩
  | succ n ih =>
    change (a n,gridDigitPrefix a n) = (c n,gridDigitPrefix c n) ↔ _
    rw [Prod.mk.injEq, ih]
    exact ⟨fun ⟨hn,hs⟩ k hk => (Nat.lt_succ_iff.mp hk).lt_or_eq.elim (hs k)
      (fun h => h.symm ▸ hn),
      fun h => ⟨h n (Nat.lt_succ_self _),fun k hk => h k (Nat.lt_succ_of_lt hk)⟩⟩

/-- Uniform finite digit tapes are exactly uniform finite ambient root
indices, preserving the digit at each level. -/
def gridDigitEquiv (b : ℕ) : (n : ℕ) → ChoiceTape (Fin b) n ≃ Fin (b ^ n)
  | 0 => ⟨fun _ => 0,fun _ => PUnit.unit,fun x => by cases x; rfl,
      fun x => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)).symm⟩
  | n + 1 => (Equiv.prodCongr (Equiv.refl (Fin b)) (gridDigitEquiv b n)).trans
    ((finProdFinEquiv : Fin b × Fin (b ^ n) ≃ Fin (b * b ^ n)).trans
      (finCongr (pow_succ' b n).symm))

/-- Use the same infinite digit sequence for the nested finite
ambient-root coordinates. -/
def digitAmbientRoot {b d : ℕ} (digits : Fin d → ℕ → Fin b) (n : ℕ) :
    AmbientCell d (b ^ n) :=
  fun j => gridDigitEquiv b n (gridDigitPrefix (digits j) n)

theorem digitAmbientRoot_succ {b d : ℕ} (digits : Fin d → ℕ → Fin b) (n : ℕ) (j : Fin d) :
    (digitAmbientRoot digits (n + 1) j).val =
      (digitAmbientRoot digits n j).val + b ^ n * (digits j n).val := rfl

/-- Increasing the hierarchy height preserves exactly the lower
grid residues of the same ambient root. -/
theorem digitAmbientRoot_mod {b d : ℕ} (digits : Fin d → ℕ → Fin b)
    {m n : ℕ} (h : m ≤ n) (j : Fin d) :
    (digitAmbientRoot digits n j).val % b ^ m = (digitAmbientRoot digits m j).val := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (digitAmbientRoot digits m j).isLt
  | succ n hm ih =>
    rw [digitAmbientRoot_succ, Nat.add_mod, ih,
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow b hm).trans (Nat.dvd_mul_right _ _)),
      add_zero, Nat.mod_eq_of_lt (digitAmbientRoot digits m j).isLt]

/-- The corner, in relative cell coordinates, of the level-`m` ancestor
read inside the recentered height-`n` box. -/
def digitAncestorCorner {b d : ℕ} (digits : Fin d → ℕ → Fin b)
    (m n : ℕ) (q : Site d) : Site d :=
  fun j => q j - (q j + ((digitAmbientRoot digits n j).val : ℤ)) % (b ^ m : ℕ)

theorem digitAncestorCorner_eq {b d : ℕ} (digits : Fin d → ℕ → Fin b)
    (q : Site d) {m n : ℕ} (h : m ≤ n) :
    digitAncestorCorner digits m n q = digitAncestorCorner digits m m q := by
  funext j
  unfold digitAncestorCorner
  congr 1
  rw [Int.add_emod, Int.add_emod (q j) ((digitAmbientRoot digits m j).val : ℤ)]
  have hmod : ((digitAmbientRoot digits n j).val : ℤ) % (b ^ m : ℕ) =
    ((digitAmbientRoot digits m j).val : ℤ) := by
    exact_mod_cast digitAmbientRoot_mod digits h j
  have hbase : ((digitAmbientRoot digits m j).val : ℤ) % (b ^ m : ℕ) =
    ((digitAmbientRoot digits m j).val : ℤ) := by
    exact_mod_cast Nat.mod_eq_of_lt (digitAmbientRoot digits m j).isLt
  rw [hmod, hbase]

/-- The finite root chart relative to its ambient cell corner. -/
def digitRootBox {b d : ℕ} (B : ℕ) (digits : Fin d → ℕ → Fin b) (n : ℕ) :
    Finset (Site d) :=
  rebaseBox (cube d (B * b ^ n)) (ambientCellCorner B (digitAmbientRoot digits n))

theorem mem_digitRootBox {b d : ℕ} (B : ℕ) (digits : Fin d → ℕ → Fin b)
    (n : ℕ) (x : Site d) :
    x ∈ digitRootBox B digits n ↔ ∀ j,
      -(B : ℤ) * ((digitAmbientRoot digits n j).val : ℤ) ≤ x j ∧
      x j < (B : ℤ) * ((b ^ n : ℕ) - (digitAmbientRoot digits n j).val : ℤ) := by
  rw [digitRootBox, mem_rebaseBox, mem_cube_iff]
  apply forall_congr'
  intro j
  simp only [Pi.add_apply, ambientCellCorner, Nat.cast_mul, Nat.cast_pow]
  constructor <;> intro he <;> exact ⟨by linarith [he.1], by linarith [he.2]⟩

/-- On each digit sample the recentered boxes are nested. The next
digit adds cells on each side of the current root without moving it. -/
theorem digitRootBox_subset_succ {b d : ℕ} (B : ℕ) (digits : Fin d → ℕ → Fin b) (n : ℕ) :
    digitRootBox B digits n ⊆ digitRootBox B digits (n + 1) := by
  intro x hx
  rw [mem_digitRootBox] at hx ⊢
  intro j
  have h₁ : (digitAmbientRoot digits n j).val ≤ (digitAmbientRoot digits (n + 1) j).val := by
    rw [digitAmbientRoot_succ]
    exact Nat.le_add_right _ _
  have h₂ : (b ^ n : ℤ) - ((digitAmbientRoot digits n j).val : ℤ) ≤
      (b ^ (n + 1) : ℤ) - ((digitAmbientRoot digits (n + 1) j).val : ℤ) := by
    rw [digitAmbientRoot_succ]
    push_cast
    rw [pow_succ]
    have hlt : ((digits j n).val : ℤ) < (b : ℤ) := by exact_mod_cast (digits j n).isLt
    have hp : (1 : ℤ) + (digits j n).val ≤ b := by omega
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (b : ℤ)^n by positivity)]
  have h₁' : ((digitAmbientRoot digits n j).val : ℤ) ≤
      ((digitAmbientRoot digits (n + 1) j).val : ℤ) := by exact_mod_cast h₁
  push_cast at hx ⊢
  constructor
  · exact (mul_le_mul_of_nonpos_left h₁' (by omega : -(B : ℤ) ≤ 0)).trans (hx j).1
  · exact (hx j).2.trans_le (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem digitRootBox_monotone {b d : ℕ} (B : ℕ) (digits : Fin d → ℕ → Fin b) :
    Monotone (digitRootBox B digits) :=
  monotone_nat_of_le_succ (digitRootBox_subset_succ B digits)

/-- Independent uniform hierarchy digits on each coordinate and level. -/
noncomputable def gridDigitLaw (b d : ℕ) : Measure (Fin d × ℕ → Fin b) :=
  Measure.infinitePi (fun _ : Fin d × ℕ => uniformOn (Set.univ : Set (Fin b)))

private def gridDigitGet {b : ℕ} [NeZero b] :
    {n : ℕ} → ChoiceTape (Fin b) n → ℕ → Fin b
  | 0, _, _ => 0
  | n + 1, t, k => if k = n then t.1 else gridDigitGet t.2 k

private theorem gridDigitPrefix_get {b : ℕ} [NeZero b] :
    ∀ (n : ℕ) (t : ChoiceTape (Fin b) n), gridDigitPrefix (gridDigitGet t) n = t := by
  intro n
  induction n with
  | zero => intro t; cases t; rfl
  | succ n ih =>
    rintro ⟨a,t⟩
    change (gridDigitGet (n := n + 1) (a,t) n,gridDigitPrefix (gridDigitGet (n := n + 1) (a,t)) n) = (a,t)
    apply Prod.ext
    · simp [gridDigitGet]
    · calc
        _ = gridDigitPrefix (gridDigitGet t) n := by
          apply (gridDigitPrefix_eq_iff _ _ _).mpr
          intro k hk
          simp [gridDigitGet, Nat.ne_of_lt hk]
        _ = t := ih t

/-- Every specified finite root coordinate has the same mass under the
common phase coupling. Finite-volume rooting therefore uses the
ambient uniform root law. -/
private theorem digitAmbientRoot_atom_measurable {b d : ℕ} [NeZero b] (n : ℕ)
    (c : AmbientCell d (b ^ n)) :
    MeasurableSet {z : Fin d × ℕ → Fin b | digitAmbientRoot (fun j k => z (j,k)) n = c} ∧
    gridDigitLaw b d {z | digitAmbientRoot (fun j k => z (j,k)) n = c} =
      ((b : ℝ≥0∞)⁻¹) ^ (d * n) := by
  let e : (Fin d × Fin n) ↪ (Fin d × ℕ) :=
    ⟨fun j => (j.1,j.2.val),fun _ _ h =>
      Prod.ext (congrArg (Prod.fst : Fin d × ℕ → Fin d) h)
        (Fin.ext (congrArg (Prod.snd : Fin d × ℕ → ℕ) h))⟩
  let S := Finset.univ.map e
  let A (j : Fin d) := (gridDigitEquiv b n).symm (c j)
  let digit (j : Fin d) (k : ℕ) : Fin b := gridDigitGet (A j) k
  have hExtract (j : Fin d) : gridDigitPrefix (digit j) n = A j :=
    gridDigitPrefix_get n (A j)
  have hEvent : {z | digitAmbientRoot (fun j k => z (j,k)) n = c} =
      Set.pi (S : Set (Fin d × ℕ)) (fun jk => {digit jk.1 jk.2}) := by
    ext z
    change digitAmbientRoot (fun j k => z (j,k)) n = c ↔ _
    have h : digitAmbientRoot (fun j k => z (j,k)) n = c ↔
        ∀ j k, k < n → z (j,k) = digit j k := by
      rw [funext_iff]
      apply forall_congr'
      intro j
      change gridDigitEquiv b n (gridDigitPrefix (fun k => z (j,k)) n) = c j ↔ _
      rw [← Equiv.apply_symm_apply (gridDigitEquiv b n) (c j), Equiv.apply_eq_iff_eq,
        ← show gridDigitPrefix (digit j) n = (gridDigitEquiv b n).symm (c j) from hExtract j,
        gridDigitPrefix_eq_iff]
    rw [h]
    constructor
    · intro h jk hjk
      obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_map.mp hjk
      exact h j k.val k.isLt
    · intro h j k hk
      exact h (j,k) (Finset.mem_map.mpr ⟨(j,⟨k,hk⟩),Finset.mem_univ _,rfl⟩)
  rw [hEvent]
  refine ⟨MeasurableSet.pi S.finite_toSet.countable (fun _ _ => measurableSet_singleton _),?_⟩
  rw [gridDigitLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have hSingle (a : Fin b) :
      uniformOn (Set.univ : Set (Fin b)) {a} = (b : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  simp only [hSingle, Finset.prod_const, S, Finset.card_map, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

theorem digitAmbientRoot_atom {b d : ℕ} [NeZero b] (n : ℕ)
    (c : AmbientCell d (b ^ n)) :
    gridDigitLaw b d {z | digitAmbientRoot (fun j k => z (j,k)) n = c} =
      ((b : ℝ≥0∞)⁻¹) ^ (d * n) :=
  (digitAmbientRoot_atom_measurable n c).2

theorem measurable_digitAmbientRoot {b d : ℕ} [NeZero b] (n : ℕ) :
    Measurable (fun z : Fin d × ℕ → Fin b => digitAmbientRoot (fun j k => z (j,k)) n) :=
  measurable_to_countable' fun c => (digitAmbientRoot_atom_measurable n c).1

/-- The common hierarchy gives the actual ambient uniform rooting at
every finite volume, including roots discarded by retention. -/
theorem digitAmbientRoot_map {b d : ℕ} [NeZero b] (n : ℕ) :
    (gridDigitLaw b d).map (fun z => digitAmbientRoot (fun j k => z (j,k)) n) =
      uniformOn (Set.univ : Set (AmbientCell d (b ^ n))) := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (measurable_digitAmbientRoot n) (measurableSet_singleton _)]
  change gridDigitLaw b d {z | digitAmbientRoot (fun j k => z (j,k)) n = c} = _
  rw [digitAmbientRoot_atom, uniformOn_univ, Measure.count_singleton, one_div]
  have hc : Fintype.card (AmbientCell d (b ^ n)) = b ^ (d * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm d n]
  simp [hc, ENNReal.inv_pow]

/-- After recentering at the digit-selected root, the physical
environment and cut field still have their original product law,
independent of the value of the finite ambient root. -/
theorem digitRoot_translateCutSample_preserves {b d : ℕ} [NeZero b]
    (B n : ℕ) (p : ℝ) (rate : I) :
    MeasurePreserving (fun z : (Fin d × ℕ → Fin b) × CutSampleSpace d =>
      let root := digitAmbientRoot (fun j k => z.1 (j,k)) n
      (root,translateCutSample (ambientCellCorner B root) z.2))
      ((gridDigitLaw b d).prod (cutSampleLaw d p rate))
      ((uniformOn (Set.univ : Set (AmbientCell d (b ^ n)))).prod (cutSampleLaw d p rate)) := by
  let root (z : Fin d × ℕ → Fin b) := digitAmbientRoot (fun j k => z (j,k)) n
  have hr : MeasurePreserving root (gridDigitLaw b d)
      (uniformOn (Set.univ : Set (AmbientCell d (b ^ n)))) :=
    ⟨measurable_digitAmbientRoot n,digitAmbientRoot_map n⟩
  have htranslate : Measurable (fun z : AmbientCell d (b ^ n) × CutSampleSpace d =>
      translateCutSample (ambientCellCorner B z.1) z.2) :=
    measurable_from_prod_countable_right fun c =>
      (translateCutSample_preserves p rate (ambientCellCorner B c)).measurable
  haveI : IsProbabilityMeasure (gridDigitLaw b d) := by
    unfold gridDigitLaw
    infer_instance
  haveI : IsProbabilityMeasure (cutSampleLaw d p rate) := by
    unfold cutSampleLaw
    infer_instance
  exact hr.skew_product (g := fun z => translateCutSample (ambientCellCorner B (root z)))
    (htranslate.comp ((hr.measurable.comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun z => (translateCutSample_preserves p rate (ambientCellCorner B (root z))).map_eq)

/-- On almost every common grid sample, the nested uniform-root finite
boxes eventually contain every fixed physical observation window. -/
theorem digitRootBox_exhausts_ae {b d B : ℕ} (hb : 1 < b) (hB : 0 < B) :
    ∀ᵐ z ∂gridDigitLaw b d, ∀ x : Site d,
      ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => z (j,k)) n := by
  letI : NeZero b := ⟨by omega⟩
  let μ := gridDigitLaw b d
  haveI : IsProbabilityMeasure μ := by
    unfold μ gridDigitLaw
    infer_instance
  rw [ae_all_iff]
  intro x
  let bad (n : ℕ) : Set (Fin d × ℕ → Fin b) :=
    (fun z => digitAmbientRoot (fun j k => z (j,k)) n) ⁻¹'
      ↑(badAmbientCells B (b ^ n) {x})
  have bad_iff (n : ℕ) (z : Fin d × ℕ → Fin b) :
      z ∈ bad n ↔ x ∉ digitRootBox B (fun j k => z (j,k)) n := by
    simp [bad, badAmbientCells, digitRootBox]
  have hm (n : ℕ) : MeasurableSet (bad n) :=
    (badAmbientCells B (b ^ n) {x}).measurableSet.preimage (measurable_digitAmbientRoot n)
  have hanti : Antitone bad := by
    intro n m h z hz
    exact (bad_iff n z).mpr fun hx =>
      (bad_iff m z).mp hz (digitRootBox_monotone B (fun j k => z (j,k)) h hx)
  have hmass (n : ℕ) : (μ (bad n)).toReal =
      ((badAmbientCells B (b ^ n) {x}).card : ℝ) / Fintype.card (AmbientCell d (b ^ n)) := by
    change (gridDigitLaw b d (bad n)).toReal = _
    change (gridDigitLaw b d ((fun z => digitAmbientRoot (fun j k => z (j,k)) n) ⁻¹'
      ↑(badAmbientCells B (b ^ n) {x}))).toReal = _
    rw [← Measure.map_apply (measurable_digitAmbientRoot n)
      (badAmbientCells B (b ^ n) {x}).measurableSet, digitAmbientRoot_map,
      uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast]
  have ht := (badAmbientCells_fraction_tendsto_zero hB {x}).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).nullMeasurableSet) hanti ⟨0,measure_ne_top μ _⟩
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top μ (⋂ n, bad n))).tendsto.comp hlim
  have hz : (μ (⋂ n, bad n)).toReal = 0 := by
    change Tendsto (fun n => (μ (bad n)).toReal) atTop (𝓝 ((μ (⋂ n, bad n)).toReal)) at hreal
    simp_rw [hmass] at hreal
    exact tendsto_nhds_unique hreal ht
  have hzero : μ (⋂ n, bad n) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ _)
  rw [ae_iff]
  apply measure_mono_null _ hzero
  intro z hz
  apply Set.mem_iInter.mpr
  intro n
  refine (bad_iff n z).mpr fun hx => hz ?_
  exact (eventually_ge_atTop n).mono fun m h =>
    digitRootBox_monotone B (fun j k => z (j,k)) h hx

end LorentzMirror.Homogenization
