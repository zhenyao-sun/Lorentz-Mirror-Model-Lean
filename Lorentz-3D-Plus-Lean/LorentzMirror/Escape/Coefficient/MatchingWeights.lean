import LorentzMirror.Foundation.Law
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp

open MeasureTheory
open scoped ENNReal BigOperators

namespace LorentzMirror.Escape.Coefficient

noncomputable section
open Classical

/-- Relabel the ports of a matching by conjugation. -/
def relabelMatching (e : Equiv.Perm (Port d)) (m : Matching d) : Matching d :=
  ⟨fun x => e (m (e.symm x)), by
    constructor
    · intro x
      simp
    · intro x hx
      exact m.apply_ne _ (e.injective (hx.trans (e.apply_symm_apply x).symm))⟩

private theorem relabelMatching_inverse (e : Equiv.Perm (Port d)) (m : Matching d) :
    relabelMatching e.symm (relabelMatching e m) = m := by
  apply Subtype.ext
  funext x
  change e.symm (e (m (e.symm (e x)))) = m x
  simp

private theorem card_matching_fiber (d : ℕ) (used : Finset (Port d))
    (C : Matching d → Prop) (x y : Port d)
    (hy : y ∉ insert x used)
    (hvalid : ∀ m, C m → m x ∉ insert x used)
    (hinv : ∀ (e : Equiv.Perm (Port d)), (∀ z ∈ used, e z = z) →
      ∀ m, C m → C (relabelMatching e m)) :
    Nat.card {m : Matching d // C m} =
      (Fintype.card (Port d) - (insert x used).card) *
        Nat.card {m : Matching d // C m ∧ m x = y} := by
  let P := {z : Port d // z ∉ insert x used}
  let Q := {m : Matching d // C m}
  let outlet : Q → P := fun m => ⟨m.val x, hvalid _ m.property⟩
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype P := Fintype.ofFinite P
  let (z : P) : Fintype {m : Q // outlet m = z} := Fintype.ofFinite _
  let : Fintype {m : Matching d // C m ∧ m x = y} := Fintype.ofFinite _
  have heq (z : P) : {m : Q // outlet m = z} ≃ {m : Matching d // C m ∧ m x = z.val} := {
    toFun m := ⟨m.val.val, m.val.property, congrArg Subtype.val m.property⟩
    invFun m := ⟨⟨m.val, m.property.1⟩, Subtype.ext m.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have heq₂ (z : P) : {m : Matching d // C m ∧ m x = z.val} ≃
      {m : Matching d // C m ∧ m x = y} := by
    let e := Equiv.swap z.val y
    have hze : z.val ≠ x := fun h => z.property (by simpa only [h] using Finset.mem_insert_self x used)
    have hye : y ≠ x := fun h => hy (by simpa only [h] using Finset.mem_insert_self x used)
    have hzfix : e x = x := Equiv.swap_apply_of_ne_of_ne hze.symm hye.symm
    have hfix (v : Port d) (hv : v ∈ used) : e v = v := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro he
        exact z.property (Finset.mem_insert_of_mem (he ▸ hv))
      · intro he
        exact hy (Finset.mem_insert_of_mem (he ▸ hv))
    have hes : e.symm = e := Equiv.symm_swap _ _
    refine ⟨fun m => ⟨relabelMatching e m, hinv e hfix _ m.property.1, ?_⟩,
      fun m => ⟨relabelMatching e.symm m, hinv e.symm (by rwa [hes]) _ m.property.1, ?_⟩,
      fun m => Subtype.ext (relabelMatching_inverse e m.val),
      fun m => Subtype.ext (by simpa using relabelMatching_inverse e.symm m.val)⟩
    · change e (m.val (e.symm x)) = y
      rw [hes, hzfix, m.property.2]
      exact Equiv.swap_apply_left _ _
    · change e.symm (m.val (e x)) = z.val
      rw [hes, hzfix, m.property.2]
      exact Equiv.swap_apply_right _ _
  have hcard (z : P) : Fintype.card {m : Q // outlet m = z} =
      Fintype.card {m : Matching d // C m ∧ m x = y} :=
    Fintype.card_congr ((heq z).trans (heq₂ z))
  have hp : Fintype.card P = Fintype.card (Port d) - (insert x used).card := by
    rw [show Fintype.card P = Nat.card P by rw [Nat.card_eq_fintype_card]]
    let : Fintype {z : Port d // z ∈ insert x used} := Fintype.ofFinite _
    let : Fintype {z : Port d // ¬z ∈ insert x used} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_coe (insert x used)]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hp,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv outlet), Fintype.card_sigma]
  simp_rw [hcard]
  simp

/-- The single-pair fiber has one out of `2d-1` equal shares of the matchings. -/
theorem matching_card_single {x y : Port d} (hxy : y ≠ x) :
    Nat.card (Matching d) = (2 * d - 1) * Nat.card {m : Matching d // m x = y} := by
  have h := card_matching_fiber d ∅ (fun _ => True) x y (by simpa using hxy)
    (fun m _ => by simpa using m.apply_ne x) (fun _ _ _ _ => trivial)
  have he : {m : Matching d // True} ≃ Matching d := Equiv.subtypeUnivEquiv (fun _ => trivial)
  rw [Nat.card_congr he] at h
  simpa [Fintype.card_prod, mul_comm, and_true] using h

/-- After fixing one pair, the second pair has one out of `2d-3` equal shares
of the matchings in that first fiber. -/
theorem matching_card_double {a b x y : Port d}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyx : y ≠ x) (hya : y ≠ a) (hyb : y ≠ b) :
    Nat.card {m : Matching d // m a = b} =
      (2 * d - 3) * Nat.card {m : Matching d // m a = b ∧ m x = y} := by
  have h := card_matching_fiber d {a, b} (fun m => m a = b) x y
    (by simp [hyx, hya, hyb]) (fun m hm => ?_) (fun e hfix m hm => ?_)
  · simpa [Fintype.card_prod, mul_comm, Finset.card_insert_of_notMem,
      hxa, hxb, hab] using h
  · have hn₁ : m x ≠ a := by
      intro h
      apply hxb
      rw [← hm, ← h, Matching.apply_apply]
    have hn₂ : m x ≠ b := fun h => hxa (m.property.1.injective (h.trans hm.symm))
    simpa using And.intro (m.apply_ne x) (And.intro hn₁ hn₂)
  · change e (m (e.symm a)) = b
    rw [show e.symm a = a from e.symm_apply_eq.mpr ((hfix _ (by simp)).symm), hm,
      hfix _ (by simp)]

private theorem uniformMatching_real (A : Set (Matching d)) :
    (uniformMatching d A).toReal =
      (Nat.card A : ℝ) / (Nat.card (Matching d) : ℝ) := by
  let : Fintype A := Fintype.ofFinite _
  rw [uniformMatching, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ A)) (by simp), Finset.card_univ]

theorem uniformMatching_real_single {x y : Port d} (hxy : y ≠ x) :
    (uniformMatching d {m | m x = y}).toReal = 1 / (2 * (d : ℝ) - 1) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le x.1.val) x.1.isLt
  rw [uniformMatching_real]
  have hcard := matching_card_single hxy
  have hnat : Nat.card {m : Matching d // m x = y} ≠ 0 := by
    intro he
    rw [he, mul_zero] at hcard
    exact (Nat.card_pos (α := Matching d)).ne' hcard
  conv_lhs => rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_mul]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  change (Nat.card {m : Matching d // m x = y} : ℝ) /
      ((2 * (d : ℝ) - 1) * (Nat.card {m : Matching d // m x = y} : ℝ)) = _
  field_simp [show (Nat.card {m : Matching d // m x = y} : ℝ) ≠ 0 by exact_mod_cast hnat]

theorem uniformMatching_real_double {a b x y : Port d} (hd : 2 ≤ d)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyx : y ≠ x) (hya : y ≠ a) (hyb : y ≠ b) :
    (uniformMatching d {m | m a = b ∧ m x = y}).toReal =
      1 / ((2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 3)) := by
  rw [uniformMatching_real]
  have hcard := (matching_card_single hab.symm).trans
    (congrArg ((2 * d - 1) * ·) (matching_card_double hab hxa hxb hyx hya hyb))
  have hc : Nat.card {m : Matching d // m a = b ∧ m x = y} ≠ 0 := by
    intro he
    rw [he, mul_zero, mul_zero] at hcard
    exact (Nat.card_pos (α := Matching d)).ne' hcard
  conv_lhs => rw [hcard, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_sub (by omega : 3 ≤ 2 * d),
    Nat.cast_mul]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  change (Nat.card {m : Matching d // m a = b ∧ m x = y} : ℝ) /
      ((2 * (d : ℝ) - 1) * ((2 * (d : ℝ) - 3) *
        (Nat.card {m : Matching d // m a = b ∧ m x = y} : ℝ))) = _
  field_simp [show (Nat.card {m : Matching d // m a = b ∧ m x = y} : ℝ) ≠ 0 by exact_mod_cast hc]

private theorem siteLaw_toReal {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A : Set (Matching d)) :
    (siteLaw d p A).toReal =
      (1 - p) * (if Matching.straight d ∈ A then 1 else 0) +
        p * (uniformMatching d A).toReal := by
  rw [siteLaw_of_mem d hp, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1,
    Measure.dirac_apply' _ (show MeasurableSet A from trivial)]
  split <;> simp_all

/-- Exact single-connection probability, including the straight atom. -/
theorem siteLaw_real_pair {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {x y : Port d} (hxy : y ≠ x) :
    (siteLaw d p {m | m x = y}).toReal =
      (1 - p) * (if x.opposite = y then 1 else 0) + p / (2 * (d : ℝ) - 1) := by
  rw [siteLaw_toReal hp, uniformMatching_real_single hxy, mul_one_div]
  have he : Matching.straight d ∈ {m : Matching d | m x = y} ↔ x.opposite = y := Iff.rfl
  simp only [he]

/-- Exact simultaneous probability for two straight crossings at a site.
The hypotheses keep their four physical ports distinct. -/
theorem siteLaw_real_cross {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : 2 ≤ d)
    (a x : Port d) (hax : a.1 ≠ x.1) :
    (siteLaw d p {m | m a = a.opposite ∧ m x = x.opposite}).toReal =
      1 - p + p / ((2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 3)) := by
  have hx₁ : x ≠ a := fun h => hax (congrArg Prod.fst h).symm
  have hx₂ : x ≠ a.opposite := fun h => hax (congrArg Prod.fst h).symm
  have hx₃ : x.opposite ≠ a := fun h => hax (congrArg Prod.fst h).symm
  have hx₄ : x.opposite ≠ a.opposite := fun h => hax (congrArg Prod.fst h).symm
  rw [siteLaw_toReal hp, uniformMatching_real_double hd (a.opposite_ne).symm
    hx₁ hx₂ x.opposite_ne hx₃ hx₄]
  have hs : Matching.straight d ∈ {m : Matching d | m a = a.opposite ∧ m x = x.opposite} :=
    ⟨rfl, rfl⟩
  rw [ite_eq_left hs, mul_one, mul_one_div]

end

end LorentzMirror.Escape.Coefficient
