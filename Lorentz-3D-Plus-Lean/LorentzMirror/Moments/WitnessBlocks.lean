import LorentzMirror.Moments.JumpCandidates
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LorentzMirror.Moments

variable {d : ℕ}

/-- A fixed family of disjoint witness blocks incurs a blank factor
for each site in each empty block. Marking at most (k-r) sites
forces at least (r) of the (k) blocks to be empty. The records
enumerate which blocks are empty, never which individual sites
are marked. -/
theorem markedBoxLaw_few_marks_of_blocks (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (ω : FrozenSample sites) {κ : Type*} [Fintype κ]
    (witness : Finset sites) (block : κ → Finset sites)
    (hblock : ∀ i, block i ⊆ witness) (disjoint : Pairwise fun i j => Disjoint (block i) (block j))
    (r L : ℕ) (hr : r ≤ Fintype.card κ) (hL : ∀ i, L ≤ (block i).card) :
    cond (markedBoxLaw sites p) {z | ∀ x, (z x).2 = ω x}
      {z | (witness.filter (fun x => (z x).1 = true)).card ≤ Fintype.card κ - r} ≤
      (Nat.choose (Fintype.card κ) r : ℝ≥0∞) * (1 - flagLowerMass d p) ^ (r * L) := by
  classical
  let records := (Finset.univ : Finset κ).powersetCard r
  let candidate (R : records) := R.val.biUnion block
  have hn (R : records) : r * L ≤ (candidate R).card := by
    have hcard := (Finset.mem_powersetCard.mp R.property).2
    change r * L ≤ (R.val.biUnion block).card
    rw [Finset.card_biUnion (fun i _ j _ hij => disjoint hij)]
    calc
      r * L = ∑ _ ∈ R.val, L := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hL i
  have hsub :
      {z : MarkedSample sites | (witness.filter (fun x => (z x).1 = true)).card ≤
        Fintype.card κ - r} ⊆ ⋃ R : records, {z | ∀ x ∈ candidate R, (z x).1 = false} := by
    intro z hz
    let marked := witness.filter (fun x => (z x).1 = true)
    let occupied := Finset.univ.filter (fun i : κ => ∃ x ∈ block i, (z x).1 = true)
    let empty := Finset.univ.filter (fun i : κ => ¬ ∃ x ∈ block i, (z x).1 = true)
    change marked.card ≤ Fintype.card κ - r at hz
    have hlocal (i : occupied) : ∃ x ∈ block i.val, (z x).1 = true :=
      (Finset.mem_filter.mp i.property).2
    let pick (i : occupied) : marked :=
      ⟨(hlocal i).choose, Finset.mem_filter.mpr ⟨hblock _ (hlocal i).choose_spec.1, (hlocal i).choose_spec.2⟩⟩
    have hi : Function.Injective pick := by
      intro i j he
      by_contra hij
      have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      have hmem := (hlocal i).choose_spec.1
      have hmem' := (hlocal j).choose_spec.1
      have h := congrArg Subtype.val he
      change (hlocal i).choose = (hlocal j).choose at h
      exact Finset.disjoint_left.mp (disjoint hne) hmem (h ▸ hmem')
    have hcard : occupied.card ≤ marked.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hi
    have hsum : occupied.card + empty.card = Fintype.card κ :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ)) _
    obtain ⟨R, hRe, hRc⟩ := Finset.exists_subset_card_eq (s := empty) (n := r) (by omega)
    let R' : records := ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRc⟩⟩
    refine Set.mem_iUnion.mpr ⟨R', fun x hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hblank := (Finset.mem_filter.mp (hRe hi)).2
    cases hmark : (z x).1 with
    | false => rfl
    | true => exact (hblank ⟨x, hxi, hmark⟩).elim
  have hprob := (measure_mono hsub).trans (markedBoxLaw_blank_reports sites p hp ω candidate (r * L) hn)
  simpa [records, Finset.card_powersetCard] using hprob

set_option maxHeartbeats 800000 in
/-- Cut a fixed list of distinct physical witness sites into equal
blocks. Their order may be chosen from the frozen configuration.
The resulting lower-tail estimate uses an entropy factor per block
and one blank factor per site in each empty block. -/
theorem markedBoxLaw_few_marks_on_witness (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (ω : FrozenSample sites) (witness : Finset sites)
    (L : ℕ) (hL : 0 < L) (r : ℕ) (hr : r ≤ witness.card / L) :
    cond (markedBoxLaw sites p) {z | ∀ x, (z x).2 = ω x}
      {z | (witness.filter (fun x => (z x).1 = true)).card ≤ witness.card / L - r} ≤
      (Nat.choose (witness.card / L) r : ℝ≥0∞) * (1 - flagLowerMass d p) ^ (r * L) := by
  classical
  let k := witness.card / L
  let order : LinearOrder sites := LinearOrder.lift' (Fintype.equivFin sites) (Fintype.equivFin sites).injective
  let point := @Finset.orderEmbOfFin _ order witness witness.card rfl
  let index (i : Fin k) (j : Fin L) : Fin witness.card :=
    ⟨(i : ℕ) * L + j, by
      have h₁ := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.isLt)
      have h₂ := Nat.div_mul_le_self witness.card L
      dsimp [k] at h₁
      have hj := j.isLt
      rw [Nat.succ_mul] at h₁
      omega⟩
  have hindex : Function.Injective (fun z : Fin k × Fin L => index z.1 z.2) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h : (i : ℕ) * L + a = (j : ℕ) * L + b := congrArg Fin.val he
    have hi : (i : ℕ) = (j : ℕ) := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have he := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at he
        have ha := a.isLt
        omega
      · exact heq
      · have he := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hgt)
        rw [Nat.succ_mul] at he
        have hb := b.isLt
        omega
    have hab : (a : ℕ) = (b : ℕ) := by rw [hi] at h; omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hab)
  let block (i : Fin k) := Finset.univ.image fun j : Fin L => point (index i j)
  have hblock (i : Fin k) : block i ⊆ witness := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact @Finset.orderEmbOfFin_mem _ order witness witness.card rfl (index i j)
  have hd : Pairwise fun i j : Fin k => Disjoint (block i) (block j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have hp : point (index i a) = point (index j b) := ha.trans hb.symm
    have he : index i a = index j b := point.injective hp
    exact hij (congrArg Prod.fst (hindex (a₁ := (i, a)) (a₂ := (j, b)) he))
  have hsize (i : Fin k) : L ≤ (block i).card := by
    dsimp [block]
    have hi : Function.Injective (fun j : Fin L => point (index i j)) := by
      intro a b h
      exact congrArg Prod.snd (hindex (a₁ := (i, a)) (a₂ := (i, b)) (point.injective h))
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  simpa only [Fintype.card_fin, k] using
    markedBoxLaw_few_marks_of_blocks sites p hp ω witness block hblock hd r L
      (by simpa only [Fintype.card_fin, k] using hr) hsize

/-- If each block's all-blank factor is at most (1/16), then
failing to mark at least half as many witnesses as there are blocks
has an exponentially small conditional probability. -/
theorem markedBoxLaw_few_marks_on_witness_geometric (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (ω : FrozenSample sites) (witness : Finset sites)
    (L : ℕ) (hL : 0 < L) (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹) :
    let k := witness.card / L
    cond (markedBoxLaw sites p) {z | ∀ x, (z x).2 = ω x}
      {z | (witness.filter (fun x => (z x).1 = true)).card ≤ k - k / 2} ≤
      4 * ((2 : ℝ≥0∞)⁻¹) ^ k := by
  intro k
  let r := k / 2
  have hr : r ≤ k := Nat.div_le_self _ _
  have hk : k ≤ 2 * r + 1 := by dsimp [r]; omega
  have hh := markedBoxLaw_few_marks_on_witness sites p hp ω witness L hL r hr
  change _ ≤ (Nat.choose k r : ℝ≥0∞) * (1 - flagLowerMass d p) ^ (r * L) at hh
  refine hh.trans ?_
  calc
    _ ≤ ((2 : ℝ≥0∞) ^ k) * (((16 : ℝ≥0∞)⁻¹) ^ r) := by
      apply mul_le_mul'
      · exact_mod_cast Nat.choose_le_two_pow k r
      · rw [mul_comm, pow_mul]
        exact pow_le_pow_left' hblank _
    _ ≤ ((2 : ℝ≥0∞) ^ (2 * r + 1)) * (((16 : ℝ≥0∞)⁻¹) ^ r) :=
      mul_le_mul' (pow_le_pow_right' (by norm_num) hk) le_rfl
    _ = 4 * (((2 : ℝ≥0∞)⁻¹) ^ (2 * r + 1)) := by
      rw [pow_add, pow_add, pow_one, pow_one, pow_mul, pow_mul]
      have hnum : (2 : ℝ≥0∞) ^ 2 * (16 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹) ^ 2 := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
      have hc : (4 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) = 2 := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
      calc
        _ = 2 * (((2 : ℝ≥0∞) ^ 2 * (16 : ℝ≥0∞)⁻¹) ^ r) := by rw [mul_pow]; ac_rfl
        _ = (4 * ((2 : ℝ≥0∞)⁻¹)) * (((2 : ℝ≥0∞)⁻¹) ^ 2) ^ r := by
          rw [hnum, hc]
        _ = _ := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le (by norm_num) hk)

/-- A block of order the inverse conditional flag rate suffices for
the geometric bound. The statement supplies an explicit integer size
usable with the actual fixed-cell witness partition. -/
theorem exists_blank_block_scale (p : ℝ) (hp : 0 < density p) :
    ∃ L : ℕ, 0 < L ∧ (L : ℝ) < 4 / (flagLowerMass d p).toReal + 1 ∧
      (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹ := by
  let q := (flagLowerMass d p).toReal
  have hfin := flagLowerMass_ne_top (d := d) p
  have hq : 0 < q := by
    apply ENNReal.toReal_pos _ hfin
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne'
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))).ne'
  let L := ⌈4 / q⌉₊
  have hl : 4 / q ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((show 0 < 4 / q by positivity).trans_le hl)
  refine ⟨L, hL, Nat.ceil_lt_add_one (by positivity), ?_⟩
  have hbase : (1 - flagLowerMass d p) ≤ ENNReal.ofReal (Real.exp (-q)) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq.le]
    exact ENNReal.ofReal_mono (Real.one_sub_le_exp_neg q)
  have hres : Real.exp (-(L : ℝ) * q) ≤ 16⁻¹ := by
    have hl' : 4 ≤ (L : ℝ) * q := (div_le_iff₀ hq).mp hl
    calc
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg _
      _ ≤ _ := by
        apply inv_anti₀ (by norm_num)
        have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        calc
          (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
          _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h _
          _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  refine (pow_le_pow_left' hbase _).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_neg, ← neg_mul]
  simpa [ENNReal.ofReal_inv_of_pos (show 0 < (16 : ℝ) by norm_num)] using ENNReal.ofReal_mono hres

end LorentzMirror.Moments
