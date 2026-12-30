import LorentzMirror.Moments.LeafStraightPartition
import LorentzMirror.Moments.PhysicalJumpReports

namespace LorentzMirror.Moments.CutVolume

open RouteSection
open scoped Classical BigOperators

variable {d B : ℕ} {V : CutVolume d} {ω : Environment d}
variable {core : Finset (Site d)} {e : V.Jump ω core}

/-- Being on a complete line in the elementary cell is determined by the
matching, cuts, and clipping of that cell. -/
def FrozenQualifyingSite (V : CutVolume d) (ω : Environment d) (anchor : Site d)
    (B : ℕ) (x : Site d) : Prop :=
  let c := tileLower anchor B (latticeCellIndex anchor B x)
  ∃ (hc : cellSites c B ⊆ V.sites) (L : CellLine d B) (k : Fin B),
    V.CompleteLine ω hc L ∧ L.site c k = x

/-- List all qualifying sites on an initial physical window, skipping
its first index. This operation reads no mark flags or good labels. -/
noncomputable def RouteSection.frozenWindowCandidates (p : V.RouteSection ω core e)
    (anchor : Site d) (B n : ℕ) : Finset (Site d) :=
  ((Finset.univ : Finset (Fin (n + 1))).image (fun j => p.site (1 + j.val))).filter
    (V.FrozenQualifyingSite ω anchor B)

theorem RouteSection.mem_frozenWindowCandidates (p : V.RouteSection ω core e)
    (anchor : Site d) (B n : ℕ) (x : Site d) :
    x ∈ p.frozenWindowCandidates anchor B n ↔
      (∃ j : Fin (n + 1), p.site (1 + j.val) = x) ∧ V.FrozenQualifyingSite ω anchor B x := by
  simp [frozenWindowCandidates]

/-- Candidate sites agree when the same visits are read on the fully
paired terminal trace. The full route is fixed by the matching and cuts. -/
theorem RouteSection.frozenWindowCandidates_fullSection (p : V.RouteSection ω core e)
    (anchor : Site d) (B n : ℕ) (hn : 1 + n ≤ p.length) :
    p.fullSection.frozenWindowCandidates anchor B n = p.frozenWindowCandidates anchor B n := by
  ext x
  rw [p.fullSection.mem_frozenWindowCandidates, p.mem_frozenWindowCandidates]
  suffices (∃ j : Fin (n + 1), p.fullSection.site (1 + j.val) = x) ↔
      ∃ j : Fin (n + 1), p.site (1 + j.val) = x by rw [this]
  constructor <;> rintro ⟨j, hj⟩
  · exact ⟨j, (p.fullSection_site (show 1 + j.val ≤ p.length by have := j.isLt; omega)).symm.trans hj⟩
  · exact ⟨j, (p.fullSection_site (show 1 + j.val ≤ p.length by have := j.isLt; omega)).trans hj⟩

theorem RouteSection.frozenWindowCandidates_subset_volume (p : V.RouteSection ω core e)
    (anchor : Site d) (B n : ℕ) : p.frozenWindowCandidates anchor B n ⊆ V.sites := by
  intro x hx
  obtain ⟨_, hc, L, k, _, he⟩ := (p.mem_frozenWindowCandidates anchor B n x).mp hx
  exact he ▸ hc (L.site_mem_cell _ k)

theorem RouteSection.frozenWindowCandidates_disjoint {p q : V.RouteSection ω core e}
    (hsep : p.SiteDisjoint q) (anchor : Site d) (B n : ℕ)
    (hp : 1 + n ≤ p.length) (hq : 1 + n ≤ q.length) :
    Disjoint (p.frozenWindowCandidates anchor B n) (q.frozenWindowCandidates anchor B n) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨⟨i, hi⟩, _⟩ := (p.mem_frozenWindowCandidates anchor B n x).mp hx
  obtain ⟨⟨j, hj⟩, _⟩ := (q.mem_frozenWindowCandidates anchor B n x).mp hy
  exact hsep _ (by have := i.isLt; omega) _ (by have := j.isLt; omega) (hi.trans hj.symm)

/-- A leaf decoded entirely on the frozen terminal trace pulls back
to the original first-return jump whenever it stays inside the
original trimmed section. No comparison of decoder choices is needed. -/
theorem RouteSection.pullback_fullSection (p : V.RouteSection ω core e)
    (q : V.RouteSection ω ∅ (V.pathEntry ω e.val)) (hq : q.Subsection p.fullSection) :
    ∃ r : V.RouteSection ω core e, r.Subsection p ∧ r.fullSection = q := by
  rcases hq with ⟨hlo, hhi⟩
  change p.start + V.pathPhase ω e.val ≤ q.start at hlo
  change q.start + q.length ≤ p.start + V.pathPhase ω e.val + p.length at hhi
  let r : V.RouteSection ω core e :=
    ⟨q.start - V.pathPhase ω e.val, q.length, by have hw := p.within; omega⟩
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · change p.start ≤ q.start - V.pathPhase ω e.val
    omega
  · change q.start - V.pathPhase ω e.val + q.length ≤ p.start + p.length
    omega
  · have hs : r.fullSection.start = q.start := by
      change q.start - V.pathPhase ω e.val + V.pathPhase ω e.val = q.start
      omega
    have hl : r.fullSection.length = q.length := rfl
    cases hr : r.fullSection with
    | mk start len within =>
      simp only [hr] at hs hl
      cases q with
      | mk start' len' within' =>
        dsimp only at hs hl
        subst start'
        subst len'
        rfl


variable (mark : Site d → Bool) (corners : Finset (Site d))
variable (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
local notation "retainedCore" => V.retainedCore ω mark corners hcell

/-- If a reported leaf stays in retained cells of a jump, every
frozen qualifying site in its strict window is blank. -/
theorem RouteSection.frozenWindowCandidates_blank
    {e : V.Jump ω retainedCore} (p : V.RouteSection ω retainedCore e)
    (anchor : Site d) (n : ℕ) (hn : 1 + n ≤ p.length)
    (hret : ∀ j ≤ p.length, tileLower anchor B (latticeCellIndex anchor B (p.site j)) ∈ corners) :
    ∀ x ∈ p.frozenWindowCandidates anchor B n, mark x = false := by
  intro x hx
  obtain ⟨⟨j, hj⟩, hc, L, k, hL, he⟩ := (p.mem_frozenWindowCandidates anchor B n x).mp hx
  have hret' := hret (1 + j.val) (by have := j.isLt; omega)
  rw [hj] at hret'
  let idx : Fin ((V.alternating ω retainedCore).length e) :=
    ⟨p.start + (1 + j.val), (Nat.add_le_add_left (by have := j.isLt; omega) _).trans_lt p.within⟩
  have hi : 0 < idx.val := by change 0 < p.start + (1 + j.val); omega
  obtain ⟨a, ha⟩ := V.route_interior_port ω retainedCore e idx hi
  have hs : a.1.val = x := (congrArg V.dartSite ha).symm.trans hj
  simpa only [he] using V.route_interior_completeLine_blank ω mark corners hcell _ hret' L k hL
    e idx hi a ha (hs.trans he.symm)

/-- The quantitative window count holds on the whole frozen candidate,
without selecting a mark-dependent subset. -/
theorem RouteSection.frozenWindowCandidates_count [NeZero B]
    {e : V.Jump ω retainedCore} (p : V.RouteSection ω retainedCore e)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (anchor : Site d) (transverse : Fin d → Fin d) (K M n : ℕ)
    (slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
          V.actualCompleteLines c (hcell c hc) ω)).card ≤ K)
    (hB : n < B) (hn : 1 + n ≤ p.length)
    (hmarks : (Finset.univ.filter (fun j : Fin n =>
      mark (p.site (1 + (j.val + 1))) = true)).card ≤ M)
    (hret : ∀ j ≤ p.length, tileLower anchor B (latticeCellIndex anchor B (p.site j)) ∈ corners) :
    n + 1 ≤ 2 * d * (p.fullSection.frozenWindowCandidates anchor B n).card + (2 * (M + 1)) * K := by
  have hwithin : p.start + 1 + n < (V.alternating ω retainedCore).length e := by
    have hw := p.within
    omega
  have hsite (j : ℕ) (hj : p.start + 1 + j < (V.alternating ω retainedCore).length e) :
      V.dartSite (V.route ω retainedCore e ⟨p.start + 1 + j, hj⟩) = p.site (1 + j) := by
    simp only [route, RouteSection.site, Nat.add_assoc]
  obtain ⟨S, _, hcount, _, horigin⟩ := retained_leaf_blank_witness
    mark hblank corners hcell anchor transverse K slice e (p.start + 1) n M
    (Nat.succ_pos _) hB hwithin (by simpa only [hsite] using hmarks)
    (fun j => by rw [hsite]; exact hret _ (by have := j.isLt; omega))
  rw [p.frozenWindowCandidates_fullSection anchor B n hn]
  have hsub : S ⊆ p.frozenWindowCandidates anchor B n := by
    intro x hx
    obtain ⟨j, hj, c, hc, L, k, he, hL, hsite'⟩ := horigin x hx
    rw [hsite] at hj
    apply (p.mem_frozenWindowCandidates anchor B n x).mpr
    refine ⟨⟨j, hj.symm⟩, ?_⟩
    unfold FrozenQualifyingSite
    rw [← he]
    exact ⟨hcell c hc, L, k, hL, hsite'⟩
  exact hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) _)

/-- In the uniform jump bound, candidates for a report can be selected on
the frozen trace. Accept a record only when its windows fit before the
cut jumps' stop and stay in retained cells. -/
theorem RouteSection.frozenWindowCandidates_of_subsection
    {e : V.Jump ω retainedCore} (p : V.RouteSection ω retainedCore e)
    (q : V.RouteSection ω ∅ (V.pathEntry ω e.val)) (hq : q.Subsection p.fullSection)
    (anchor : Site d) (n : ℕ) (hn : 1 + n ≤ q.length)
    (hret : ∀ j ≤ q.length, tileLower anchor B (latticeCellIndex anchor B (q.site j)) ∈ corners) :
    ∀ x ∈ q.frozenWindowCandidates anchor B n, mark x = false := by
  obtain ⟨r, _, hr⟩ := p.pullback_fullSection q hq
  subst q
  have hn' : 1 + n ≤ r.length := hn
  rw [r.frozenWindowCandidates_fullSection _ _ _ hn']
  exact r.frozenWindowCandidates_blank mark corners hcell anchor n hn'
    (fun j hj => by simpa only [r.fullSection_site hj] using hret j hj)

/-- Candidate of a whole report, defined by union of the windows on its
decoded terminal-path leaves. The same construction applies to every
record without testing whether the record is correct. -/
noncomputable def frozenLeavesCandidates {F : Type*} [Fintype F]
    (leaf : F → V.RouteSection ω core e) (anchor : Site d) (B n : ℕ) : Finset (Site d) :=
  Finset.univ.biUnion (fun a => (leaf a).frozenWindowCandidates anchor B n)

theorem frozenLeavesCandidates_subset_volume {F : Type*} [Fintype F]
    (leaf : F → V.RouteSection ω core e) (anchor : Site d) (B n : ℕ) :
    frozenLeavesCandidates leaf anchor B n ⊆ V.sites := by
  intro x hx
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
  exact (leaf a).frozenWindowCandidates_subset_volume anchor B n ha

/-- For a correct report on the fully paired trace, every site in its
candidate is blank and the candidate has the sum of the leaf counts.
This is precisely the cardinality and blankness required by the
conditional report bound. -/
theorem RouteSection.frozenLeavesCandidates_success [NeZero B]
    {e : V.Jump ω retainedCore} (p : V.RouteSection ω retainedCore e)
    {F : Type*} [Fintype F]
    (leaf : F → V.RouteSection ω ∅ (V.pathEntry ω e.val))
    (hsub : ∀ a, (leaf a).Subsection p.fullSection)
    (hsep : Pairwise (fun a b => (leaf a).SiteDisjoint (leaf b)))
    (anchor : Site d) (transverse : Fin d → Fin d) (K M n N : ℕ)
    (slice : ∀ c (hc : c ∈ corners) (L : CellLine d B),
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset (transverse L.axis) (Function.update L.base L.axis k) ∉
          V.actualCompleteLines c (hcell c hc) ω)).card ≤ K)
    (hblank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hd : 0 < d) (hB : n < B)
    (hbudget : 2 * d * N + (2 * (M + 1)) * K ≤ n + 1)
    (hn : ∀ a, 1 + n ≤ (leaf a).length)
    (hmarks : ∀ a, (Finset.univ.filter (fun j : Fin n =>
      mark ((leaf a).site (1 + (j.val + 1))) = true)).card ≤ M)
    (hret : ∀ a j, j ≤ (leaf a).length →
      tileLower anchor B (latticeCellIndex anchor B ((leaf a).site j)) ∈ corners) :
    N * Fintype.card F ≤ (frozenLeavesCandidates leaf anchor B n).card ∧
      ∀ x ∈ frozenLeavesCandidates leaf anchor B n, mark x = false := by
  have hcount (a : F) : N ≤ ((leaf a).frozenWindowCandidates anchor B n).card := by
    obtain ⟨r, _, hr⟩ := p.pullback_fullSection (leaf a) (hsub a)
    have hn' : 1 + n ≤ r.length := by simpa only [← hr, RouteSection.fullSection] using hn a
    have hmark' : (Finset.univ.filter (fun j : Fin n =>
        mark (r.site (1 + (j.val + 1))) = true)).card ≤ M := by
      have he (j : Fin n) : (leaf a).site (1 + (j.val + 1)) = r.site (1 + (j.val + 1)) := by
        rw [← hr]
        exact r.fullSection_site (by have := j.isLt; omega)
      simpa only [he] using hmarks a
    have hret' (j : ℕ) (hj : j ≤ r.length) :
        tileLower anchor B (latticeCellIndex anchor B (r.site j)) ∈ corners := by
      have he : (leaf a).site j = r.site j := by rw [← hr]; exact r.fullSection_site hj
      rw [← he]
      exact hret a j (by rw [← hr]; exact hj)
    have h := r.frozenWindowCandidates_count mark corners hcell hblank anchor transverse
      K M n slice hB hn' hmark' hret'
    rw [hr] at h
    by_contra! hlt
    have hsmall := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2 * d by omega)
    omega
  have hdis : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint
      (fun a => (leaf a).frozenWindowCandidates anchor B n) :=
    fun a _ b _ hab => RouteSection.frozenWindowCandidates_disjoint (hsep hab) anchor B n (hn a) (hn b)
  refine ⟨?_, ?_⟩
  · unfold frozenLeavesCandidates
    rw [Finset.card_biUnion hdis]
    calc
      _ = ∑ _ : F, N := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hcount a
  · intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    exact p.frozenWindowCandidates_of_subsection mark corners hcell (leaf a) (hsub a)
      anchor n (hn a) (hret a) x ha


end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.CutVolume.RouteSection

open scoped ENNReal

variable {d : ℕ}

/-- Exponential form of the physical report bound. If the blank-site
cost per leaf exceeds the logarithm of the number of reports per
internal node by `c`, every depth-`n` witness costs `exp(-c * 2^n)`. -/
theorem physicalJump_report_failure_exp (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (b n N : ℕ) (c : ℝ)
    (hcost : c + Real.log ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ) ≤
      (flagLowerMass d p).toReal * N)
    (candidate : FrozenSample sites → SlabRecords (PhysicalJumpReport d b) n → Finset sites)
    (E : Set (MarkedSample sites))
    (success : ∀ z ∈ E, ∃ r,
      N * 2 ^ n ≤ (candidate (fun i => (z i).2) r).card ∧
      ∀ x ∈ candidate (fun i => (z i).2) r, (z x).1 = false) :
    markedBoxLaw sites p E ≤ ENNReal.ofReal (Real.exp (-c * (2 ^ n : ℕ))) := by
  let q := (flagLowerMass d p).toReal
  let C : ℕ := ((3 * b) ^ d + 1) ^ (3 ^ d)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast Nat.succ_le_of_lt hC
  have hflag : 1 - flagLowerMass d p ≤ ENNReal.ofReal (Real.exp (-q)) := by
    rw [← ENNReal.ofReal_toReal (flagLowerMass_ne_top (d := d) p),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_mono (Real.one_sub_le_exp_neg q)
  have hCeq : (C : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log (C : ℝ))) := by
    rw [Real.exp_log (by positivity), ENNReal.ofReal_natCast]
  refine (physicalJump_report_failure_bound sites p hp b n (N * 2 ^ n) candidate E success).trans ?_
  change (C : ℝ≥0∞) ^ (2 ^ n - 1) * (1 - flagLowerMass d p) ^ (N * 2 ^ n) ≤ _
  calc
    _ ≤ (C : ℝ≥0∞) ^ (2 ^ n) * ENNReal.ofReal (Real.exp (-q)) ^ (N * 2 ^ n) :=
      mul_le_mul' (pow_le_pow_right' (by exact_mod_cast hC1) (Nat.sub_le _ _)) (pow_le_pow_left' hflag _)
    _ = ENNReal.ofReal (Real.exp (((2 ^ n : ℕ) : ℝ) * Real.log (C : ℝ) +
        ((N * 2 ^ n : ℕ) : ℝ) * -q)) := by
      rw [hCeq, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ ≤ _ := by
      apply ENNReal.ofReal_mono
      apply Real.exp_le_exp.mpr
      push_cast
      change c + Real.log (C : ℝ) ≤ q * N at hcost
      have hmul := mul_le_mul_of_nonneg_right hcost (show 0 ≤ ((2 : ℝ) ^ n) by positivity)
      nlinarith only [hmul]

end LorentzMirror.Moments.CutVolume.RouteSection
