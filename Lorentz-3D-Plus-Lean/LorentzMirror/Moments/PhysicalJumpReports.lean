import LorentzMirror.Moments.PhysicalJumpHierarchy
import LorentzMirror.Moments.JumpCandidates

open scoped ENNReal

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {core : Finset (Site d)}
variable {e : V.Jump ω core}

/-- A bounded report stores possible bad children relative to the first
parent tile of the section. Its size is independent of the volume,
the scale, and the frozen matching. -/
abbrev PhysicalJumpReport (d b : ℕ) := Fin (3 ^ d) → Option (Fin d → Fin (3 * b))

theorem card_physicalJumpReport (d b : ℕ) :
    Fintype.card (PhysicalJumpReport d b) = ((3 * b) ^ d + 1) ^ (3 ^ d) := by
  simp [PhysicalJumpReport, Fintype.card_option]

namespace RouteSection

/-- Decode a relative child index using the frozen site of the
section's initial dart. -/
noncomputable def decodedChild (p : V.RouteSection ω core e) (anchor : Site d)
    (w : ℤ) (b : ℕ) (tag : Fin d → Fin (3 * b)) : Site d :=
  fun i => latticeCellIndex anchor (w * b) (p.site 0) i * b + (tag i : ℤ) - b

private theorem badChild_has_tag (p : V.RouteSection ω core e)
    (anchor : Site d) (b depth top : ℕ) (base : Site d → Prop) (hb : 0 < b)
    {w s : ℤ} (hw : 0 < w) (hs : s ≤ w * b) (hp : p.HasDiameter s)
    (y : Site d) (hy : y ∈ p.visitedBadChildren anchor b depth top base w) :
    ∃ tag : Fin d → Fin (3 * b), p.decodedChild anchor w b tag = y := by
  classical
  obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.mp hy
  have hp' := (Retention.mem_physicalChildren hb _ _).mp (Finset.mem_filter.mp hy).1
  obtain ⟨j, hj, he⟩ := (p.mem_visitedTiles anchor (w * b)).mp ht
  let q := latticeCellIndex anchor (w * b) (p.site 0)
  have hb₀ : 0 < (b : ℤ) := by exact_mod_cast hb
  have hw' : 0 < w * (b : ℤ) := mul_pos hw hb₀
  have hnear (i : Fin d) : q i - 1 ≤ t i ∧ t i ≤ q i + 1 := by
    rw [← he]
    exact latticeCellIndex_near anchor (p.site 0) (p.site j) hw' i
      ((hp.1 j hj 0 (Nat.zero_le _) i).trans hs)
      ((hp.1 0 (Nat.zero_le _) j hj i).trans hs)
  have hchild (i : Fin d) : (t i) * b ≤ y i ∧ y i < (t i + 1) * b := by
    have h : y i / (b : ℤ) = t i := congrFun hp' i
    have h₁ := Int.ediv_mul_le (y i) hb₀.ne'
    have h₂ := Int.lt_ediv_add_one_mul_self (y i) hb₀
    rw [h] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have htag (i : Fin d) : 0 ≤ y i - q i * b + b ∧ y i - q i * b + b < 3 * (b : ℤ) := by
    have h₁ := mul_le_mul_of_nonneg_right (hnear i).1 hb₀.le
    have h₂ := mul_le_mul_of_nonneg_right (add_le_add_left (hnear i).2 1) hb₀.le
    constructor
    · nlinarith only [h₁, (hchild i).1]
    · nlinarith only [h₂, (hchild i).2]
  let tag (i : Fin d) : Fin (3 * b) :=
    ⟨(y i - q i * b + b).toNat, by
      have h := (htag i).2
      rw [← Nat.cast_ofNat, ← Nat.cast_mul] at h
      omega⟩
  refine ⟨tag, funext fun i => ?_⟩
  change q i * b + ((y i - q i * b + b).toNat : ℤ) - b = y i
  rw [Int.toNat_of_nonneg (htag i).1]
  ring

/-- The numbered geometric projections reconstructed from one frozen
report. An unoccupied slot is the empty interval ([0,-1]). -/
noncomputable def decodeProjection (p : V.RouteSection ω core e)
    (anchor : Site d) (w : ℤ) (b : ℕ) (data : PhysicalJumpReport d b) :
    HoleProjection d (3 ^ d) where
  lower i side k := match data k with
    | none => 0
    | some tag =>
      let x := tileLower anchor w (p.decodedChild anchor w b tag) i
      if side then x else -(x + w - 1)
  upper i side k := match data k with
    | none => -1
    | some tag =>
      let x := tileLower anchor w (p.decodedChild anchor w b tag) i
      if side then x + w - 1 else -x

theorem decodeProjection_width (p : V.RouteSection ω core e)
    (anchor : Site d) {w : ℤ} (hw : 0 < w) (b : ℕ) (data : PhysicalJumpReport d b)
    (i : Fin d) (side : Bool) (k : Fin (3 ^ d)) :
    (p.decodeProjection anchor w b data).upper i side k ≤
      (p.decodeProjection anchor w b data).lower i side k + w := by
  cases hk : data k <;> cases side <;> simp [decodeProjection, hk] <;> omega

/-- Every retained parent section admits a report from the bounded
record space that includes every actual bad child. No probabilities
or conditional laws are used to choose the correct record. -/
theorem exists_correct_physical_report (p : V.RouteSection ω core e)
    (anchor : Site d) (b depth top : ℕ) (base : Site d → Prop)
    (roots : Finset (Site d)) (hb : 0 < b)
    (hroot : ∀ t ∈ roots, Retention.physicalTileGood b base top t)
    {w s : ℤ} (hw : 0 < w) (hs : s ≤ w * b) (hp : p.HasDiameter s)
    (hret : p.visitedTiles anchor (w * b) ⊆ Retention.physicalTileFrontier b top base roots depth) :
    ∃ data : PhysicalJumpReport d b,
      ∀ y ∈ p.visitedBadChildren anchor b depth top base w,
        ∃ k tag, data k = some tag ∧ p.decodedChild anchor w b tag = y := by
  classical
  let bad := p.visitedBadChildren anchor b depth top base w
  have hc : Fintype.card bad ≤ 3 ^ d := by
    simpa using p.visitedBadChildren_card_le anchor b depth top base roots hb hroot hw hs hp hret
  let index := Fintype.equivFin bad
  have hx (y : bad) : ∃ tag, p.decodedChild anchor w b tag = y.val :=
    p.badChild_has_tag anchor b depth top base hb hw hs hp y.val y.property
  let data (k : Fin (3 ^ d)) : Option (Fin d → Fin (3 * b)) :=
    if h : k.val < Fintype.card bad then some (hx (index.symm ⟨k.val,h⟩)).choose else none
  refine ⟨data, fun y hy => ?_⟩
  let x : bad := ⟨y, hy⟩
  let k : Fin (3 ^ d) := ⟨(index x).val, (index x).isLt.trans_le hc⟩
  have hk : k.val < Fintype.card bad := (index x).isLt
  have he : index.symm ⟨k.val,hk⟩ = x := index.symm_apply_apply x
  refine ⟨k, (hx x).choose, ?_, (hx x).choose_spec⟩
  simp only [data, dite_eq_left hk, he]

/-- A section avoiding the decoded slots avoids the projected interval
of every child represented in a correct report. -/
theorem avoidsProjection_of_correct_report (p q : V.RouteSection ω core e) (anchor : Site d)
    (w : ℤ) (b : ℕ) (data : PhysicalJumpReport d b) (bad : Finset (Site d))
    (correct : ∀ y ∈ bad, ∃ k tag, data k = some tag ∧ p.decodedChild anchor w b tag = y)
    {axis : Fin d} {positive : Bool} (h : q.AvoidsProjection (p.decodeProjection anchor w b data)
      axis positive) :
    q.AvoidsProjection (physicalHoleProjection anchor w bad) axis positive := by
  classical
  intro i hi k
  let y := (Fintype.equivFin bad).symm (Fin.cast (Fintype.card_coe bad).symm k)
  obtain ⟨k', tag, hcode, ht⟩ := correct y.val y.property
  have hh := h i hi k'
  cases positive <;> simpa [decodeProjection, physicalHoleProjection, y, hcode, ht] using hh

/-- For fixed physical inputs and one supplied report, select the
children of the slab search. The selected sections can therefore be
computed before the correctness of the report or any flags is tested. -/
noncomputable def splitWithReport (p : V.RouteSection ω core e) (anchor : Site d)
    (b : ℕ) (data : PhysicalJumpReport d b) {w s t : ℤ}
    (hw : 0 < w) (ht : 0 < t) (htw : t ≤ 3 * w)
    (hspan : (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ s) (hp : p.HasDiameter s) :
    {qr : V.RouteSection ω core e × V.RouteSection ω core e //
      qr.1.Subsection p ∧ qr.2.Subsection p ∧ qr.1.SiteDisjoint qr.2 ∧
      qr.1.HasDiameter t ∧ qr.2.HasDiameter t ∧
      ∃ axis positive, qr.1.AvoidsProjection (p.decodeProjection anchor w b data) axis positive ∧
        qr.2.AvoidsProjection (p.decodeProjection anchor w b data) axis positive} := by
  classical
  apply Classical.choice
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd, axis, positive, hqa, hra⟩ :=
    p.refine_diameter (p.decodeProjection anchor w b data) hw ht htw hspan
      (p.decodeProjection_width anchor hw b data) hp
  exact ⟨⟨(q,r), hq, hr, hqr, hqd, hrd, axis, positive, hqa, hra⟩⟩

/-- A correct report guarantees that the deterministic child selected
by the decoder is retained. Both actual child sections are supplied
by the same recorded slab search. -/
theorem splitWithReport_retained (p : V.RouteSection ω core e) (anchor : Site d)
    (b depth top : ℕ) (base : Site d → Prop) (roots : Finset (Site d)) (hb : 0 < b)
    (data : PhysicalJumpReport d b) {w s t : ℤ} (hw : 0 < w) (ht : 0 < t) (htw : t ≤ 3 * w)
    (hspan : (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ s) (hp : p.HasDiameter s)
    (hret : p.visitedTiles anchor (w * b) ⊆ Retention.physicalTileFrontier b top base roots depth)
    (correct : ∀ y ∈ p.visitedBadChildren anchor b depth top base w,
      ∃ k tag, data k = some tag ∧ p.decodedChild anchor w b tag = y) :
    let split := p.splitWithReport anchor b data hw ht htw hspan hp
    split.val.1.visitedTiles anchor w ⊆ Retention.physicalTileFrontier b top base roots (depth + 1) ∧
    split.val.2.visitedTiles anchor w ⊆ Retention.physicalTileFrontier b top base roots (depth + 1) := by
  intro split
  obtain ⟨h₁, h₂, _, _, _, axis, positive, hqa, hra⟩ := split.property
  exact ⟨p.retainedChild_of_avoidance _ anchor b depth top base roots hb hw h₁ hret
      (p.avoidsProjection_of_correct_report _ anchor w b data _ correct hqa),
    p.retainedChild_of_avoidance _ anchor b depth top base roots hb hw h₂ hret
      (p.avoidsProjection_of_correct_report _ anchor w b data _ correct hra)⟩

/-- Decode all leaf sections from a single fixed binary report and the
physical route. Every split is chosen from the decoded projections
alone, before inspecting any correctness or retained-set evidence. -/
noncomputable def decodeLeafSections (anchor : Site d) (b : ℕ)
    (w diameter : ℕ → ℤ) (hw : ∀ n, 0 < w n) (hd : ∀ n, 0 < diameter n)
    (hfit : ∀ n, diameter n ≤ 3 * w n)
    (hspan : ∀ n, (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w n + 1) + 3 * w n ≤ diameter (n + 1)) :
    (n : ℕ) → SlabRecords (PhysicalJumpReport d b) n →
    (p : V.RouteSection ω core e) → p.HasDiameter (diameter n) → SlabLeaves n → V.RouteSection ω core e
  | 0, _, p, _ => fun _ => p
  | n + 1, (payload, left, right), p, hp =>
    let split := p.splitWithReport anchor b payload (hw n) (hd n) (hfit n) (hspan n) hp
    fun leaf => if leaf.1 then
      decodeLeafSections anchor b w diameter hw hd hfit hspan n right
        split.val.2 split.property.2.2.2.2.1 leaf.2
      else decodeLeafSections anchor b w diameter hw hd hfit hspan n left
        split.val.1 split.property.2.2.2.1 leaf.2

/-- For every retained physical section, at least one report from the
bounded binary record space decodes to valid retained leaves of
base diameter. The same decoder works on every possible report. -/
theorem exists_correct_record_for_retained_leaves (anchor : Site d)
    (b top : ℕ) (base : Site d → Prop) (roots : Finset (Site d)) (hb : 0 < b)
    (hroot : ∀ t ∈ roots, Retention.physicalTileGood b base top t)
    (w diameter : ℕ → ℤ) (hw : ∀ n, 0 < w n) (hscale : ∀ n, w (n + 1) = w n * b)
    (hd : ∀ n, 0 < diameter n) (hfit : ∀ n, diameter n ≤ w n)
    (hspan : ∀ n, (((3 ^ d : ℕ) : ℤ) + 1) * (4 * w n + 1) + 3 * w n ≤ diameter (n + 1))
    (n : ℕ) (hn : n ≤ top) (p : V.RouteSection ω core e) (hp : p.HasDiameter (diameter n))
    (hret : p.visitedTiles anchor (w n) ⊆ Retention.physicalTileFrontier b top base roots (top - n)) :
    ∃ record : SlabRecords (PhysicalJumpReport d b) n,
      let leaves := decodeLeafSections anchor b w diameter hw hd
        (fun n => (hfit n).trans (by linarith only [hw n])) hspan n record p hp
      (∀ a, (leaves a).Subsection p ∧ (leaves a).HasDiameter (diameter 0) ∧
        (leaves a).visitedTiles anchor (w 0) ⊆ Retention.physicalTileFrontier b top base roots top) ∧
      Pairwise (fun a b => (leaves a).SiteDisjoint (leaves b)) := by
  let hfit' (n : ℕ) : diameter n ≤ 3 * w n := (hfit n).trans (by linarith only [hw n])
  induction n generalizing p with
  | zero =>
    refine ⟨PUnit.unit, fun _ => ⟨⟨le_rfl, le_rfl⟩, hp, by simpa [decodeLeafSections] using hret⟩, ?_⟩
    intro a b hne
    exact False.elim (hne (@Subsingleton.elim PUnit _ a b))
  | succ n ih =>
    rw [hscale] at hret
    have hparent := hfit (n + 1)
    rw [hscale] at hparent
    obtain ⟨data, hdata⟩ := p.exists_correct_physical_report anchor b (top - (n + 1)) top
      base roots hb hroot (hw n) hparent hp hret
    let split := p.splitWithReport anchor b data (hw n) (hd n) (hfit' n) (hspan n) hp
    obtain ⟨hq, hr, hsep, hqd, hrd, _⟩ := split.property
    obtain ⟨hqret, hrret⟩ := p.splitWithReport_retained anchor b (top - (n + 1)) top
      base roots hb data (hw n) (hd n) (hfit' n) (hspan n) hp hret hdata
    rw [show top - (n + 1) + 1 = top - n by omega] at hqret hrret
    obtain ⟨left, hl, hld⟩ := ih (by omega) _ hqd hqret
    obtain ⟨right, hr', hrd'⟩ := ih (by omega) _ hrd hrret
    refine ⟨(data, left, right), ?_, ?_⟩
    · rintro ⟨side, a⟩
      cases side
      · exact ⟨RouteSection.subsection_trans (hl a).1 hq, (hl a).2⟩
      · exact ⟨RouteSection.subsection_trans (hr' a).1 hr, (hr' a).2⟩
    · rintro ⟨side, a⟩ ⟨side', a'⟩ hne
      cases side <;> cases side'
      · exact hld (fun h => hne (congrArg (fun x => (false, x)) h))
      · exact RouteSection.siteDisjoint_of_subsections hsep (hl a).1 (hr' a').1
      · intro u hu v hv he
        exact (RouteSection.siteDisjoint_of_subsections hsep (hl a').1 (hr' a).1) v hv u hu he.symm
      · exact hrd' (fun h => hne (congrArg (fun x => (true, x)) h))

/-- The jump-tail counting term for physical binary reports.
Short or unsuccessful decoded records cost nothing; after fixing
the matchings only long, blank witness lists can contribute. -/
theorem physicalJump_report_failure_bound (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (b n N : ℕ)
    (candidate : FrozenSample sites → SlabRecords (PhysicalJumpReport d b) n → Finset sites)
    (E : Set (MarkedSample sites))
    (success : ∀ z ∈ E, ∃ r,
      N ≤ (candidate (fun i => (z i).2) r).card ∧
      ∀ x ∈ candidate (fun i => (z i).2) r, (z x).1 = false) :
    markedBoxLaw sites p E ≤
      ((((3 * b) ^ d + 1) ^ (3 ^ d) : ℕ) : ℝ≥0∞) ^ (2 ^ n - 1) *
        (1 - flagLowerMass d p) ^ N := by
  have h := markedBoxLaw_frozen_reports_of_success sites p hp candidate N E success
  rw [card_slabRecords, card_physicalJumpReport, Nat.cast_pow] at h
  exact h

end RouteSection
end LorentzMirror.Moments.CutVolume
