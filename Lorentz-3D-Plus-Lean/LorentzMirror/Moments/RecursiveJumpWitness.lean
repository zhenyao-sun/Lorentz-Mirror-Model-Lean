import LorentzMirror.Moments.JumpDiameter

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- A contiguous section of the actual first-return route. Both end
indices lie strictly before its stopping crossing. -/
structure RouteSection (e : V.Jump ω core) where
  start : ℕ
  length : ℕ
  within : start + length < (V.alternating ω core).length e

variable {V ω core} {e : V.Jump ω core}

noncomputable def RouteSection.site (p : V.RouteSection ω core e) (i : ℕ) : Site d :=
  V.dartSite (((V.alternating ω core).step)^[p.start + i] e.val).val

/-- Embed the physical section in the full terminal path determined by
the matching and cuts. Marks only determine which indices are stops. -/
noncomputable def RouteSection.fullSection (p : V.RouteSection ω core e) :
    V.RouteSection ω ∅ (V.pathEntry ω e.val) :=
  ⟨p.start + V.pathPhase ω e.val, p.length, by
    have h := (V.fullTrace_index_of_jump ω core e p.within).1
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h⟩

theorem RouteSection.fullSection_site (p : V.RouteSection ω core e) {i : ℕ} (hi : i ≤ p.length) :
    p.fullSection.site i = p.site i := by
  have hbound : p.start + i < (V.alternating ω core).length e := by
    have hp := p.within
    omega
  have h := (V.fullTrace_index_of_jump ω core e hbound).2
  unfold fullSection site
  rw [show p.start + V.pathPhase ω e.val + i = (p.start + i) + V.pathPhase ω e.val by omega, h]

def RouteSection.Subsection (q p : V.RouteSection ω core e) : Prop :=
  p.start ≤ q.start ∧ q.start + q.length ≤ p.start + p.length

theorem RouteSection.subsection_trans {p q r : V.RouteSection ω core e}
    (h₁ : p.Subsection q) (h₂ : q.Subsection r) : p.Subsection r :=
  ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

/-- Separate sections visit disjoint lattice sites, even when the
complete route itself revisits some sites. -/
def RouteSection.SiteDisjoint (p q : V.RouteSection ω core e) : Prop :=
  ∀ i ≤ p.length, ∀ j ≤ q.length, p.site i ≠ q.site j

theorem RouteSection.site_eq_on_subsection {p q : V.RouteSection ω core e}
    (hpq : q.Subsection p) {i : ℕ} (hi : i ≤ q.length) :
    ∃ j ≤ p.length, q.site i = p.site j := by
  obtain ⟨hl, hr⟩ := hpq
  refine ⟨q.start + i - p.start, by omega, ?_⟩
  unfold RouteSection.site
  rw [show p.start + (q.start + i - p.start) = q.start + i by omega]

theorem RouteSection.siteDisjoint_of_subsections {p q p' q' : V.RouteSection ω core e}
    (h : p.SiteDisjoint q) (hp : p'.Subsection p) (hq : q'.Subsection q) :
    p'.SiteDisjoint q' := by
  intro i hi j hj he
  obtain ⟨i', hi', hei⟩ := site_eq_on_subsection hp hi
  obtain ⟨j', hj', hej⟩ := site_eq_on_subsection hq hj
  exact h i' hi' j' hj' (hei.symm.trans (he.trans hej))

/-- Integer maximum-norm diameter of a section, specified by both
the upper bound and an attaining oriented coordinate difference. -/
def RouteSection.HasDiameter (p : V.RouteSection ω core e) (s : ℤ) : Prop :=
  (∀ i ≤ p.length, ∀ j ≤ p.length, ∀ axis : Fin d, p.site j axis - p.site i axis ≤ s) ∧
    ∃ i < p.length, ∃ axis : Fin d,
      p.site p.length axis - p.site i axis = s ∨ p.site i axis - p.site p.length axis = s

theorem RouteSection.trim_diameter (p : V.RouteSection ω core e) {s : ℤ} (hs : 0 < s)
    (h : ∃ i ≤ p.length, ∃ j ≤ p.length, ∃ axis : Fin d, s ≤ p.site j axis - p.site i axis) :
    ∃ q : V.RouteSection ω core e, q.Subsection p ∧ q.HasDiameter s := by
  obtain ⟨r, hr, hbound, hwit⟩ := V.jump_first_diameter_prefix ω core e p.start p.length hs h
  refine ⟨⟨p.start, r, (Nat.add_le_add_left hr _).trans_lt p.within⟩,
    ⟨le_rfl, Nat.add_le_add_left hr _⟩, hbound, hwit⟩

/-- Coordinate of a site seen along either orientation of an axis. -/
def signedAxis (axis : Fin d) (positive : Bool) (x : Site d) : ℤ :=
  if positive then x axis else -x axis

/-- Spatial boxes removed from a slab search may depend on the parent
section. The projection is provided in the signed axis used for the
search. A correct report is checked separately against physical
retention. -/
structure HoleProjection (d : ℕ) (N : ℕ) where
  lower : Fin d → Bool → Fin N → ℤ
  upper : Fin d → Bool → Fin N → ℤ

def RouteSection.AvoidsProjection (p : V.RouteSection ω core e)
    {N : ℕ} (holes : HoleProjection d N) (axis : Fin d) (positive : Bool) : Prop :=
  ∀ i ≤ p.length, ∀ k : Fin N, signedAxis axis positive (p.site i) < holes.lower axis positive k ∨
    holes.upper axis positive k < signedAxis axis positive (p.site i)

theorem RouteSection.avoids_of_subsection {p q : V.RouteSection ω core e} {N : ℕ}
    {holes : HoleProjection d N} {axis : Fin d} {positive : Bool}
    (h : p.AvoidsProjection holes axis positive) (hq : q.Subsection p) :
    q.AvoidsProjection holes axis positive := by
  intro i hi k
  obtain ⟨j, hj, he⟩ := site_eq_on_subsection hq hi
  rw [he]
  exact h j hj k

/-- One exact refinement of a physical section of prescribed diameter.
The two children are trimmed to the lower diameter and stay in
disjoint slabs avoiding the reported holes. -/
theorem RouteSection.refine_diameter (p : V.RouteSection ω core e) {N : ℕ}
    (holes : HoleProjection d N) {w s t : ℤ} (hw : 0 < w) (ht : 0 < t)
    (hwitness : t ≤ 3 * w) (hspan : ((N : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ s)
    (hwidth : ∀ i b k, holes.upper i b k ≤ holes.lower i b k + w)
    (hp : p.HasDiameter s) :
    ∃ q r : V.RouteSection ω core e, q.Subsection p ∧ r.Subsection p ∧
      q.SiteDisjoint r ∧ q.HasDiameter t ∧ r.HasDiameter t ∧
      ∃ i b, q.AvoidsProjection holes i b ∧ r.AvoidsProjection holes i b := by
  obtain ⟨k, hk, i, hd⟩ := hp.2
  have hsigned : ∃ b : Bool, signedAxis i b (p.site p.length) - signedAxis i b (p.site k) = s := by
    rcases hd with hd | hd
    · exact ⟨true, by simpa [signedAxis] using hd⟩
    · exact ⟨false, by simp only [signedAxis, Bool.false_eq_true, ite_false]; linarith only [hd]⟩
  obtain ⟨b, hb⟩ := hsigned
  let x (j : ℕ) := signedAxis i b (p.site (k + j))
  let n := p.length - k
  let a := x 0
  have he : a + ((N : ℤ) + 1) * (4 * w + 1) + 3 * w ≤ x n := by
    have h : x n - a = s := by
      simp only [x, a, n, Nat.add_zero, Nat.add_sub_of_le hk.le, hb]
    linarith only [h, hspan]
  obtain ⟨j, j', hjj', hu, hv⟩ := two_slabs_away_from_holes
    (holes.lower i b) (holes.upper i b) a w hw (hwidth i b)
  let u := a + (j.val : ℤ) * (4 * w + 1)
  let v := a + (j'.val : ℤ) * (4 * w + 1)
  have hu' : x 0 ≤ u := by
    change a ≤ a + (j.val : ℤ) * (4 * w + 1)
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by omega))
  have huv : u + 3 * w < v := by
    have hh : (j.val : ℤ) + 1 ≤ j'.val := by exact_mod_cast Nat.succ_le_of_lt hjj'
    have hmul := mul_le_mul_of_nonneg_right hh (show 0 ≤ 4 * w + 1 by omega)
    dsimp [u, v]
    nlinarith only [hmul, hw]
  have hv' : v + 3 * w ≤ x n := by
    have hh : (j'.val : ℤ) ≤ (N : ℤ) + 1 := by
      have hj : j'.val < N + 2 := by simpa only [Fintype.card_fin] using j'.isLt
      exact_mod_cast (show j'.val ≤ N + 1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hh (show 0 ≤ 4 * w + 1 by omega)
    dsimp [v]
    linarith only [hmul, he]
  have dx (j : ℕ) : x (j + 1) ≤ x j + 1 := by
    have hh := V.jumpSite_step_bounds ω core e i (p.start + (k + j))
    cases b
    · have h₁ := hh.1
      simp only [x, RouteSection.site, signedAxis, Bool.false_eq_true, ite_false, Nat.add_assoc] at h₁ ⊢
      omega
    · simpa only [x, RouteSection.site, signedAxis, ite_true, Nat.add_assoc] using hh.2
  obtain ⟨l, r, l', r', hlr, hrl', hlr', hrn, hx₁, hx₂, hx₃, hx₄, hleft, hright⟩ :=
    two_confined_slab_crossings x n (show u < u + 3 * w by omega) huv
      (show v < v + 3 * w by omega) hu' hv' (fun j _ => dx j)
  have hbound := p.within
  dsimp [n] at hrn
  let left : V.RouteSection ω core e := ⟨p.start + k + l, r - l, by omega⟩
  let right : V.RouteSection ω core e := ⟨p.start + k + l', r' - l', by omega⟩
  have hleftSite (j : ℕ) : signedAxis i b (left.site j) = x (l + j) := by
    simp [left, RouteSection.site, x, Nat.add_assoc]
  have hrightSite (j : ℕ) : signedAxis i b (right.site j) = x (l' + j) := by
    simp [right, RouteSection.site, x, Nat.add_assoc]
  have hls : left.Subsection p := ⟨by dsimp [left]; omega, by dsimp [left]; omega⟩
  have hrs : right.Subsection p := ⟨by dsimp [right]; omega, by dsimp [right]; omega⟩
  have hlrDis : left.SiteDisjoint right := by
    intro j hj j' hj' heq
    have heq' := congrArg (signedAxis i b) heq
    rw [hleftSite, hrightSite] at heq'
    have h₁ := (hleft (l + j) (by omega) (by dsimp [left] at hj; omega)).2
    have h₂ := (hright (l' + j') (by omega) (by dsimp [right] at hj'; omega)).1
    omega
  have hlavo : left.AvoidsProjection holes i b := by
    intro j hj z
    rw [hleftSite]
    have h := hleft (l + j) (by omega) (by dsimp [left] at hj; omega)
    exact (hu z).imp (h.2.trans_lt) (fun hh => hh.trans_le h.1)
  have hravo : right.AvoidsProjection holes i b := by
    intro j hj z
    rw [hrightSite]
    have h := hright (l' + j) (by omega) (by dsimp [right] at hj; omega)
    exact (hv z).imp (h.2.trans_lt) (fun hh => hh.trans_le h.1)
  have hlspan : t ≤ signedAxis i b (left.site left.length) - signedAxis i b (left.site 0) := by
    rw [hleftSite, hleftSite, show l + left.length = r by dsimp [left]; omega, Nat.add_zero, hx₁, hx₂]
    omega
  have hrspan : t ≤ signedAxis i b (right.site right.length) - signedAxis i b (right.site 0) := by
    rw [hrightSite, hrightSite, show l' + right.length = r' by dsimp [right]; omega, Nat.add_zero, hx₃, hx₄]
    omega
  have htrim (part : V.RouteSection ω core e)
      (hs : t ≤ signedAxis i b (part.site part.length) - signedAxis i b (part.site 0)) :
      ∃ c : V.RouteSection ω core e, c.Subsection part ∧ c.HasDiameter t := by
    apply part.trim_diameter ht
    cases b
    · exact ⟨part.length, le_rfl, 0, Nat.zero_le _, i, by
        simp only [signedAxis, Bool.false_eq_true, ite_false] at hs; linarith only [hs]⟩
    · exact ⟨0, Nat.zero_le _, part.length, le_rfl, i, by simpa [signedAxis] using hs⟩
  obtain ⟨q, hq, hqd⟩ := htrim left hlspan
  obtain ⟨r, hr, hrd⟩ := htrim right hrspan
  exact ⟨q, r, RouteSection.subsection_trans hq hls, RouteSection.subsection_trans hr hrs, RouteSection.siteDisjoint_of_subsections hlrDis hq hr,
    hqd, hrd, i, b, RouteSection.avoids_of_subsection hlavo hq, RouteSection.avoids_of_subsection hravo hr⟩

/-- Labels of the terminal sections of a binary slab refinement. -/
def SlabLeaves : ℕ → Type
  | 0 => PUnit
  | n + 1 => Bool × SlabLeaves n

instance (n : ℕ) : Fintype (SlabLeaves n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    let _ := ih
    exact inferInstanceAs (Fintype (Bool × SlabLeaves n))

theorem card_slabLeaves (n : ℕ) : Fintype.card (SlabLeaves n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × SlabLeaves n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

/-- One fixed report per internal node, enumerated before the mark
flags are inspected. Each report can store the possible holes in
the bounded list of visited parent cubes. -/
def SlabRecords (R : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => R × (SlabRecords R n × SlabRecords R n)

instance {R : Type*} [Fintype R] (n : ℕ) : Fintype (SlabRecords R n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    let _ := ih
    exact inferInstanceAs (Fintype (R × (SlabRecords R n × SlabRecords R n)))

theorem card_slabRecords {R : Type*} [Fintype R] (n : ℕ) :
    Fintype.card (SlabRecords R n) = Fintype.card R ^ (2 ^ n - 1) := by
  induction n with
  | zero => rw [show 2 ^ (0 : ℕ) - 1 = 0 by decide, pow_zero]; exact @Fintype.card_unique PUnit _ _
  | succ n ih =>
    change Fintype.card (R × (SlabRecords R n × SlabRecords R n)) = _
    rw [Fintype.card_prod, Fintype.card_prod, ih, ← pow_add, ← pow_succ', pow_succ 2]
    have h : 0 < (2 : ℕ) ^ n := by positivity
    congr 1
    omega

/-- Iterate the physical slab excision with a fixed report rule at
each scale. Each leaf is an actual contiguous section of the original
jump, and the leaf site sets are pairwise disjoint. A certified report
passes the retained-section predicate to both children. -/
theorem RouteSection.recursive_slab_witnesses {R : Type*}
    (w diameter : ℕ → ℤ) (holes : ℕ → ℕ)
    (report : ∀ n, V.RouteSection ω core e → R → HoleProjection d (holes n))
    (retained : ℕ → V.RouteSection ω core e → Prop)
    (hw : ∀ n, 0 < w n) (hd : ∀ n, 0 < diameter n)
    (hchild : ∀ n, diameter n ≤ 3 * w n)
    (hspan : ∀ n, ((holes n : ℤ) + 1) * (4 * w n + 1) + 3 * w n ≤ diameter (n + 1))
    (hwidth : ∀ n p payload i b k,
      (report n p payload).upper i b k ≤ (report n p payload).lower i b k + w n)
    (certifies : ∀ n p q payload, retained (n + 1) p → p.HasDiameter (diameter (n + 1)) →
      q.Subsection p → q.HasDiameter (diameter n) →
      (∃ i b, q.AvoidsProjection (report n p payload) i b) → retained n q)
    (n : ℕ) (record : SlabRecords R n) (p : V.RouteSection ω core e)
    (hp : p.HasDiameter (diameter n)) (hr : retained n p) :
    ∃ leaf : SlabLeaves n → V.RouteSection ω core e,
      (∀ a, (leaf a).Subsection p ∧ (leaf a).HasDiameter (diameter 0) ∧ retained 0 (leaf a)) ∧
      Pairwise (fun a b => (leaf a).SiteDisjoint (leaf b)) := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p, fun _ => ⟨⟨le_rfl, le_rfl⟩, hp, hr⟩, ?_⟩
    intro a b hne
    exact False.elim (hne (@Subsingleton.elim PUnit _ a b))
  | succ n ih =>
    obtain ⟨payload, leftReport, rightReport⟩ := record
    obtain ⟨q, r, hq, hrr, hqr, hqd, hrd, i, b, hqa, hra⟩ :=
      p.refine_diameter (report n p payload) (hw n) (hd n) (hchild n) (hspan n)
        (hwidth n p payload) hp
    obtain ⟨left, hl, hld⟩ := ih leftReport q hqd (certifies n p q payload hr hp hq hqd ⟨i, b, hqa⟩)
    obtain ⟨right, hr', hrd'⟩ := ih rightReport r hrd (certifies n p r payload hr hp hrr hrd ⟨i, b, hra⟩)
    let leaf (a : SlabLeaves (n + 1)) := if a.1 then right a.2 else left a.2
    refine ⟨leaf, ?_, ?_⟩
    · rintro ⟨side, a⟩
      cases side
      · exact ⟨RouteSection.subsection_trans (hl a).1 hq, (hl a).2⟩
      · exact ⟨RouteSection.subsection_trans (hr' a).1 hrr, (hr' a).2⟩
    · rintro ⟨side, a⟩ ⟨side', a'⟩ hne
      cases side <;> cases side'
      · exact hld (fun h => hne (congrArg (fun x => (false, x)) h))
      · exact RouteSection.siteDisjoint_of_subsections hqr (hl a).1 (hr' a').1
      · intro u hu v hv he
        exact (RouteSection.siteDisjoint_of_subsections hqr (hl a').1 (hr' a).1) v hv u hu he.symm
      · exact hrd' (fun h => hne (congrArg (fun x => (true, x)) h))

end LorentzMirror.Moments.CutVolume
