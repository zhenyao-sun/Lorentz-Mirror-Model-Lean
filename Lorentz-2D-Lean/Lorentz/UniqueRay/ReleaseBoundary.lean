module

public import Lorentz.UniqueRay.ReleaseCount

@[expose] public section

namespace Lorentz.UniqueRay
open scoped Classical ENNReal

theorem orbit_from_orbit (ω : Config) (e : Dart) (i j : ℤ) :
    orbit ω (orbit ω e i) j = orbit ω e (i + j) := by
  rw [orbit, orbit, orbit, add_comm i j, zpow_add, Equiv.Perm.mul_apply]

theorem orbit_of_reverse (ω : Config) (e : Dart) (i : ℤ) :
    orbit ω e.reverse i = (orbit ω e (-i)).reverse := by
  let rev : Equiv.Perm Dart := ⟨Dart.reverse, Dart.reverse, Dart.reverse_reverse, Dart.reverse_reverse⟩
  have hc : SemiconjBy rev ((successor ω : Equiv.Perm Dart)⁻¹) (successor ω) := by
    apply Equiv.ext
    intro d
    change ((successor ω).symm d).reverse = successor ω d.reverse
    have h := reverse_successor ω d.reverse
    rw [Dart.reverse_reverse] at h
    exact (congrArg Dart.reverse h).symm.trans (Dart.reverse_reverse _)
  have h := hc.zpow_right i
  have heq := congrArg (fun p : Equiv.Perm Dart ↦ p e) h.eq
  rw [inv_zpow, ← zpow_neg] at heq
  exact heq.symm

/-- First entrance of a directed orbit into the finite flag window. -/
def WindowIncoming (ω : Config) (sites : Finset Vertex) (root : Dart) : Prop :=
  root.head ∈ sites ∧ ∀ i ≤ 0, (orbit ω root i).tail ∉ sites

/-- Last departure of a directed orbit from the finite flag window. -/
def WindowOutgoing (ω : Config) (sites : Finset Vertex) (last : Dart) : Prop :=
  last.tail ∈ sites ∧ ∀ i > 0, (orbit ω last i).tail ∉ sites

theorem WindowOutgoing.reverse_incoming {ω : Config} {sites : Finset Vertex} {last : Dart}
    (h : WindowOutgoing ω sites last) : WindowIncoming ω sites last.reverse := by
  refine ⟨by simpa using h.1, fun i hi ↦ ?_⟩
  rw [orbit_of_reverse]
  change (orbit ω last (-i)).head ∉ sites
  rw [← successor_tail ω, ← orbit_add_one]
  exact h.2 _ (by omega)

theorem WindowIncoming.reverse_outgoing {ω : Config} {sites : Finset Vertex} {root : Dart}
    (h : WindowIncoming ω sites root) : WindowOutgoing ω sites root.reverse := by
  refine ⟨h.1, fun i hi ↦ ?_⟩
  rw [orbit_of_reverse]
  change (orbit ω root (-i)).head ∉ sites
  rw [← successor_tail ω, ← orbit_add_one]
  exact h.2 _ (by omega)

theorem WindowIncoming.unique_on_directed_orbit {ω : Config} {sites : Finset Vertex}
    {a b : Dart} (ha : WindowIncoming ω sites a) (hb : WindowIncoming ω sites b)
    {i : ℤ} (h : orbit ω a i = b) : a = b := by
  have hOne : (orbit ω a 1).tail ∈ sites := by
    have hh := orbit_add_one ω a 0
    simp only [zero_add] at hh
    rw [hh, show orbit ω a 0 = a by simp [orbit], successor_tail]
    exact ha.1
  have hOne' : (orbit ω b 1).tail ∈ sites := by
    have hh := orbit_add_one ω b 0
    simp only [zero_add] at hh
    rw [hh, show orbit ω b 0 = b by simp [orbit], successor_tail]
    exact hb.1
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have hn := ha.2 (i + 1) (by omega)
    rw [← orbit_from_orbit, h] at hn
    exact (hn hOne').elim
  · simpa [orbit] using h
  · have hn := hb.2 (1 - i) (by omega)
    rw [← h, orbit_from_orbit, show i + (1 - i) = 1 by omega] at hn
    exact (hn hOne).elim

theorem WindowOutgoing.unique_on_directed_orbit {ω : Config} {sites : Finset Vertex}
    {a b : Dart} (ha : WindowOutgoing ω sites a) (hb : WindowOutgoing ω sites b)
    {i : ℤ} (h : orbit ω a i = b) : a = b := by
  have he : orbit ω a.reverse (-i) = b.reverse := by
    rw [orbit_of_reverse, neg_neg, h]
  exact (Dart.reverse_reverse a) ▸ (Dart.reverse_reverse b) ▸
    congrArg Dart.reverse (ha.reverse_incoming.unique_on_directed_orbit hb.reverse_incoming he)

/-- An exterior change cannot alter an incoming boundary dart or its
backward half if the backward half lies outside the changed window. -/
theorem WindowIncoming.preserved {ω ω' : Config} {sites : Finset Vertex} {root : Dart}
    (h : WindowIncoming ω sites root) (he : ∀ x ∉ sites, ω' x = ω x) :
    WindowIncoming ω' sites root := by
  have hh (j : ℕ) : orbit ω' root (-(j : ℤ)) = orbit ω root (-(j : ℤ)) := by
    induction j with
    | zero => simp [orbit]
    | succ j ih =>
      have hi := h.2 (-(j : ℤ)) (by omega)
      have heq : (successor ω').symm (orbit ω root (-(j : ℤ))) =
          (successor ω).symm (orbit ω root (-(j : ℤ))) := by
        simp only [successor, Equiv.coe_fn_symm_mk, pairAtTail, he _ hi]
      have hashift (θ : Config) : (successor θ).symm (orbit θ root (-(j : ℤ))) =
          orbit θ root (-((j + 1 : ℕ) : ℤ)) := by
        apply (successor θ).injective
        rw [Equiv.apply_symm_apply, ← orbit_add_one]
        congr 1
        omega
      rw [← hashift, ih, heq, hashift]
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hr : -(((-i).toNat : ℕ) : ℤ) = i := by omega
  rw [← hr, hh]
  exact h.2 _ (by omega)

theorem WindowOutgoing.preserved {ω ω' : Config} {sites : Finset Vertex} {last : Dart}
    (h : WindowOutgoing ω sites last) (he : ∀ x ∉ sites, ω' x = ω x) :
    WindowOutgoing ω' sites last := by
  simpa using (h.reverse_incoming.preserved he).reverse_outgoing


theorem SameRay.symm {ω : Config} {a b : Dart} (h : SameRay ω a b) : SameRay ω b a := by
  obtain ⟨i, hi | hi⟩ := h
  · refine ⟨-i, Or.inl ?_⟩
    rw [← hi, orbit_from_orbit, add_neg_cancel]
    simp [orbit]
  · have hb : b = (orbit ω a i).reverse := by
      simpa using (congrArg Dart.reverse hi).symm
    refine ⟨i, Or.inr ?_⟩
    rw [hb, orbit_of_reverse, orbit_from_orbit, add_neg_cancel]
    simp [orbit]

theorem SameRay.trans {ω : Config} {a b c : Dart}
    (h₁ : SameRay ω a b) (h₂ : SameRay ω b c) : SameRay ω a c := by
  obtain ⟨i, hi | hi⟩ := h₁
  · obtain ⟨j, hj⟩ := h₂
    exact ⟨i + j, by simpa only [← orbit_from_orbit, hi] using hj⟩
  · have hb : b = (orbit ω a i).reverse := by
      simpa using (congrArg Dart.reverse hi).symm
    obtain ⟨j, hj⟩ := h₂
    rw [hb, orbit_of_reverse, orbit_from_orbit] at hj
    refine ⟨i + -j, ?_⟩
    rcases hj with hj | hj
    · exact Or.inr (by simpa using congrArg Dart.reverse hj)
    · exact Or.inl (by simpa using congrArg Dart.reverse hj)

theorem HasUniqueDoubleRay.sameRay {ω : Config} (h : HasUniqueDoubleRay ω)
    {e f : Dart} (he : ¬ Periodic ω e) (hf : ¬ Periodic ω f) : SameRay ω e f := by
  obtain ⟨root, _, hr⟩ := h
  exact (hr e he).symm.trans (hr f hf)

noncomputable def dartRank (d : Dart) : ℕ := @Encodable.encode Dart (Encodable.ofCountable Dart) d

/-- The two boundary darts of an oriented double ray. The orientation
is fixed by comparing the two inward darts at the ends. -/
structure OrderedWindowBoundary (ω : Config) (sites : Finset Vertex) (root last : Dart)
    (backward : Bool := false) : Prop where
  nonperiodic : ¬ Periodic ω root
  incoming : WindowIncoming ω sites root
  outgoing : WindowOutgoing ω sites last
  follows : ∃ i : ℤ, orbit ω root i = last
  ordered : if backward then dartRank last.reverse < dartRank root
    else dartRank root < dartRank last.reverse

theorem OrderedWindowBoundary.unique {ω : Config} {sites : Finset Vertex}
    (hu : HasUniqueDoubleRay ω) {a b c d : Dart} {backward : Bool}
    (h₁ : OrderedWindowBoundary ω sites a b backward) (h₂ : OrderedWindowBoundary ω sites c d backward) :
    a = c ∧ b = d := by
  obtain ⟨i, hi⟩ := h₁.follows
  obtain ⟨j, hj⟩ := h₂.follows
  obtain ⟨k, hk | hk⟩ := hu.sameRay h₁.nonperiodic h₂.nonperiodic
  · have hac : a = c := h₁.incoming.unique_on_directed_orbit h₂.incoming hk
    refine ⟨hac, h₁.outgoing.unique_on_directed_orbit h₂.outgoing (i := j - i) ?_⟩
    rw [← hi, orbit_from_orbit, show i + (j - i) = j by omega]
    rw [hac, hj]
  · have hck : c = (orbit ω a k).reverse := by
      simpa using (congrArg Dart.reverse hk).symm
    have hcb : c = b.reverse := h₂.incoming.unique_on_directed_orbit h₁.outgoing.reverse_incoming
      (i := k - i) (by
        rw [hck, orbit_of_reverse, orbit_from_orbit, show k + -(k - i) = i by omega, hi])
    have hda : d = a.reverse := h₂.outgoing.unique_on_directed_orbit h₁.incoming.reverse_outgoing
      (i := k - j) (by
        rw [← hj, hck, orbit_of_reverse, orbit_from_orbit, orbit_of_reverse,
          orbit_from_orbit, show k + -j + -(k - j) = 0 by omega]
        simp [orbit])
    have hord := h₂.ordered
    rw [hcb, hda, Dart.reverse_reverse] at hord
    have hord' := h₁.ordered
    cases backward <;> simp at hord hord' <;> exact ((lt_asymm hord') hord).elim


theorem exists_forward_time_of_periodic_orbit {ω : Config} {e : Dart}
    (h : Periodic ω e) (i : ℤ) : ∃ n : ℕ, orbit ω e i = (successor ω)^[n] e := by
  obtain ⟨m, hm, hcycle⟩ := h
  let times := (-i).toNat
  let period := times * m
  have hle : times ≤ period := Nat.le_mul_of_pos_right times hm
  have hle' : (times : ℤ) ≤ (period : ℤ) := by exact_mod_cast hle
  have hn₀ : 0 ≤ i + (period : ℤ) := by dsimp [times] at hle'; omega
  let n := (i + (period : ℤ)).toNat
  have hn : (n : ℤ) = i + (period : ℤ) := Int.toNat_of_nonneg hn₀
  have hp : Function.IsPeriodicPt (successor ω) m e := hcycle
  have hperiod : orbit ω e (period : ℤ) = e := by
    rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
    exact hp.const_mul times
  refine ⟨n, ?_⟩
  have hh : orbit ω e (n : ℤ) = (successor ω)^[n] e := by
    rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
  rw [← hh, hn, add_comm i (period : ℤ), ← orbit_from_orbit, hperiod]

theorem exists_forward_visit_reverse_iff {ω : Config} {e : Dart} (h : Periodic ω e)
    (x : Vertex) :
    (∃ n : ℕ, ((successor ω)^[n] e.reverse).tail = x) ↔
      ∃ n : ℕ, ((successor ω)^[n] e).tail = x := by
  have oneWay (d : Dart) (hd : Periodic ω d) :
      (∃ n : ℕ, ((successor ω)^[n] d.reverse).tail = x) →
        ∃ n : ℕ, ((successor ω)^[n] d).tail = x := by
    rintro ⟨n, hn⟩
    have hr : orbit ω d.reverse (n : ℤ) = (successor ω)^[n] d.reverse := by
      rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
    rw [← hr, orbit_of_reverse] at hn
    change (orbit ω d (-(n : ℤ))).head = x at hn
    rw [← successor_tail ω, ← orbit_add_one] at hn
    obtain ⟨m, hm⟩ := exists_forward_time_of_periodic_orbit hd (-(n : ℤ) + 1)
    rw [hm] at hn
    exact ⟨m, hn⟩
  exact ⟨oneWay e h, fun h' ↦ by
    simpa using oneWay e.reverse ((periodic_reverse ω e).mpr h) (by simpa using h')⟩

theorem decodeReleasedBase_reverse_tag {ω : Config} {tag : Dart} (h : Periodic ω tag)
    (root : Dart) (n : ℕ) (flags : Finset Vertex) :
    decodeReleasedBase ω root tag.reverse n flags = decodeReleasedBase ω root tag n flags := by
  classical
  have ht : (fun x : Vertex ↦ decide (x ∈ flags ∧
      ∃ j : ℕ, ((successor ω)^[j] tag.reverse).tail = x)) =
    (fun x : Vertex ↦ decide (x ∈ flags ∧
      ∃ j : ℕ, ((successor ω)^[j] tag).tail = x)) := by
    funext x
    simp [exists_forward_visit_reverse_iff h x]
  simp only [decodeReleasedBase, ht]


theorem AnchoredGap.released_orderedBoundary {ω : Config} {root last tag : Dart}
    {flags sites : Finset Vertex} (g : AnchoredGap ω root last tag flags)
    (hFlags : flags ⊆ sites) {backward : Bool} (h : OrderedWindowBoundary ω sites root last backward) :
    OrderedWindowBoundary g.released sites root last backward := by
  have ho (x : Vertex) (hx : x ∉ sites) : g.released x = ω x :=
    g.released_eq_of_ne_base x (fun he ↦ hx (he.symm ▸ hFlags g.base_flagged))
  obtain ⟨_, hp, hn⟩ := released_trace_between g.nonperiodic g.gap
  change ¬ Periodic g.released (orbit ω g.reference (g.lo - 1)) at hp
  rw [g.root_eq] at hp
  let n := (g.deleted.keptTimes (g.lo - 1) (g.hi - 1)).length
  change (successor g.released)^[(n - 1)] (orbit ω g.reference (g.lo - 1)) =
    orbit ω g.reference (g.hi - 1) at hn
  rw [g.root_eq, g.last_eq] at hn
  refine ⟨hp, h.incoming.preserved ho, h.outgoing.preserved ho, ⟨(n - 1 : ℕ), ?_⟩, h.ordered⟩
  rw [orbit, zpow_natCast, Equiv.Perm.coe_pow]
  exact hn

theorem exists_orderedWindowBoundary {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (sites : Finset Vertex) (hHit : ∃ i : ℤ, (orbit ω e i).tail ∈ sites) (backward : Bool := false) :
    ∃ root last : Dart, OrderedWindowBoundary ω sites root last backward := by
  classical
  let visits := (finite_orbit_visits he sites).toFinset
  obtain ⟨i, hi⟩ := hHit
  have hne : visits.Nonempty := ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  let a := visits.min' hne
  let b := visits.max' hne
  have ha : a ∈ visits := Finset.min'_mem _ _
  have hb : b ∈ visits := Finset.max'_mem _ _
  let root := orbit ω e (a - 1)
  let last := orbit ω e b
  have hroot : WindowIncoming ω sites root := by
    refine ⟨?_, fun j hj h ↦ ?_⟩
    · change (orbit ω e (a - 1)).head ∈ sites
      rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]
      exact (finite_orbit_visits he sites).mem_toFinset.mp ha
    · rw [show orbit ω root j = orbit ω e (a - 1 + j) from orbit_from_orbit ..] at h
      have hj' : (a - 1 + j) ∈ visits := (Set.Finite.mem_toFinset _).mpr h
      have hn := Finset.min'_le visits _ hj'
      change a ≤ _ at hn
      omega
  have hlast : WindowOutgoing ω sites last := by
    refine ⟨(finite_orbit_visits he sites).mem_toFinset.mp hb, fun j hj h ↦ ?_⟩
    rw [show orbit ω last j = orbit ω e (b + j) from orbit_from_orbit ..] at h
    have hj' : (b + j) ∈ visits := (Set.Finite.mem_toFinset _).mpr h
    have hn := Finset.le_max' visits _ hj'
    change _ ≤ b at hn
    omega
  have hA : a ≤ b := Finset.min'_le _ _ hb
  have hnp : ¬ Periodic ω root := fun hp ↦ he ((periodic_orbit_iff ω e _).mp hp)
  have hnp' : ¬ Periodic ω last.reverse := fun hp ↦
    he ((periodic_orbit_iff ω e _).mp ((periodic_reverse ω last).mp hp))
  let n := b - (a - 1)
  have hforward : orbit ω root n = last := by
    dsimp only [root]
    rw [orbit_from_orbit, show a - 1 + n = b by omega]
  have hreverse : orbit ω last.reverse n = root.reverse := by
    dsimp only [last]
    rw [orbit_of_reverse, orbit_from_orbit, show b + -n = a - 1 by omega]
  have hdistinct : root ≠ last.reverse := by
    intro h
    have hb' := (Dart.bond_eq_iff _ _).mpr (Or.inr h)
    have hn := orbit_bond_injective he hb'
    change a - 1 = b at hn
    omega
  have hir : dartRank root ≠ dartRank last.reverse :=
    fun h ↦ hdistinct ((@Encodable.encode_injective Dart (Encodable.ofCountable Dart)) h)
  have H₁ : (if backward then dartRank last.reverse < dartRank root
      else dartRank root < dartRank last.reverse) →
      ∃ root last : Dart, OrderedWindowBoundary ω sites root last backward :=
    fun h ↦ ⟨root, last, hnp, hroot, hlast, ⟨n, hforward⟩, h⟩
  have H₂ : (if backward then dartRank root < dartRank last.reverse
      else dartRank last.reverse < dartRank root) →
      ∃ root last : Dart, OrderedWindowBoundary ω sites root last backward := by
    intro h
    refine ⟨last.reverse, root.reverse, hnp', hlast.reverse_incoming, hroot.reverse_outgoing,
      ⟨n, hreverse⟩, ?_⟩
    simpa using h
  rcases lt_or_gt_of_ne hir with h | h <;> cases backward
  · exact H₁ h
  · exact H₂ h
  · exact H₂ h
  · exact H₁ h


theorem AnchoredGap.decode_fixed_bond {ω : Config} {root last tag d : Dart}
    {flags : Finset Vertex} (g : AnchoredGap ω root last d flags)
    (hd : d = tag ∨ d = tag.reverse) :
    decodeReleasedBase g.released root tag
      (releasedLengthThrough g.released root last) flags = some g.base := by
  have h := g.decode
  rcases hd with hd | hd
  · simpa only [hd] using h
  · have hp : Periodic g.released tag := (periodic_reverse g.released tag).mp
      (hd ▸ g.released_periodic_touch.1)
    rw [show decodeReleasedBase g.released root tag
        (releasedLengthThrough g.released root last) flags =
        decodeReleasedBase g.released root tag.reverse
          (releasedLengthThrough g.released root last) flags from
      (decodeReleasedBase_reverse_tag hp root _ flags).symm]
    simpa only [hd] using h

/-- The ordered boundary pair can be recovered from a unique output
double ray. Consequently the factor-two bound holds without recording
the anchors as extra output data. -/
theorem ordered_release_sum_le (q rate : ℝ) (sites flags : Finset Vertex)
    (hFlags : flags ⊆ sites) (tag : Dart) (sources : Finset Config) (release : Config → Config)
    {backward : Bool} (hsource : ∀ ω ∈ sources, ∃ root last d, ∃ g : AnchoredGap ω root last d flags,
      OrderedWindowBoundary ω sites root last backward ∧ (d = tag ∨ d = tag.reverse) ∧
      g.released = release ω)
    (hUnique : ∀ ω ∈ sources, HasUniqueDoubleRay (release ω)) :
    ∑ ω ∈ sources, ENNReal.ofReal (fillingMass q rate sites flags ω) ≤
      2 * ∑ ω ∈ sources.image release, ENNReal.ofReal (fillingMass q rate sites flags ω) := by
  classical
  let weight := fun ω ↦ ENNReal.ofReal (fillingMass q rate sites flags ω)
  refine le_trans (Surgery.sum_le_of_bounded_preimages sources (sources.image release) release
    weight weight 1 2 (fun ω hω ↦ Finset.mem_image_of_mem _ hω) ?_ ?_) (by simp [weight])
  · intro ω hω
    obtain ⟨_, _, _, g, _, _, hg⟩ := hsource ω hω
    rw [one_mul, ← hg]
    apply le_of_eq
    apply congrArg ENNReal.ofReal
    apply fillingMass_eq_of_agree_unflagged
    intro x _ hx
    exact (g.released_eq_of_ne_base x (fun h ↦ hx (h.symm ▸ g.base_flagged))).symm
  · intro out hout
    obtain ⟨ω₀, hω₀, hr₀⟩ := Finset.mem_image.mp hout
    obtain ⟨r₀, l₀, d₀, g₀, hb₀, hd₀, hg₀⟩ := hsource ω₀ hω₀
    have hb₀' := g₀.released_orderedBoundary hFlags hb₀
    have hdecode := g₀.decode_fixed_bond hd₀
    rw [hg₀, hr₀] at hb₀' hdecode
    let base := g₀.base
    have hprops (ω : Config) (hω : ω ∈ sources.filter fun i ↦ release i = out) :
        ω base ≠ out base ∧ ∀ x, x ≠ base → ω x = out x := by
      obtain ⟨ha, hOut⟩ := Finset.mem_filter.mp hω
      obtain ⟨r, l, d, g, hb, hd, hg⟩ := hsource ω ha
      have hbo := g.released_orderedBoundary hFlags hb
      have hU := hUnique ω ha
      rw [hOut] at hU
      rw [hg, hOut] at hbo
      obtain ⟨hr, hl⟩ := hbo.unique hU hb₀'
      have hh := g.decode_fixed_bond hd
      have heq := congrArg₂
        (fun r l ↦ decodeReleasedBase out r tag (releasedLengthThrough out r l) flags) hr hl
      rw [hg, hOut, heq, hdecode] at hh
      have hbase : g.base = base := Option.some.inj hh.symm
      rw [← hOut, ← hg, ← hbase]
      exact ⟨g.released_ne_base.symm, fun x hx ↦ (g.released_eq_of_ne_base x hx).symm⟩
    have hcap := Finset.card_le_card_of_injOn (s := sources.filter fun i ↦ release i = out)
      (t := Finset.univ.erase (out base)) (fun ω : Config ↦ ω base)
      (fun ω hω ↦ Finset.mem_erase.mpr ⟨(hprops ω hω).1, Finset.mem_univ _⟩)
      (by
        intro ω hω ω' hω' he
        funext x
        by_cases h : x = base
        · rwa [h]
        · exact ((hprops ω hω).2 x h).trans ((hprops ω' hω').2 x h).symm)
    exact hcap.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)

end Lorentz.UniqueRay
