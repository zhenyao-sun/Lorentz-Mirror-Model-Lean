module

public import Lorentz.Geometry
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace Lorentz.Surgery

open scoped ENNReal
open Function

/-- Sites of the tagged directed cycle, read from the output field itself. -/
noncomputable def cycleSites (ω : Config) (tag : Dart) : Finset Vertex :=
  (Finset.range (minimalPeriod (successor ω) tag)).image
    (fun n ↦ ((successor ω)^[n] tag).head)

/-- The heads of the interior darts, keeping both distinct visits as indexed
occurrences when this list is subsequently used for erasure. -/
noncomputable def terminalSites {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) : Finset Vertex :=
  ((stub.trace ω).dropLast.map Dart.head).toFinset

/-- Trace from a fixed window until the first occurrence of the tagged
physical bond in either orientation. The tagged dart's head is not read. -/
noncomputable def traceBeforeTag {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (tag : Dart) : List Dart :=
  (stub.trace ω).takeWhile (fun d ↦ decide (d.bond ≠ tag.bond))

theorem traceBeforeTag_of_split {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (tag hit : Dart) (pre post : List Dart)
    (htrace : stub.trace ω = pre ++ hit :: post) (hhit : hit.bond = tag.bond)
    (hpre : ∀ d ∈ pre, d.bond ≠ tag.bond) :
    traceBeforeTag stub ω tag = pre := by
  rw [traceBeforeTag, htrace, List.takeWhile_append_of_pos]
  · simp [hhit]
  · exact fun d hd ↦ decide_eq_true (hpre d hd)

noncomputable def contactWith (sites : Finset Vertex) (arrivals : List Arrival) : Option Arrival :=
  firstContact (fun x ↦ decide (x ∈ sites)) (erase Arrival.site arrivals)

/-- The lists certify the erasure of an observed prefix and the disjointness of
the replacement suffix. All quantities refer to occurrences in a single trace. -/
structure ContactPrefix (sites : Finset Vertex) (arrivals : List Arrival) (atSwitch : Arrival) where
  before : List Arrival
  suffix : List Arrival
  previous : List Arrival
  split : arrivals = before ++ suffix
  stack : eraseFrom Arrival.site [] before = atSwitch :: previous
  suffix_avoids : ∀ a ∈ suffix, a.site ∉ (atSwitch :: previous).map Arrival.site
  previous_misses : ∀ a ∈ previous, a.site ∉ sites
  base_hits : atSwitch.site ∈ sites

theorem ContactPrefix.recovers {sites : Finset Vertex} {arrivals : List Arrival}
    {atSwitch : Arrival} (h : ContactPrefix sites arrivals atSwitch) :
    contactWith sites arrivals = some atSwitch := by
  rw [contactWith, erase, h.split, eraseFrom_append, h.stack]
  exact firstContact_after_suffix_replacement (fun x ↦ decide (x ∈ sites))
    h.previous h.suffix atSwitch h.suffix_avoids
    (fun a ha ↦ by simpa using h.previous_misses a ha) (by simpa using h.base_hits)

/-- The strict-prefix rule for a first contact visited once. The prefix at
the base survives in the original erasure. Its sites miss the tested path
and every site of the original suffix. -/
theorem firstContact_split {sites : Finset Vertex} (before after : List Arrival)
    (base : Arrival) (hbefore : base.site ∉ before.map Arrival.site)
    (hafter : base.site ∉ after.map Arrival.site)
    (hfirst : contactWith sites (before ++ base :: after) = some base) :
    let previous := eraseFrom Arrival.site [] before
    base.site ∈ sites ∧
      (∀ a ∈ previous, a.site ∉ sites) ∧
      ∀ a ∈ after, a.site ∉ (base :: previous).map Arrival.site := by
  let previous := eraseFrom Arrival.site [] before
  have hsub := (eraseFrom_sublist Arrival.site [] before).subset
  have hfresh : base.site ∉ previous.map Arrival.site := by
    rintro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    exact hbefore (List.mem_map.mpr ⟨a, by simpa using hsub ha, he⟩)
  have hpush : eraseStep Arrival.site previous base = base :: previous :=
    eraseStep_of_fresh _ _ _ hfresh
  unfold contactWith firstContact erase at hfirst
  rw [eraseFrom_append, eraseFrom_cons, hpush] at hfirst
  have hbase : base.site ∈ sites := by simpa using List.find?_some hfirst
  have hsurvives : base ∈ eraseFrom Arrival.site (base :: previous) after :=
    List.mem_reverse.mp (List.mem_of_find?_eq_some hfirst)
  have hn : ((base :: previous).map Arrival.site).Nodup :=
    eraseStep_nodup Arrival.site previous base (eraseFrom_nodup Arrival.site [] before (by simp))
      |> (hpush ▸ ·)
  have hafterOld : ∀ a ∈ after, a.site ∉ previous.map Arrival.site :=
    avoids_strict_prefix_of_survives Arrival.site [] previous after base
      (by simpa using hn) (fun hm ↦ hafter (List.mem_map_of_mem hm)) hsurvives
  have hafterAll : ∀ a ∈ after, a.site ∉ (base :: previous).map Arrival.site := by
    intro a ha
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun he ↦ hafter (List.mem_map.mpr ⟨a, ha, he⟩), hafterOld a ha⟩
  rw [← List.nil_append (base :: previous),
    eraseFrom_append_of_avoids Arrival.site [] (base :: previous) after hafterAll,
    List.reverse_append, List.reverse_cons, List.append_assoc, List.find?_append] at hfirst
  have hnone : previous.reverse.find? (fun a ↦ decide (a.site ∈ sites)) = none := by
    cases he : previous.reverse.find? (fun a ↦ decide (a.site ∈ sites)) with
    | none => rfl
    | some z =>
      have hz : z ∈ previous := List.mem_reverse.mp (List.mem_of_find?_eq_some he)
      have heq : z = base := by simpa [he] using hfirst
      exact (hfresh (List.mem_map_of_mem (heq ▸ hz))).elim
  exact ⟨hbase, fun a ha ↦ by simpa using (List.find?_eq_none.mp hnone) a (List.mem_reverse.mpr ha),
    hafterAll⟩

/-- Build an output prefix certificate directly from the first contact
of the original erasure. At each continuation site, specify membership
in the tested input path or an occurrence in the original suffix. -/
def ContactPrefix.of_firstContact_replacement {sites : Finset Vertex}
    (before after later : List Arrival) (base : Arrival)
    (hbefore : base.site ∉ before.map Arrival.site)
    (hafter : base.site ∉ after.map Arrival.site)
    (hfirst : contactWith sites (before ++ base :: after) = some base)
    (hreplace : ∀ a ∈ later, a.site ≠ base.site ∧
      (a.site ∈ sites ∨ ∃ b ∈ after, b.site = a.site)) :
    ContactPrefix sites (before ++ base :: later) base := by
  let previous := eraseFrom Arrival.site [] before
  obtain ⟨hhit, hmiss, havoid⟩ := firstContact_split before after base hbefore hafter hfirst
  have hfresh : base.site ∉ previous.map Arrival.site := by
    rintro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    have hsub := (eraseFrom_sublist Arrival.site [] before).subset ha
    exact hbefore (List.mem_map.mpr ⟨a, by simpa using hsub, he⟩)
  refine ⟨before ++ [base], later, previous, by simp, ?_, ?_, hmiss, hhit⟩
  · rw [eraseFrom_append, eraseFrom_cons, eraseFrom_nil, eraseStep_of_fresh _ _ _ hfresh]
  · intro a ha hm
    have ⟨hne, hmemb⟩ := hreplace a ha
    rcases hmemb with hs | ⟨b, hb, he⟩
    · simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hne hm
      · obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
        exact hmiss z hz (he.symm ▸ hs)
    · exact havoid b hb (he.symm ▸ hm)

/-- The tested trace may also change at the switch. Its new sites may
come from either the originally tested arm or the original route suffix,
which is exactly the decomposition of a rooted leftover. The other arm
may already have touched the strict prefix. -/
def ContactPrefix.of_firstContact_changed_target {oldSites newSites : Finset Vertex}
    (before after later : List Arrival) (base : Arrival)
    (hbefore : base.site ∉ before.map Arrival.site)
    (hafter : base.site ∉ after.map Arrival.site)
    (hfirst : contactWith oldSites (before ++ base :: after) = some base)
    (hnew : base.site ∈ newSites)
    (hnewSites : ∀ x ∈ newSites, x ∈ oldSites ∨ ∃ b ∈ after, b.site = x)
    (hreplace : ∀ a ∈ later, a.site ≠ base.site ∧
      (a.site ∈ oldSites ∨ ∃ b ∈ after, b.site = a.site)) :
    ContactPrefix newSites (before ++ base :: later) base := by
  let p := ContactPrefix.of_firstContact_replacement before after later base hbefore hafter hfirst hreplace
  have hg := firstContact_split before after base hbefore hafter hfirst
  refine ⟨p.before, p.suffix, p.previous, p.split, p.stack, p.suffix_avoids, ?_, hnew⟩
  intro a ha htest
  change a ∈ eraseFrom Arrival.site [] before at ha
  rcases hnewSites a.site htest with htest | ⟨b, hb, he⟩
  · exact hg.2.1 a ha htest
  · apply hg.2.2 b hb
    simp only [List.map_cons, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨a, ha, he.symm⟩)

abbrev OldChoiceSet (p : Pairing) := (Finset.univ.erase p : Finset Pairing)

theorem mem_oldChoiceSet {p q : Pairing} : q ∈ OldChoiceSet p ↔ q ≠ p := by
  simp [OldChoiceSet]

/-- The inverse record stores the two oriented output stubs and the bounded
discrete choices used to specify their roles. -/
structure TwoSwitchRecord (inside : Finset Vertex) where
  left : CutStub inside
  right : CutStub inside
  gap : ℕ
  leftIsFirstRole : Bool

noncomputable def TwoSwitchRecord.first {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (output : Config) (joined : Finset Vertex) : Option Arrival :=
  contactWith joined (indexedArrivals (r.left.trace output).dropLast)

/-- The right leftover is read in the output field. The left window is
replayed after the first undo. In the rooted case it is stopped strictly
before the tag, so it cannot continue down the first arm. -/
noncomputable def TwoSwitchRecord.second {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (output : Config) (first : Arrival) (oldFirst : Pairing) (stopAt : Option Dart) : Option Arrival :=
  let restored := switch output first.site oldFirst
  let leftTrace := match stopAt with
    | none => (r.left.trace restored).dropLast
    | some tag => traceBeforeTag r.left restored tag
  contactWith (terminalSites r.right output) (indexedArrivals leftTrace)

noncomputable def TwoSwitchRecord.candidates {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (output : Config) (joined : Finset Vertex) (stopAt : Option Dart) : Finset Config := by
  classical
  exact match r.first output joined with
    | none => ∅
    | some a => (OldChoiceSet (output a.site)).biUnion fun oldFirst ↦
        match r.second output a oldFirst stopAt with
        | none => ∅
        | some b => (OldChoiceSet (output b.site)).image fun oldSecond ↦
            switch (switch output a.site oldFirst) b.site oldSecond

theorem TwoSwitchRecord.candidates_card_le {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (output : Config) (joined : Finset Vertex) (stopAt : Option Dart) :
    (r.candidates output joined stopAt).card ≤ 4 := by
  classical
  unfold candidates
  split
  · simp
  · rename_i a _
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ p ∈ OldChoiceSet (output a.site), 2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split
        · simp
        · exact Finset.card_image_le.trans (card_distinct_old_pairings _).le
      _ = 4 := by rw [Finset.sum_const, nsmul_eq_mul, card_distinct_old_pairings]; rfl

/-- If the forward construction supplied the two erasure decompositions,
the candidate list contains the original field. Four candidates suffice
per output record, including when either switch site had more than one visit. -/
theorem TwoSwitchRecord.reconstruct {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (old : Config) (joined : Finset Vertex) (stopAt : Option Dart)
    (a b : Arrival) (p q : Pairing) (hab : a.site ≠ b.site)
    (hp : p ≠ old a.site) (hq : q ≠ old b.site)
    (ha : r.first (switch (switch old a.site p) b.site q) joined = some a)
    (hb : r.second (switch (switch old a.site p) b.site q) a (old a.site) stopAt = some b) :
    old ∈ r.candidates (switch (switch old a.site p) b.site q) joined stopAt := by
  classical
  let out := switch (switch old a.site p) b.site q
  have hap : out a.site = p := by
    dsimp [out]
    rw [switch_eq_of_ne _ _ _ _ hab, switch_at]
  have hbq : out b.site = q := switch_at _ _ _
  change r.first out joined = some a at ha
  change r.second out a (old a.site) stopAt = some b at hb
  change old ∈ r.candidates out joined stopAt
  rw [candidates, ha]
  refine Finset.mem_biUnion.mpr ⟨old a.site, mem_oldChoiceSet.mpr (hap ▸ Ne.symm hp), ?_⟩
  rw [hb]
  refine Finset.mem_image.mpr ⟨old b.site, mem_oldChoiceSet.mpr (hbq ▸ Ne.symm hq), ?_⟩
  dsimp [out]
  rw [switch_comm (switch old a.site p) hab.symm q (old a.site), switch_restore, switch_restore]

/-- Rooted decoder with the cycle and stopped trace both computed from the
output field, and with two actual oriented leftover stubs. -/
noncomputable def TwoSwitchRecord.rootedCandidates {inside : Finset Vertex}
    (r : TwoSwitchRecord inside) (output : Config) (tag : Dart) : Finset Config :=
  r.candidates output (cycleSites output tag) (some tag)

theorem TwoSwitchRecord.rootedCandidates_card_le {inside : Finset Vertex}
    (r : TwoSwitchRecord inside) (output : Config) (tag : Dart) :
    (r.rootedCandidates output tag).card ≤ 4 :=
  r.candidates_card_le output (cycleSites output tag) (some tag)

/-- Erase the restored trace used for the second contact query. This is kept
separate from the query so a splice proof can work with its exact finite input. -/
noncomputable def TwoSwitchRecord.secondArrivals {inside : Finset Vertex}
    (r : TwoSwitchRecord inside) (output : Config) (a : Arrival) (oldFirst : Pairing)
    (stopAt : Option Dart) : List Arrival :=
  indexedArrivals (match stopAt with
    | none => (r.left.trace (switch output a.site oldFirst)).dropLast
    | some tag => traceBeforeTag r.left (switch output a.site oldFirst) tag)

theorem TwoSwitchRecord.second_eq {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (output : Config) (a : Arrival) (oldFirst : Pairing) (stopAt : Option Dart) :
    r.second output a oldFirst stopAt =
      contactWith (terminalSites r.right output) (r.secondArrivals output a oldFirst stopAt) :=
  rfl

/-- This certificate refers to the real output traces and the real once-restored
trace, rather than to arbitrary lists. In the rooted application take
`joined = cycleSites output tag` and `stopAt = some tag`. -/
structure TwoSwitchCertificate {inside : Finset Vertex} (r : TwoSwitchRecord inside)
    (old output : Config) (joined : Finset Vertex) (stopAt : Option Dart) where
  firstArrival : Arrival
  secondArrival : Arrival
  firstPairing : Pairing
  secondPairing : Pairing
  distinctSites : firstArrival.site ≠ secondArrival.site
  firstChanges : firstPairing ≠ old firstArrival.site
  secondChanges : secondPairing ≠ old secondArrival.site
  field : output = switch (switch old firstArrival.site firstPairing)
    secondArrival.site secondPairing
  firstPrefix : ContactPrefix joined (indexedArrivals (r.left.trace output).dropLast) firstArrival
  secondPrefix : ContactPrefix (terminalSites r.right output)
    (r.secondArrivals output firstArrival (old firstArrival.site) stopAt) secondArrival

theorem TwoSwitchCertificate.mem_candidates {inside : Finset Vertex}
    {r : TwoSwitchRecord inside} {old output : Config} {joined : Finset Vertex} {stopAt : Option Dart}
    (cert : TwoSwitchCertificate r old output joined stopAt) :
    old ∈ r.candidates output joined stopAt := by
  obtain ⟨a, b, p, q, hab, hp, hq, rfl, hc, hd⟩ := cert
  exact r.reconstruct old joined stopAt a b p q hab hp hq hc.recovers hd.recovers

theorem TwoSwitchCertificate.agree_off_sites {inside : Finset Vertex}
    {r : TwoSwitchRecord inside} {old output : Config} {joined : Finset Vertex} {stopAt : Option Dart}
    (cert : TwoSwitchCertificate r old output joined stopAt) {x : Vertex}
    (ha : x ≠ cert.firstArrival.site) (hb : x ≠ cert.secondArrival.site) :
    old x = output x := by
  rw [cert.field, switch_eq_of_ne _ _ _ _ hb, switch_eq_of_ne _ _ _ _ ha]

/-- Record-level inverse bound. For a left/right terminal record enumerated in
the output field, the physical input is one of at most four decoded fields. -/
theorem card_le_twoSwitchRecords_mul_four {ι : Type*} {inside : Finset Vertex}
    (witnesses : Finset ι) (records : Finset (TwoSwitchRecord inside))
    (record : ι → TwoSwitchRecord inside) (old : ι → Config)
    (output : Config) (joined : Finset Vertex) (stopAt : Option Dart)
    (hr : ∀ i ∈ witnesses, record i ∈ records)
    (hinj : (↑witnesses : Set ι).InjOn (fun i ↦ (record i, old i)))
    (hc : ∀ i ∈ witnesses, Nonempty (TwoSwitchCertificate (record i) (old i) output joined stopAt)) :
    witnesses.card ≤ records.card * 4 := by
  classical
  let all := records.biUnion fun r ↦ (r.candidates output joined stopAt).image (Prod.mk r)
  have hle : witnesses.card ≤ all.card := by
    apply Finset.card_le_card_of_injOn (fun i ↦ (record i, old i)) _ hinj
    intro i hi
    change (record i, old i) ∈ all
    exact Finset.mem_biUnion.mpr ⟨record i, hr i hi,
      Finset.mem_image_of_mem _ (hc i hi).some.mem_candidates⟩
  refine hle.trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ records, 4 := Finset.sum_le_sum fun r _ ↦
      Finset.card_image_le.trans (r.candidates_card_le output joined stopAt)
    _ = _ := by simp

/-- Integrate the two-switch finite-energy estimate over actual output
records. The remaining geometric inputs are record admissibility, the
record cap, and the checked prefix certificates. -/
theorem sum_twoSwitch_record_weights {ι ο : Type*} [DecidableEq ο] {inside : Finset Vertex}
    (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex)
    (inputs : Finset ι) (outputs : Finset ο) (output : ι → ο)
    (record : ι → TwoSwitchRecord inside) (records : ο → Finset (TwoSwitchRecord inside))
    (old : ι → Config) (new : ο → Config) (joined : ο → Finset Vertex)
    (stopAt : Option Dart) (recordCap : ℕ)
    (cert : ∀ i, TwoSwitchCertificate (record i) (old i) (new (output i)) (joined (output i)) stopAt)
    (hsites : ∀ i ∈ inputs, (cert i).firstArrival.site ∈ sites ∧
      (cert i).secondArrival.site ∈ sites)
    (houtput : ∀ i ∈ inputs, output i ∈ outputs)
    (hrecord : ∀ i ∈ inputs, record i ∈ records (output i))
    (hcap : ∀ o ∈ outputs, (records o).card ≤ recordCap)
    (hinj : ∀ o ∈ outputs, (↑(inputs.filter fun i ↦ output i = o) : Set ι).InjOn
      (fun i ↦ (record i, old i))) :
    ∑ i ∈ inputs, iidLaw q hq (patternCylinder sites (old i)) ≤
      ((recordCap * 4 : ℕ) : ℝ≥0∞) * finiteEnergy q ^ 2 *
        ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites (new o)) := by
  let changed (i : ι) : Finset Vertex := {(cert i).firstArrival.site, (cert i).secondArrival.site}
  refine sum_patternCylinder_le_of_bounded_preimages q hq sites changed inputs outputs output
    old new 2 (recordCap * 4) houtput ?_ ?_ ?_ ?_
  · intro i hi x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact hx ▸ (hsites i hi).1
    · exact (Finset.mem_singleton.mp hx) ▸ (hsites i hi).2
  · intro i _
    exact Finset.card_insert_le _ _ |>.trans (by simp)
  · intro i _ x hx
    have ha : x ≠ (cert i).firstArrival.site := fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h))
    have hb : x ≠ (cert i).secondArrival.site := fun h ↦
      hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    exact (cert i).agree_off_sites ha hb
  · intro o ho
    refine (card_le_twoSwitchRecords_mul_four (inputs.filter fun i ↦ output i = o) (records o)
      record old (new o) (joined o) stopAt ?_ (hinj o ho) ?_).trans
      (Nat.mul_le_mul_right 4 (hcap o ho))
    · intro i hi
      obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
      simpa only [he] using hrecord i hi
    · intro i hi
      obtain ⟨_, he⟩ := Finset.mem_filter.mp hi
      simpa only [he] using Nonempty.intro (cert i)

/-- The earlier traversal of the route in the entrance proof uses just
one leftover and the joined local path. -/
noncomputable def oneSwitchCandidates {inside : Finset Vertex} (left : CutStub inside)
    (output : Config) (joined : Finset Vertex) : Finset Config := by
  classical
  exact match contactWith joined (indexedArrivals (left.trace output).dropLast) with
    | none => ∅
    | some a => (OldChoiceSet (output a.site)).image (switch output a.site)

theorem oneSwitchCandidates_card_le {inside : Finset Vertex} (left : CutStub inside)
    (output : Config) (joined : Finset Vertex) :
    (oneSwitchCandidates left output joined).card ≤ 2 := by
  classical
  unfold oneSwitchCandidates
  split
  · simp
  · exact Finset.card_image_le.trans (card_distinct_old_pairings _).le

theorem mem_oneSwitchCandidates {inside : Finset Vertex} (left : CutStub inside)
    (old : Config) (joined : Finset Vertex) (a : Arrival) (p : Pairing)
    (hp : p ≠ old a.site)
    (h : ContactPrefix joined (indexedArrivals (left.trace (switch old a.site p)).dropLast) a) :
    old ∈ oneSwitchCandidates left (switch old a.site p) joined := by
  classical
  rw [oneSwitchCandidates, h.recovers]
  refine Finset.mem_image.mpr ⟨old a.site, ?_, switch_restore old a.site p⟩
  rw [switch_at, mem_oldChoiceSet]
  exact hp.symm

/-- Enumerate records from the two finite lists of admissible oriented
leftovers, the fixed gap choices, and the bit identifying the left role. -/
noncomputable def twoSwitchRecords {inside : Finset Vertex}
    (left right : Finset (CutStub inside)) (gaps : Finset ℕ) : Finset (TwoSwitchRecord inside) := by
  classical
  exact ((left ×ˢ right) ×ˢ (gaps ×ˢ (Finset.univ : Finset Bool))).image
    fun ((l, r), (gap, role)) ↦ ⟨l, r, gap, role⟩

theorem mem_twoSwitchRecords {inside : Finset Vertex} {left right : Finset (CutStub inside)}
    {gaps : Finset ℕ} {r : TwoSwitchRecord inside} :
    r ∈ twoSwitchRecords left right gaps ↔ r.left ∈ left ∧ r.right ∈ right ∧ r.gap ∈ gaps := by
  classical
  rcases r with ⟨l, r, gap, role⟩
  simp [twoSwitchRecords, and_assoc, and_left_comm, and_comm]

theorem twoSwitchRecords_card_le {inside : Finset Vertex}
    (left right : Finset (CutStub inside)) (gaps : Finset ℕ) :
    (twoSwitchRecords left right gaps).card ≤ left.card * right.card * (gaps.card * 2) := by
  classical
  unfold twoSwitchRecords
  exact Finset.card_image_le.trans (by simp)

theorem twoSwitchRecords_card_le_of_caps {inside : Finset Vertex}
    (left right : Finset (CutStub inside)) (gaps : Finset ℕ) {k g : ℕ}
    (hl : left.card ≤ k) (hr : right.card ≤ k) (hg : gaps.card ≤ g) :
    (twoSwitchRecords left right gaps).card ≤ k ^ 2 * (g * 2) := by
  refine (twoSwitchRecords_card_le left right gaps).trans ?_
  rw [pow_two]
  gcongr

/-- If each good input has enough available surgeries, its weight contributes
at least that many times to the witness sum. This supplies the forward
inequality paired with the bounded inverse weight estimate. -/
theorem mul_sum_le_weighted_witnesses {ι w : Type*} [DecidableEq ι]
    (inputs : Finset ι) (witnesses : Finset w) (input : w → ι)
    (weight : ι → ℝ≥0∞) (multiplicity : ℕ)
    (hmap : ∀ w ∈ witnesses, input w ∈ inputs)
    (hmany : ∀ i ∈ inputs, multiplicity ≤ (witnesses.filter fun x ↦ input x = i).card) :
    (multiplicity : ℝ≥0∞) * ∑ i ∈ inputs, weight i ≤ ∑ w ∈ witnesses, weight (input w) := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmap (fun w ↦ weight (input w))]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc
    _ ≤ ((witnesses.filter fun x ↦ input x = i).card : ℝ≥0∞) * weight i :=
      mul_le_mul' (Nat.cast_le.mpr (hmany i hi)) le_rfl
    _ = ∑ w ∈ witnesses.filter (fun x ↦ input x = i), weight i := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [(Finset.mem_filter.mp hw).2]

end Lorentz.Surgery
