module

public import Lorentz.FiniteTrace
public import Mathlib.Data.List.TakeWhile

@[expose] public section

namespace Lorentz.Surgery

section Erasure

variable {α β : Type*} [DecidableEq β]

/-- The newest surviving occurrence is at the head of the stack. A repeat
discards the new occurrence, preserving the original occurrence at its base. -/
def eraseStep (site : α → β) (stack : List α) (arrival : α) : List α :=
  if site arrival ∈ stack.map site then
    stack.dropWhile (fun a ↦ decide (site a ≠ site arrival))
  else arrival :: stack

def eraseFrom (site : α → β) (stack arrivals : List α) : List α :=
  arrivals.foldl (eraseStep site) stack

/-- Chronological erasure in travel order. -/
def erase (site : α → β) (arrivals : List α) : List α :=
  (eraseFrom site [] arrivals).reverse

theorem eraseStep_of_fresh (site : α → β) (stack : List α) (arrival : α)
    (h : site arrival ∉ stack.map site) :
    eraseStep site stack arrival = arrival :: stack := by
  simp [eraseStep, h]

/-- At a repeat, the surviving stack starts at the old occurrence. -/
theorem eraseStep_at_base (site : α → β) (recent older : List α) (base arrival : α)
    (hsite : site arrival = site base) (hfresh : site base ∉ recent.map site) :
    eraseStep site (recent ++ base :: older) arrival = base :: older := by
  have hmem : site arrival ∈ (recent ++ base :: older).map site := by simp [hsite]
  rw [eraseStep, ite_eq_left hmem, List.dropWhile_append_of_pos]
  · simp [hsite]
  · intro a ha
    exact decide_eq_true (fun he ↦ hfresh (List.mem_map.mpr ⟨a, ha, he.trans hsite⟩))

theorem eraseStep_sublist (site : α → β) (stack : List α) (arrival : α) :
    List.Sublist (eraseStep site stack arrival) (arrival :: stack) := by
  unfold eraseStep
  split
  · exact (List.dropWhile_sublist _).cons _
  · exact List.Sublist.refl _

theorem eraseStep_nodup (site : α → β) (stack : List α) (arrival : α)
    (h : (stack.map site).Nodup) : ((eraseStep site stack arrival).map site).Nodup := by
  unfold eraseStep
  split
  · exact ((List.dropWhile_sublist _).map site).nodup h
  · simpa using List.nodup_cons.mpr ⟨by assumption, h⟩

@[simp] theorem eraseFrom_nil (site : α → β) (stack : List α) :
    eraseFrom site stack [] = stack := rfl

@[simp] theorem eraseFrom_cons (site : α → β) (stack : List α) (a : α) (arrivals : List α) :
    eraseFrom site stack (a :: arrivals) = eraseFrom site (eraseStep site stack a) arrivals := rfl

theorem eraseFrom_append (site : α → β) (stack left right : List α) :
    eraseFrom site stack (left ++ right) = eraseFrom site (eraseFrom site stack left) right :=
  List.foldl_append

theorem eraseFrom_sublist (site : α → β) (stack arrivals : List α) :
    List.Sublist (eraseFrom site stack arrivals) (arrivals.reverse ++ stack) := by
  induction arrivals generalizing stack with
  | nil => simp
  | cons a tail ih =>
    rw [eraseFrom_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (ih _).trans ((eraseStep_sublist site stack a).append_left tail.reverse)

theorem eraseFrom_nodup (site : α → β) (stack arrivals : List α)
    (h : (stack.map site).Nodup) : ((eraseFrom site stack arrivals).map site).Nodup := by
  induction arrivals generalizing stack with
  | nil => exact h
  | cons a tail ih => exact ih _ (eraseStep_nodup site stack a h)

theorem erase_sublist (site : α → β) (arrivals : List α) : List.Sublist (erase site arrivals) arrivals := by
  simpa [erase] using (eraseFrom_sublist site [] arrivals).reverse

theorem erase_nodup (site : α → β) (arrivals : List α) :
    ((erase site arrivals).map site).Nodup := by
  rw [erase, List.map_reverse, List.nodup_reverse]
  exact eraseFrom_nodup site [] arrivals (by simp)

/-- An occurrence absent from both the stack and later input cannot reappear. -/
theorem not_mem_eraseFrom (site : α → β) {stack arrivals : List α} {a : α}
    (hs : a ∉ stack) (ha : a ∉ arrivals) : a ∉ eraseFrom site stack arrivals := by
  intro h
  exact (by simpa [hs, ha] using (eraseFrom_sublist site stack arrivals).subset h : False)

theorem eraseStep_append_of_avoids (site : α → β) (recent older : List α) (a : α)
    (h : site a ∉ older.map site) :
    eraseStep site (recent ++ older) a = eraseStep site recent a ++ older := by
  by_cases ha : site a ∈ recent.map site
  · have hsome : site a ∈ (recent ++ older).map site := by simp [ha]
    rw [eraseStep, ite_eq_left hsome, eraseStep, ite_eq_left ha, List.dropWhile_append]
    split
    · rename_i hall
      have hall' := List.dropWhile_eq_nil_iff.mp (List.isEmpty_iff.mp hall)
      obtain ⟨x, hx, he⟩ := List.mem_map.mp ha
      simpa [he] using hall' x hx
    · rfl
  · simp [eraseStep, ha, h]

/-- A preserved prefix can be supplied as an opaque suffix of the reverse stack. -/
theorem eraseFrom_append_of_avoids (site : α → β) (recent older arrivals : List α)
    (h : ∀ a ∈ arrivals, site a ∉ older.map site) :
    eraseFrom site (recent ++ older) arrivals = eraseFrom site recent arrivals ++ older := by
  induction arrivals generalizing recent with
  | nil => rfl
  | cons a tail ih =>
    simp only [eraseFrom_cons]
    rw [eraseStep_append_of_avoids site recent older a (h a (by simp))]
    exact ih _ (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- An excursion closed at the base restores precisely the incoming stack,
including the old base index. The excursion interior avoids the strict prefix and base. -/
theorem eraseFrom_closed_excursion (site : α → β) (older interior : List α) (base close : α)
    (hclose : site close = site base)
    (havoid : ∀ a ∈ interior, site a ∉ (base :: older).map site) :
    eraseFrom site (base :: older) (interior ++ [close]) = base :: older := by
  have hfresh : site base ∉ (eraseFrom site [] interior).map site := by
    rintro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    have hai : a ∈ interior := by
      simpa using (eraseFrom_sublist site [] interior).subset ha
    exact havoid a hai (by simp [he])
  rw [eraseFrom_append, ← List.nil_append (base :: older),
    eraseFrom_append_of_avoids site [] (base :: older) interior havoid]
  simpa only [List.nil_append, eraseFrom_cons, eraseFrom_nil] using
    eraseStep_at_base site (eraseFrom site [] interior) older base close hclose hfresh

/-- A later hit of the strict prefix erases the marked occurrence. If that
occurrence is never supplied again, survival certifies avoidance. -/
theorem avoids_strict_prefix_of_survives (site : α → β)
    (recent older arrivals : List α) (base : α)
    (hnodup : (((recent ++ [base]) ++ older).map site).Nodup)
    (hunique : base ∉ arrivals)
    (hsurvives : base ∈ eraseFrom site (recent ++ base :: older) arrivals) :
    ∀ a ∈ arrivals, site a ∉ older.map site := by
  induction arrivals generalizing recent with
  | nil => simp
  | cons a later ih =>
    have hsep : List.Disjoint ((recent ++ [base]).map site) (older.map site) := by
      rw [List.map_append, List.nodup_append] at hnodup
      exact fun x hx hy ↦ hnodup.2.2 x hx x hy rfl
    have hstack : recent ++ base :: older = (recent ++ [base]) ++ older := by simp
    have hav : site a ∉ older.map site := by
      intro hold
      have hfresh : ∀ x ∈ recent ++ [base], decide (site x ≠ site a) = true := by
        intro x hx
        exact decide_eq_true (fun h ↦ hsep (List.mem_map.mpr ⟨x, hx, h⟩) hold)
      have hall : site a ∈ ((recent ++ [base]) ++ older).map site := by simp [hold]
      have herr : eraseStep site (recent ++ base :: older) a =
          older.dropWhile (fun x ↦ decide (site x ≠ site a)) := by
        rw [hstack, eraseStep, ite_eq_left hall, List.dropWhile_append_of_pos hfresh]
      have hbase : base ∉ older := by
        intro hb
        exact hsep (by simp) (List.mem_map_of_mem hb)
      rw [eraseFrom_cons, herr] at hsurvives
      exact not_mem_eraseFrom site
        (fun hb ↦ hbase ((List.dropWhile_sublist _).subset hb))
        (fun hb ↦ hunique (List.mem_cons_of_mem _ hb)) hsurvives
    rw [eraseFrom_cons, hstack, eraseStep_append_of_avoids site (recent ++ [base]) older a hav] at hsurvives
    by_cases heq : site a = site base
    · have hbase : site base ∉ recent.map site := by
        have hfront := (List.nodup_append.mp (by simpa only [List.map_append] using hnodup)).1
        have hcross := (List.nodup_append.mp (by simpa only [List.map_append] using hfront)).2.2
        exact fun hm ↦ hcross (site base) hm (site base) (by simp) rfl
      have hz := eraseStep_at_base site recent [] base a heq hbase
      rw [show eraseStep site (recent ++ [base]) a = [base] from hz, List.singleton_append] at hsurvives
      have htail : ∀ x ∈ later, site x ∉ older.map site :=
        ih [] (by
          rw [List.nil_append, List.singleton_append]
          rw [← hstack, List.map_append] at hnodup
          exact (List.nodup_append.mp hnodup).2.1)
          (fun hb ↦ hunique (List.mem_cons_of_mem _ hb)) hsurvives
      grind
    · have hs : site a ∉ ([base] : List α).map site := by simpa using heq
      rw [eraseStep_append_of_avoids site recent [base] a hs] at hsurvives
      have hactual := eraseStep_nodup site ((recent ++ [base]) ++ older) a hnodup
      rw [eraseStep_append_of_avoids site (recent ++ [base]) older a hav,
        eraseStep_append_of_avoids site recent [base] a hs] at hactual
      have htail := ih _ hactual (fun hb ↦ hunique (List.mem_cons_of_mem _ hb)) (by
        simpa only [List.append_assoc, List.singleton_append] using hsurvives)
      grind

end Erasure

/-- The occurrence identity includes the incoming direction and travel time. -/
structure Arrival where
  dart : Dart
  time : ℕ
  deriving DecidableEq

def Arrival.site (a : Arrival) : Vertex := a.dart.head

def indexedArrivals (darts : List Dart) : List Arrival :=
  darts.zipIdx.map fun (dart, i) ↦ ⟨dart, i + 1⟩

/-- Include the start site at time zero. Its incoming dart is a formal
representative and is excluded by queries for surviving incoming edges. -/
def eraseDarts (start : Dart) (darts : List Dart) : List Arrival :=
  erase Arrival.site (⟨start, 0⟩ :: indexedArrivals darts)

/-- Erase the interior arrivals of a terminal path. The outward dart and
outside lattice vertices are excluded, since geometric cut points lie inside
the two crossing bonds. The inward dart still supplies the first arrival. -/
noncomputable def eraseCutTrace {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) : List Arrival :=
  erase Arrival.site (indexedArrivals (stub.trace ω).dropLast)

theorem eraseCutTrace_sublist {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) :
    List.Sublist (eraseCutTrace stub ω) (indexedArrivals (stub.trace ω).dropLast) :=
  erase_sublist Arrival.site _

theorem eraseCutTrace_nodup {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) : ((eraseCutTrace stub ω).map Arrival.site).Nodup :=
  erase_nodup Arrival.site _

theorem eraseCutTrace_eq_of_agree_on_reads {inside : Finset Vertex} (stub : CutStub inside)
    {ω ω' : Config} (h : ∀ x ∈ stub.readSites ω, ω x = ω' x) :
    eraseCutTrace stub ω = eraseCutTrace stub ω' := by
  rw [eraseCutTrace, eraseCutTrace, stub.trace_eq_of_agree_on_reads h]


end Lorentz.Surgery

namespace Lorentz.Surgery

/-- Read the last surviving incoming edge strictly before a marked time.
The reverse stack returned by `eraseFrom` supplies the travel order. -/
def recoverBase (reverseStack : List Arrival) (mark : ℕ) : Option Arrival :=
  reverseStack.find? fun a ↦ decide (0 < a.time ∧ a.time < mark)

theorem recoverBase_eq {recent older : List Arrival} {base : Arrival} {mark : ℕ}
    (hbase : 0 < base.time ∧ base.time < mark)
    (hnew : ∀ a ∈ recent, mark ≤ a.time) :
    recoverBase (recent ++ base :: older) mark = some base := by
  have hnone : recent.find? (fun a ↦ decide (0 < a.time ∧ a.time < mark)) = none := by
    apply List.find?_eq_none.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    exact fun h ↦ (Nat.not_lt_of_le (hnew a ha)) h.2
  rw [recoverBase, List.find?_append, hnone, List.find?_cons]
  simp [hbase]

/-- When the marked time is in a closed inserted excursion, the last
surviving incoming edge before it identifies the old base. -/
theorem recoverBase_after_excursion
    {older interior later : List Arrival} {base close : Arrival} {mark : ℕ}
    (hclose : close.site = base.site)
    (hinterior : ∀ a ∈ interior, a.site ∉ (base :: older).map Arrival.site)
    (hlater : ∀ a ∈ later, a.site ∉ (base :: older).map Arrival.site)
    (hbase : 0 < base.time ∧ base.time < mark)
    (hnew : ∀ a ∈ later, mark ≤ a.time) :
    recoverBase (eraseFrom Arrival.site (base :: older) (interior ++ [close] ++ later)) mark =
      some base := by
  rw [eraseFrom_append, eraseFrom_closed_excursion Arrival.site older interior base close hclose hinterior]
  rw [← List.nil_append (base :: older), eraseFrom_append_of_avoids Arrival.site [] _ later hlater]
  exact recoverBase_eq hbase (fun a ha ↦ hnew a (by
    simpa using (eraseFrom_sublist Arrival.site [] later).subset ha))

/-- A trace determines the first surviving marked-site contact in travel order. -/
def firstContact (siteTest : Vertex → Bool) (kept : List Arrival) : Option Arrival :=
  kept.find? fun a ↦ siteTest a.site

/-- A replacement suffix that avoids the stack prefix preserves the same
first contact, provided the tested path misses the strict prefix. -/
theorem firstContact_after_suffix_replacement
    (siteTest : Vertex → Bool) (older later : List Arrival) (base : Arrival)
    (havoid : ∀ a ∈ later, a.site ∉ (base :: older).map Arrival.site)
    (hmiss : ∀ a ∈ older, ¬siteTest a.site)
    (hbase : siteTest base.site) :
    firstContact siteTest (eraseFrom Arrival.site (base :: older) later).reverse = some base := by
  rw [← List.nil_append (base :: older), eraseFrom_append_of_avoids Arrival.site [] _ later havoid]
  have hnone : older.reverse.find? (fun a ↦ siteTest a.site) = none :=
    List.find?_eq_none.mpr (fun a ha ↦ hmiss a (List.mem_reverse.mp ha))
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    firstContact, List.find?_append, hnone, List.find?_cons]
  simp [hbase]


end Lorentz.Surgery

namespace Lorentz.Surgery

/-- The unique site state that pairs the given distinct ports. -/
def pairingFor (a b : Direction) : Pairing :=
  if a.opposite = b then .straight
  else if Pairing.turnEN.mate a = b then .turnEN
  else .turnES

theorem pairingFor_mate {a b : Direction} (hab : a ≠ b) : (pairingFor a b).mate a = b := by
  cases a <;> cases b <;> simp_all [pairingFor, Pairing.mate, Direction.opposite]

theorem pairing_eq_of_mate_eq {p q : Pairing} {a : Direction}
    (h : p.mate a = q.mate a) : p = q := by
  cases p <;> cases q <;> cases a <;> simp_all [Pairing.mate, Direction.opposite]

theorem pairingFor_complement {a b c d : Direction}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (pairingFor a b).mate c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [pairingFor, Pairing.mate, Direction.opposite]

def switch (ω : Config) (site : Vertex) (pairing : Pairing) : Config :=
  Function.update ω site pairing

@[simp] theorem switch_at (ω : Config) (site : Vertex) (pairing : Pairing) :
    switch ω site pairing site = pairing := Function.update_self _ _ _

theorem switch_eq_of_ne (ω : Config) (site x : Vertex) (pairing : Pairing) (h : x ≠ site) :
    switch ω site pairing x = ω x := Function.update_of_ne h _ _

theorem switch_restore (ω : Config) (site : Vertex) (pairing : Pairing) :
    switch (switch ω site pairing) site (ω site) = ω := by
  funext x
  by_cases h : x = site
  · subst x
    simp
  · rw [switch_eq_of_ne _ _ _ _ h, switch_eq_of_ne _ _ _ _ h]

theorem switch_comm (ω : Config) {x y : Vertex} (h : x ≠ y) (p q : Pairing) :
    switch (switch ω x p) y q = switch (switch ω y q) x p := by
  funext z
  by_cases hx : z = x
  · subst z
    rw [switch_eq_of_ne _ _ _ _ h, switch_at, switch_at]
  · by_cases hy : z = y
    · subst z
      rw [switch_eq_of_ne _ _ _ _ hx, switch_at, switch_at]
    · rw [switch_eq_of_ne _ _ _ _ hy, switch_eq_of_ne _ _ _ _ hx,
        switch_eq_of_ne _ _ _ _ hx, switch_eq_of_ne _ _ _ _ hy]

/-- Undoing the two recovered switches in reverse order restores the field.
The old state at the second site is still its state in the original field. -/
theorem switch_restore_two (ω : Config) {x y : Vertex} (h : x ≠ y) (p q : Pairing) :
    switch (switch (switch (switch ω x p) y q) y (ω y)) x (ω x) = ω := by
  have hy : switch ω x p y = ω y := switch_eq_of_ne ω x y p h.symm
  calc
    _ = switch (switch (switch (switch ω x p) y q) y (switch ω x p y)) x (ω x) :=
      congrArg (fun old ↦ switch (switch (switch (switch ω x p) y q) y old) x (ω x)) hy.symm
    _ = ω := by rw [switch_restore, switch_restore]

/-- At a recovered site, there are exactly two possible distinct predecessor states. -/
theorem card_distinct_old_pairings (current : Pairing) :
    (Finset.univ.erase current : Finset Pairing).card = 2 := by
  cases current <;> decide

theorem successor_switch_eq_of_ne (ω : Config) (site : Vertex) (p : Pairing) (e : Dart)
    (h : e.head ≠ site) : successor (switch ω site p) e = successor ω e := by
  change Dart.mk e.head ((switch ω site p e.head).mate e.direction.opposite) =
    Dart.mk e.head ((ω e.head).mate e.direction.opposite)
  rw [switch_eq_of_ne _ _ _ _ h]

/-- A local update crosses two specified ordered pairs of ports. The tail
condition and port identities retain which passage was used at a double visit. -/
theorem successor_switch_at (ω : Config) (site : Vertex) (p : Pairing) (e f : Dart)
    (he : e.head = site) (hf : f.tail = site) (hm : p.mate e.direction.opposite = f.direction) :
    successor (switch ω site p) e = f := by
  apply Dart.ext
  · exact he.trans hf.symm
  · change (switch ω site p e.head).mate e.direction.opposite = f.direction
    rw [he, switch_at, hm]

theorem follows_switch_of_avoids (ω : Config) (site : Vertex) (p : Pairing) (l : List Dart)
    (hfollow : TraceSegment.follows ω l) (havoid : ∀ e ∈ l.dropLast, e.head ≠ site) :
    TraceSegment.follows (switch ω site p) l := by
  unfold TraceSegment.follows at *
  rw [List.isChain_iff_getElem] at *
  intro i hi
  have hmem : (l[i]'(by omega)) ∈ l.dropLast := by
    have hdrop : i < l.dropLast.length := by simp; omega
    have hm := List.getElem_mem (l := l.dropLast) (n := i) hdrop
    simpa only [List.getElem_dropLast] using hm
  rw [successor_switch_eq_of_ne _ _ _ _ (havoid _ hmem)]
  exact hfollow i hi

/-- Join an incoming prefix to an outgoing suffix under a single switch.
The avoidance conditions cover transition sources, allowing the last dart
of either piece to arrive at the switch. -/
theorem follows_splice (ω : Config) (p : Pairing) (before after : List Dart) (e f : Dart)
    (hpre : TraceSegment.follows ω (before ++ [e]))
    (hpost : TraceSegment.follows ω (f :: after))
    (hpreAvoid : ∀ a ∈ (before ++ [e]).dropLast, a.head ≠ e.head)
    (hpostAvoid : ∀ a ∈ (f :: after).dropLast, a.head ≠ e.head)
    (hsite : f.tail = e.head) (hm : p.mate e.direction.opposite = f.direction) :
    TraceSegment.follows (switch ω e.head p) (before ++ e :: f :: after) := by
  exact List.isChain_append_cons_cons.mpr
    ⟨follows_switch_of_avoids ω e.head p _ hpre hpreAvoid,
      successor_switch_at ω e.head p e f rfl hsite hm,
      follows_switch_of_avoids ω e.head p _ hpost hpostAvoid⟩

end Lorentz.Surgery

namespace Lorentz.Surgery

open scoped ENNReal

/-- Weighted bounded multiplicity. Each output is charged once per inverse
witness, with a pointwise weight ratio and a deterministic fiber cap. -/
theorem sum_le_of_bounded_preimages {ι ο : Type*} [DecidableEq ο]
    (inputs : Finset ι) (outputs : Finset ο) (output : ι → ο)
    (inputWeight : ι → ℝ≥0∞) (outputWeight : ο → ℝ≥0∞) (ratio : ℝ≥0∞) (bound : ℕ)
    (houtput : ∀ i ∈ inputs, output i ∈ outputs)
    (hweight : ∀ i ∈ inputs, inputWeight i ≤ ratio * outputWeight (output i))
    (hfiber : ∀ o ∈ outputs, (inputs.filter fun i ↦ output i = o).card ≤ bound) :
    ∑ i ∈ inputs, inputWeight i ≤ (bound : ℝ≥0∞) * ratio * ∑ o ∈ outputs, outputWeight o := by
  rw [← Finset.sum_fiberwise_of_maps_to houtput inputWeight, Finset.mul_sum]
  refine Finset.sum_le_sum fun o ho ↦ ?_
  calc
    ∑ i ∈ inputs.filter (fun i ↦ output i = o), inputWeight i ≤
        ∑ _ ∈ inputs.filter (fun i ↦ output i = o), ratio * outputWeight o := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hi, hio⟩ := Finset.mem_filter.mp hi
      simpa only [hio] using hweight i hi
    _ = ((inputs.filter fun i ↦ output i = o).card : ℝ≥0∞) * (ratio * outputWeight o) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' (Nat.cast_le.mpr (hfiber o ho)) le_rfl

/-- Finite-energy counting after a bounded-multiplicity map of witnesses.
The prescribed set of changes may depend on the input witness. -/
theorem sum_patternCylinder_le_of_bounded_preimages {ι ο : Type*} [DecidableEq ο]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex) (changed : ι → Finset Vertex)
    (inputs : Finset ι) (outputs : Finset ο) (output : ι → ο)
    (old : ι → Config) (new : ο → Config) (numChanges fiberBound : ℕ)
    (houtput : ∀ i ∈ inputs, output i ∈ outputs)
    (hchanged : ∀ i ∈ inputs, changed i ⊆ sites)
    (hnum : ∀ i ∈ inputs, (changed i).card ≤ numChanges)
    (hagree : ∀ i ∈ inputs, ∀ x ∉ changed i, old i x = new (output i) x)
    (hfiber : ∀ o ∈ outputs, (inputs.filter fun i ↦ output i = o).card ≤ fiberBound) :
    ∑ i ∈ inputs, iidLaw q hq (patternCylinder sites (old i)) ≤
      (fiberBound : ℝ≥0∞) * finiteEnergy q ^ numChanges *
        ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites (new o)) := by
  apply sum_le_of_bounded_preimages inputs outputs output _ _ _ _ houtput _ hfiber
  intro i hi
  have hp := patternCylinder_le_finiteEnergy q hq sites (changed i) (old i) (new (output i))
    (hagree i hi) (hchanged i hi)
  have hratio : 1 ≤ finiteEnergy q := by
    calc
      (1 : ℝ≥0∞) = (ENNReal.ofReal (min (1 - q) (q / 2)))⁻¹ * ENNReal.ofReal (min (1 - q) (q / 2)) :=
        (ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr
          (lt_min (sub_pos.mpr hq.2) (half_pos hq.1)))) ENNReal.ofReal_ne_top).symm
      _ ≤ finiteEnergy q * 1 :=
        mul_le_mul' le_rfl (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith [hq.1])))
      _ = _ := mul_one _
  exact hp.trans (mul_le_mul' (pow_le_pow_right₀ hratio (hnum i hi)) le_rfl)

end Lorentz.Surgery
