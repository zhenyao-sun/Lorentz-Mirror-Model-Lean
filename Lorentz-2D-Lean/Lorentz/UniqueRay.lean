module

public import Lorentz.Surgery
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory
open scoped Topology
open scoped ENNReal

/-- Two darts represent the same unoriented double ray if they agree along
the integer orbit after choosing an orientation. -/
def SameRay (ω : Config) (e f : Dart) : Prop :=
  ∃ n : ℤ, orbit ω e n = f ∨ orbit ω e n = f.reverse

def HasUniqueDoubleRay (ω : Config) : Prop :=
  ∃ e : Dart, ¬ Periodic ω e ∧ ∀ f : Dart, ¬ Periodic ω f → SameRay ω e f

theorem measurable_orbit (e : Dart) (n : ℤ) :
    Measurable fun ω : Config ↦ orbit ω e n := by
  cases n with
  | ofNat n =>
    change Measurable (fun ω : Config ↦ (successor ω ^ (n : ℤ)) e)
    simpa only [zpow_natCast, Equiv.Perm.coe_pow] using measurable_forwardOrbit e n
  | negSucc n =>
    have hback (d : Dart) : Measurable fun ω : Config ↦ (successor ω).symm d := by
      change Measurable fun ω : Config ↦ (pairAtTail ω d).reverse
      exact (measurable_of_finite (fun b : Pairing ↦
        (⟨d.tail, b.mate d.direction⟩ : Dart).reverse)).comp (measurable_pi_apply d.tail)
    have huncurry : Measurable fun p : Config × Dart ↦ (successor p.1).symm p.2 :=
      measurable_from_prod_countable_left hback
    have hi (m : ℕ) : Measurable fun ω : Config ↦ ((successor ω).symm)^[m] e := by
      induction m with
      | zero => exact measurable_const
      | succ m ih =>
        simpa only [Function.iterate_succ_apply', Function.comp_def, id_eq] using
          huncurry.comp (measurable_id.prodMk ih)
    simpa only [orbit, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_inv]
      using hi (n + 1)

theorem measurableSet_sameRay (e f : Dart) : MeasurableSet {ω | SameRay ω e f} := by
  have heq : {ω | SameRay ω e f} =
      ⋃ n : ℤ, (fun ω ↦ orbit ω e n) ⁻¹' {f, f.reverse} := by
    ext ω
    simp [SameRay]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ measurable_orbit e n
    ((measurableSet_singleton f.reverse).insert f)

theorem measurableSet_hasUniqueDoubleRay : MeasurableSet {ω | HasUniqueDoubleRay ω} := by
  have heq : {ω | HasUniqueDoubleRay ω} =
      ⋃ e : Dart, {ω | Periodic ω e}ᶜ ∩
        ⋂ f : Dart, ({ω | Periodic ω f} ∪ {ω | SameRay ω e f}) := by
    ext ω
    simp [HasUniqueDoubleRay, or_iff_not_imp_left]
  rw [heq]
  exact MeasurableSet.iUnion fun e ↦ (measurableSet_periodic e).compl.inter
    (MeasurableSet.iInter fun f ↦ (measurableSet_periodic f).union (measurableSet_sameRay e f))

theorem periodic_orbit_iff (ω : Config) (e : Dart) (i : ℤ) :
    Periodic ω (orbit ω e i) ↔ Periodic ω e := by
  have hcomm (n : ℕ) :
      Function.Commute (successor ω)^[n] (successor ω ^ i : Equiv.Perm Dart) := by
    intro d
    have h := ((Commute.self_zpow (successor ω) (n := i)).pow_left n).eq
    exact congrArg (fun f : Equiv.Perm Dart ↦ f d) h
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, (successor ω ^ i).injective ((hcomm n e).symm.trans h)⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, (hcomm n e).trans (congrArg (successor ω ^ i) h)⟩

theorem orbit_bond_injective {ω : Config} {e : Dart} (he : ¬ Periodic ω e) :
    Function.Injective fun i : ℤ ↦ (orbit ω e i).bond := by
  suffices hordered : ∀ i j : ℤ, i < j → (orbit ω e i).bond ≠ (orbit ω e j).bond by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hordered i j hij h).elim
    · exact hij
    · exact (hordered j i hij h.symm).elim
  intro i j hij hb
  let n := (j - i).toNat
  have hn : (n : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  have hpos : 0 < n := by omega
  have horbit : (successor ω)^[n] (orbit ω e i) = orbit ω e j := by
    rw [orbit, orbit, ← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← zpow_natCast,
      ← zpow_add, hn]
    congr 2
    omega
  rcases (Dart.bond_eq_iff _ _).mp hb.symm with h | h
  · exact he ((periodic_orbit_iff ω e i).mp ⟨n, hpos, horbit.trans h⟩)
  · exact iterate_ne_reverse ω n (orbit ω e i) (horbit.trans h)

/-- Only finitely many passage indices can meet a fixed flag window. -/
theorem finite_orbit_visits {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (sites : Finset Vertex) : {i : ℤ | (orbit ω e i).tail ∈ sites}.Finite := by
  have hinj : Function.Injective (orbit ω e) := by
    intro i j h
    exact orbit_bond_injective he (congrArg Dart.bond h)
  change ((orbit ω e) ⁻¹' {d : Dart | d.tail ∈ sites}).Finite
  exact (finite_darts_of_tails sites).preimage hinj.injOn

theorem orbit_add_one (ω : Config) (e : Dart) (i : ℤ) :
    orbit ω e (i + 1) = successor ω (orbit ω e i) := by
  rw [orbit, add_comm i 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  rfl

/-- The two port darts of a passage through the tail vertex of its orbit dart. -/
def passagePort (ω : Config) (e : Dart) (i : ℤ) (incoming : Bool) : Dart :=
  if incoming then (orbit ω e (i - 1)).reverse else orbit ω e i

theorem passagePort_tail (ω : Config) (e : Dart) (i : ℤ) (incoming : Bool) :
    (passagePort ω e i incoming).tail = (orbit ω e i).tail := by
  cases incoming
  · rfl
  · change (orbit ω e (i - 1)).head = (orbit ω e i).tail
    rw [← successor_tail ω, ← orbit_add_one, sub_add_cancel]

theorem passagePort_injective {ω : Config} {e : Dart} (he : ¬ Periodic ω e) :
    Function.Injective fun p : ℤ × Bool ↦ passagePort ω e p.1 p.2 := by
  rintro ⟨i, bi⟩ ⟨j, bj⟩ h
  have ho : Function.Injective (orbit ω e) := fun _ _ h ↦
    orbit_bond_injective he (congrArg Dart.bond h)
  have hnor (a b : ℤ) : orbit ω e a ≠ (orbit ω e b).reverse := by
    intro hrev
    have hab := orbit_bond_injective he ((Dart.bond_eq_iff _ _).mpr (Or.inr hrev))
    subst b
    exact (orbit ω e a).reverse_ne hrev.symm
  cases bi <;> cases bj
  · exact Prod.ext (ho h) rfl
  · exact (hnor i (j - 1) h).elim
  · exact (hnor j (i - 1) h.symm).elim
  · have hr : (orbit ω e (i - 1)).reverse = (orbit ω e (j - 1)).reverse := h
    have hn := ho (Dart.reverse_reverse _ ▸ Dart.reverse_reverse _ ▸ congrArg Dart.reverse hr)
    exact Prod.ext (by omega) rfl

/-- An infinite physical trajectory visits a vertex at most twice. Each
passage consumes two of its four ports. -/
theorem card_orbit_visits_le_two {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (x : Vertex) : {i : ℤ | (orbit ω e i).tail = x}.ncard ≤ 2 := by
  classical
  let visits := {i : ℤ | (orbit ω e i).tail = x}
  have hv : visits.Finite := by simpa [visits] using finite_orbit_visits he {x}
  let : Fintype visits := hv.fintype
  let port (p : visits × Bool) := (passagePort ω e p.1 p.2).direction
  have hinj : Function.Injective port := by
    intro p q hpq
    have htail (v : visits × Bool) : (passagePort ω e v.1 v.2).tail = x :=
      (passagePort_tail ω e v.1 v.2).trans v.1.property
    have hd : passagePort ω e p.1 p.2 = passagePort ω e q.1 q.2 :=
      Dart.ext ((htail p).trans (htail q).symm) hpq
    have h := @passagePort_injective ω e he (p.1, p.2) (q.1, q.2) hd
    have hb : p.2 = q.2 := congrArg (fun v : ℤ × Bool ↦ v.2) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) hb
  have hcard : Fintype.card visits * 2 ≤ 4 := by
    have hdir : Fintype.card Direction = 4 := by decide
    simpa [Fintype.card_prod, hdir] using Fintype.card_le_of_injective port hinj
  change visits.ncard ≤ 2
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

structure LastRayHypotheses (q : ℝ) (hq : 0 < q ∧ q < 1) : Prop where
  boundedPacking : ∃ K : ℝ, ∀ i : ℕ, κ q hq i ≤ K
  unique : ∀ᵐ ω ∂iidLaw q hq, HasUniqueDoubleRay ω
  rootedSurvival : 0 < iidLaw q hq {ω | ¬ Periodic ω (⟨0, .east⟩ : Dart)}

abbrev Filling (sites : Finset Vertex) := (↥sites) → Pairing

/-- Replace the finite interior with a prescribed pattern, reading only the
exterior of the original field. -/
def fill (sites : Finset Vertex) (pattern : Filling sites)
    (outside : (↥(↑sites : Set Vertex)ᶜ) → Pairing) : Config :=
  fun x ↦ if hx : x ∈ sites then pattern ⟨x, hx⟩ else outside ⟨x, hx⟩

theorem measurable_fill (sites : Finset Vertex) (pattern : Filling sites) :
    Measurable (fill sites pattern) := by
  refine .of_eval fun x ↦ ?_
  by_cases hx : x ∈ sites
  · simpa only [fill, dite_eq_left hx] using
      (measurable_const (a := pattern ⟨x, hx⟩))
  · simpa only [fill, dite_eq_right hx] using (measurable_pi_apply (⟨x, hx⟩ : ↥(↑sites : Set Vertex)ᶜ)
        (X := fun _ ↦ Pairing))

/-- A measurable a.s. event holds for every interior filling of almost
every exterior, by independence and strictly positive cylinder weights. -/
theorem ae_every_filling (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex)
    {good : Set Config} (hgood : MeasurableSet good)
    (hae : ∀ᵐ ω ∂iidLaw q hq, ω ∈ good) :
    ∀ᵐ ω ∂iidLaw q hq, ∀ p : Filling sites,
      fill sites p ((↑sites : Set Vertex)ᶜ.domRestrict ω) ∈ good := by
  classical
  rw [ae_all_iff]
  intro p
  let inside : Set Vertex := ↑sites
  let t := (fill sites p) ⁻¹' goodᶜ
  let config := fill sites p (fun _ ↦ .straight)
  have ht : MeasurableSet t := hgood.compl.preimage (measurable_fill sites p)
  have hc : (fun ω : Config ↦ inside.domRestrict ω) ⁻¹' {p} = patternCylinder sites config := by
    ext ω
    change inside.domRestrict ω = p ↔ ω ∈ patternCylinder sites config
    constructor
    · intro h x hx
      change ω x = config x
      have hxs : x ∈ sites := hx
      simpa [config, fill, hxs] using congrFun h ⟨x, hx⟩
    · intro h
      funext x
      simpa [config, fill, x.property] using h x x.property
  have hinter : (fun ω : Config ↦ inside.domRestrict ω) ⁻¹' {p} ∩ (fun ω : Config ↦ insideᶜ.domRestrict ω) ⁻¹' t ⊆ goodᶜ := by
    rintro ω ⟨ha, hb⟩
    have ha' : inside.domRestrict ω = p := ha
    have hfill : fill sites p (insideᶜ.domRestrict ω) = ω := by
      funext x
      by_cases hx : x ∈ sites
      · simpa [fill, hx] using (congrFun ha' ⟨x, hx⟩).symm
      · simp [fill, hx, Set.domRestrict]
    simpa only [t, Set.mem_preimage, hfill] using hb
  have hzero : iidLaw q hq ((fun ω : Config ↦ inside.domRestrict ω) ⁻¹' {p} ∩ (fun ω : Config ↦ insideᶜ.domRestrict ω) ⁻¹' t) = 0 :=
    measure_mono_null hinter (ae_iff.mp hae)
  rw [(iidLaw_indep_inside_outside q hq inside).measure_inter_preimage_eq_mul
    _ _ (measurableSet_singleton _) ht, hc, iidLaw_patternCylinder] at hzero
  have hne : (∏ x ∈ sites, pairingWeight q (config x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ (pairingWeight_pos q hq (config x)).ne'
  exact ae_iff.mpr ((mul_eq_zero.mp hzero).resolve_left hne)

theorem LastRayHypotheses.ae_unique_every_filling {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (sites : Finset Vertex) :
    ∀ᵐ ω ∂iidLaw q hq, ∀ p : Filling sites,
      HasUniqueDoubleRay (fill sites p ((↑sites : Set Vertex)ᶜ.domRestrict ω)) :=
  ae_every_filling q hq sites measurableSet_hasUniqueDoubleRay h.unique

/-- Joint mass of a physical pairing and its flag, in real coordinates. -/
noncomputable def flagMass (q rate : ℝ) (b : Pairing) (flag : Bool) : ℝ :=
  if flag then rate / 3 else (pairingWeight q b).toReal - rate / 3

theorem flagMass_marginal (q rate : ℝ) (b : Pairing) :
    flagMass q rate b false + flagMass q rate b true = (pairingWeight q b).toReal := by
  simp [flagMass]

theorem flagMass_nonneg (q rate : ℝ) (b : Pairing) (hrate : 0 ≤ rate)
    (hw : rate / 3 ≤ (pairingWeight q b).toReal) (flag : Bool) :
    0 ≤ flagMass q rate b flag := by
  cases flag <;> simp [flagMass, sub_nonneg.mpr hw, div_nonneg hrate (by norm_num : (0 : ℝ) ≤ 3)]

open scoped Classical in
/-- Product weight at a fixed exterior, including the fair choice of
orientation of the unique double ray. -/
noncomputable def fillingMass (q rate : ℝ) (sites flags : Finset Vertex)
    (ω : Config) : ℝ :=
  (1 / 2) * ∏ x ∈ sites, flagMass q rate (ω x) (decide (x ∈ flags))

theorem fillingMass_eq_of_agree_unflagged {q rate : ℝ} {sites flags : Finset Vertex}
    {ω ω' : Config} (h : ∀ x ∈ sites, x ∉ flags → ω x = ω' x) :
    fillingMass q rate sites flags ω = fillingMass q rate sites flags ω' := by
  unfold fillingMass
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  by_cases hf : x ∈ flags
  · simp [flagMass, hf]
  · rw [h x hx hf]

theorem fillingMass_flagOn_off_ratio {q rate : ℝ} {sites flags : Finset Vertex}
    {ω ω' : Config} {x : Vertex} (hx : x ∈ sites) (hxf : x ∉ flags)
    (h : ∀ y ∈ sites.erase x, y ∉ flags → ω y = ω' y)
    (hrest : fillingMass q rate (sites.erase x) flags ω ≠ 0) :
    fillingMass q rate sites (insert x flags) ω' / fillingMass q rate sites flags ω =
      (rate / 3) / flagMass q rate (ω x) false := by
  have hother : fillingMass q rate (sites.erase x) (insert x flags) ω' =
      fillingMass q rate (sites.erase x) flags ω := by
    unfold fillingMass
    congr 1
    apply Finset.prod_congr rfl
    intro y hy
    have hne := (Finset.mem_erase.mp hy).1
    by_cases hf : y ∈ flags
    · simp [flagMass, hf]
    · simp [flagMass, hne, hf, h y hy hf]
  have hfactor (F : Finset Vertex) (w : Config) :
      fillingMass q rate sites F w =
        flagMass q rate (w x) (decide (x ∈ F)) *
          fillingMass q rate (sites.erase x) F w := by
    unfold fillingMass
    rw [← Finset.mul_prod_erase sites (fun y ↦ flagMass q rate (w y) (decide (y ∈ F))) hx]
    ring
  rw [hfactor (insert x flags) ω', hfactor flags ω, hother]
  simp only [Finset.mem_insert_self, decide_true, hxf, decide_false]
  rw [mul_div_mul_right _ _ hrest]
  rfl

/-- A stack element records the original passage index and its vertex. The
head of the stack is the most recently retained passage. -/
abbrev Visit := ℤ × Vertex

/-- Flagged visits use their vertices as erasure keys. Other visits use
their occurrence indices, which are distinct along an original path. -/
def flagKey (flags : Finset Vertex) (visit : Visit) : Vertex ⊕ ℤ :=
  if visit.2 ∈ flags then Sum.inl visit.2 else Sum.inr visit.1

theorem flagKey_eq_iff_of_index_ne {flags : Finset Vertex} {a b : Visit}
    (ht : a.1 ≠ b.1) : flagKey flags a = flagKey flags b ↔ a.2 ∈ flags ∧ a.2 = b.2 := by
  by_cases ha : a.2 ∈ flags <;> by_cases hb : b.2 ∈ flags <;> simp_all [flagKey]
  exact fun he ↦ hb (he ▸ ha)

/-- Retained visits in travel order, using geometry's chronological erasure. -/
def sparseErase (flags : Finset Vertex) (visits : List Visit) : List Visit :=
  Surgery.erase (flagKey flags) visits

theorem sparseErase_sublist (flags : Finset Vertex) (visits : List Visit) :
    List.Sublist (sparseErase flags visits) visits :=
  Surgery.erase_sublist _ _

theorem sparseErase_flagged_nodup (flags : Finset Vertex) (visits : List Visit) :
    (((sparseErase flags visits).map Prod.snd).filter (fun x ↦ decide (x ∈ flags))).Nodup := by
  let toFlag : Vertex ⊕ ℤ → Option Vertex
    | .inl x => some x
    | .inr _ => none
  have hfilter (stack : List Visit) :
      (stack.map (flagKey flags)).filterMap toFlag =
        (stack.map Prod.snd).filter (fun x ↦ decide (x ∈ flags)) := by
    induction stack with
    | nil => rfl
    | cons a tail ih =>
      have ih' := ih
      rw [List.filterMap_map] at ih'
      by_cases h : a.2 ∈ flags <;> simp [flagKey, toFlag, h, ih']
  rw [← hfilter]
  refine (Surgery.erase_nodup (flagKey flags) visits).filterMap ?_
  intro a b x ha hb
  cases a <;> cases b <;> simp_all [toFlag]

/-- If an inserted circuit avoids flagged contacts in the older stack and
uses fresh indices, then its final visit to the flagged base restores that
entire stack. Internal erasures of the excursion are allowed. -/
theorem sparseEraseFrom_closed_excursion (flags : Finset Vertex)
    (older interior : List Visit) (base close : Visit)
    (hflag : base.2 ∈ flags) (hclose : close.2 = base.2)
    (htime : ∀ a ∈ interior, ∀ b ∈ base :: older, a.1 ≠ b.1)
    (havoid : ∀ a ∈ interior, ∀ b ∈ base :: older, a.2 ∈ flags → a.2 ≠ b.2) :
    Surgery.eraseFrom (flagKey flags) (base :: older) (interior ++ [close]) = base :: older := by
  apply Surgery.eraseFrom_closed_excursion
  · simp [flagKey, hflag, hclose]
  · intro a ha hmem
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hmem
    have hcontact := (flagKey_eq_iff_of_index_ne (htime a ha b hb)).mp hab.symm
    exact havoid a ha b hb hcontact.1 hcontact.2

/-- If the marked original occurrence survives, later members of the trace
avoid every flagged contact with its strict retained prefix. -/
theorem sparseEraseFrom_avoids_strict_prefix (flags : Finset Vertex)
    (recent older arrivals : List Visit) (base : Visit)
    (hstack : (((recent ++ [base]) ++ older).map (flagKey flags)).Nodup)
    (hunique : base ∉ arrivals)
    (hsurvives : base ∈ Surgery.eraseFrom (flagKey flags) (recent ++ base :: older) arrivals)
    {a b : Visit} (ha : a ∈ arrivals) (hb : b ∈ older)
    (hflag : a.2 ∈ flags) : a.2 ≠ b.2 := by
  intro he
  have hkey : flagKey flags b = flagKey flags a := by simp [flagKey, ← he, hflag]
  exact Surgery.avoids_strict_prefix_of_survives (flagKey flags)
    recent older arrivals base hstack hunique hsurvives a ha (List.mem_map.mpr ⟨b, hb, hkey⟩)

/-- A single spare passage at each contact means two different residual
circuits cannot use the same contact vertex. -/
structure ContactData (Circuit : Type*) where
  contacts : Circuit → Finset Vertex
  time : Vertex → ℤ
  timeInj : ∀ {c x y}, x ∈ contacts c → y ∈ contacts c → time x = time y → x = y
  disjoint : ∀ {c d}, c ≠ d → Disjoint (contacts c) (contacts d)

variable {Circuit : Type*} [Fintype Circuit] [DecidableEq Circuit]

def ContactData.eligible (data : ContactData Circuit) (flags : Finset Vertex) : Finset Circuit :=
  Finset.univ.filter fun c ↦ (data.contacts c ∩ flags).Nonempty

omit [DecidableEq Circuit] in
@[simp] theorem ContactData.mem_eligible (data : ContactData Circuit) (flags : Finset Vertex)
    (c : Circuit) : c ∈ data.eligible flags ↔ ∃ x ∈ data.contacts c, x ∈ flags := by
  simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]

omit [DecidableEq Circuit] in
theorem ContactData.existsUnique_earliest (data : ContactData Circuit)
    {flags : Finset Vertex} {c : Circuit} (hc : c ∈ data.eligible flags) :
    ∃! x, x ∈ data.contacts c ∧ x ∈ flags ∧
      ∀ y ∈ data.contacts c, y ∈ flags → data.time x ≤ data.time y := by
  have h : (data.contacts c ∩ flags).Nonempty := (Finset.mem_filter.mp hc).2
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (data.contacts c ∩ flags) data.time h
  refine ⟨x, ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2, ?_⟩, ?_⟩
  · intro y hy hf
    exact hmin y (Finset.mem_inter.mpr ⟨hy, hf⟩)
  · rintro y ⟨hy, hf, hymin⟩
    exact data.timeInj hy (Finset.mem_inter.mp hx).1
      (le_antisymm (hymin x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2)
        (hmin y (Finset.mem_inter.mpr ⟨hy, hf⟩)))

omit [Fintype Circuit] [DecidableEq Circuit] in
theorem ContactData.distinct_bases (data : ContactData Circuit) {c d : Circuit}
    {x y : Vertex} (hcd : c ≠ d) (hx : x ∈ data.contacts c) (hy : y ∈ data.contacts d) :
    x ≠ y := by
  rintro rfl
  exact Finset.disjoint_left.mp (data.disjoint hcd) hx hy

theorem ContactData.eligible_insert (data : ContactData Circuit)
    (flags : Finset Vertex) {c : Circuit} {x : Vertex} (hx : x ∈ data.contacts c) :
    data.eligible (insert x flags) = insert c (data.eligible flags) := by
  ext d
  simp only [mem_eligible, Finset.mem_insert]
  constructor
  · rintro ⟨y, hy, rfl | hf⟩
    · by_cases hdc : d = c
      · exact Or.inl hdc
      · exact False.elim (data.distinct_bases hdc hy hx rfl)
    · exact Or.inr ⟨y, hy, hf⟩
  · rintro (rfl | ⟨y, hy, hf⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨y, hy, Or.inr hf⟩

/-- Zero represents separation, and the other two choices are the two
directions in which to insert a circuit at its earliest contact. -/
abbrev InsertionChoice (eligible : Finset Circuit) := (↥eligible) → Fin 3

omit [Fintype Circuit] in
theorem card_insertionChoice (eligible : Finset Circuit) :
    Fintype.card (InsertionChoice eligible) = 3 ^ eligible.card := by
  classical
  simp [InsertionChoice]

omit [Fintype Circuit] in
theorem card_choices_with_value (eligible : Finset Circuit) (c : ↥eligible) (v : Fin 3) :
    (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c = v).card =
      3 ^ (eligible.card - 1) := by
  classical
  simpa [InsertionChoice] using
    (Fintype.card_filter_piFinset_const_eq_of_mem
      (ι := ↥eligible) (Finset.univ : Finset (Fin 3)) c (Finset.mem_univ v))

omit [Fintype Circuit] in
theorem card_choices_insert_at (eligible : Finset Circuit) (c : ↥eligible) :
    (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c ≠ 0).card =
      2 * (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c = 0).card := by
  classical
  have hsplit : (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c ≠ 0) =
      (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c = 1) ∪
      (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c = 2) := by
    ext choice
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    generalize choice c = v
    fin_cases v <;> decide
  have hdisj : Disjoint
      (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c = 1)
      (Finset.univ.filter fun choice : InsertionChoice eligible ↦ choice c = 2) := by
    apply Finset.disjoint_left.mpr
    intro choice h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans h2)
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  simp [card_choices_with_value, two_mul]

/-- Finite fiber mass once the insertion parametrization and constant
per-filling weight have been established. -/
noncomputable def fiberMass (eligible : Finset Circuit) (weight : ℝ) : ℝ :=
  ∑ _ : InsertionChoice eligible, weight

omit [Fintype Circuit] in
theorem fiberMass_eq (eligible : Finset Circuit) (weight : ℝ) :
    fiberMass eligible weight = (3 : ℝ) ^ eligible.card * weight := by
  classical
  simp [fiberMass]

theorem ContactData.flagOn_fiberMass (data : ContactData Circuit)
    (flags : Finset Vertex) {c : Circuit} {x : Vertex} (hx : x ∈ data.contacts c)
    (q rate common : ℝ) (b : Pairing) :
    fiberMass (data.eligible (insert x flags)) (common * flagMass q rate b true) =
      (if c ∈ data.eligible flags then 1 else 3) *
        ((3 : ℝ) ^ (data.eligible flags).card * common) * (rate / 3) := by
  rw [data.eligible_insert flags hx, fiberMass_eq]
  by_cases hc : c ∈ data.eligible flags
  · simp [hc, Finset.insert_eq_of_mem hc, flagMass, mul_assoc]
  · simp [hc, Finset.card_insert_of_notMem hc, pow_succ, flagMass]
    ring

theorem ContactData.flagOn_off_mass_ratio (data : ContactData Circuit)
    (flags : Finset Vertex) {c : Circuit} {x : Vertex} (hx : x ∈ data.contacts c)
    {q rate common : ℝ} {b : Pairing} (hcommon : common ≠ 0)
    (hoff : flagMass q rate b false ≠ 0) :
    fiberMass (data.eligible (insert x flags)) (common * flagMass q rate b true) /
      fiberMass (data.eligible flags) (common * flagMass q rate b false) =
      (if c ∈ data.eligible flags then 1 else 3) *
        ((rate / 3) / flagMass q rate b false) := by
  rw [data.flagOn_fiberMass flags hx, fiberMass_eq]
  have hpow : (3 : ℝ) ^ (data.eligible flags).card ≠ 0 := by positivity
  field_simp

private theorem one_le_insert_multiplier (p : Prop) [Decidable p] :
    (1 : ℝ) ≤ (if p then 1 else 3) := by split <;> norm_num

theorem ContactData.flagOn_probability_ge (data : ContactData Circuit)
    (flags : Finset Vertex) {c : Circuit} {x : Vertex} (hx : x ∈ data.contacts c)
    {q rate common : ℝ} {b : Pairing} (hcommon : 0 < common) (hrate : 0 < rate)
    (hoff : 0 < flagMass q rate b false) :
    let on := fiberMass (data.eligible (insert x flags)) (common * flagMass q rate b true)
    let off := fiberMass (data.eligible flags) (common * flagMass q rate b false)
    (rate / 3) / (pairingWeight q b).toReal ≤ on / (on + off) := by
  dsimp only
  let k : ℝ := if c ∈ data.eligible flags then 1 else 3
  let w : ℝ := (3 : ℝ) ^ (data.eligible flags).card * common
  let a : ℝ := rate / 3
  let b₀ : ℝ := flagMass q rate b false
  have hk : 1 ≤ k := one_le_insert_multiplier _
  have hw : 0 < w := by dsimp [w]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hsum : (pairingWeight q b).toReal = b₀ + a := (flagMass_marginal q rate b).symm
  rw [hsum, data.flagOn_fiberMass flags hx, fiberMass_eq]
  change a / (b₀ + a) ≤ (k * w * a) / (k * w * a + (3 : ℝ) ^ _ * (common * b₀))
  rw [← mul_assoc ((3 : ℝ) ^ (data.eligible flags).card) common b₀]
  change a / (b₀ + a) ≤ (k * w * a) / (k * w * a + w * b₀)
  have hk₀ : 0 < k := by linarith
  apply (div_le_div_iff₀ (add_pos hoff ha) (by positivity)).mpr
  have hdiff := mul_nonneg (sub_nonneg.mpr hk)
    (mul_nonneg hw.le (mul_nonneg ha.le hoff.le))
  nlinarith only [hdiff]

/-- Recenter at the head and follow the actual next outgoing port. -/
def particleShift (state : Config × Direction) : Config × Direction :=
  let e : Dart := ⟨0, state.2⟩
  (translateConfig e.head state.1, (successor state.1 e).direction)

instance : MeasurableSpace Direction := ⊤
instance : MeasurableSingletonClass Direction := ⟨fun _ ↦ trivial⟩

theorem measurable_particleShift : Measurable particleShift := by
  refine measurable_from_prod_countable_left fun d ↦ ?_
  exact (Measurable.of_eval fun x ↦ measurable_pi_apply (x + (⟨0, d⟩ : Dart).head)).prodMk
    (measurable_of_finite (fun b : Pairing ↦ b.mate d.opposite) |>.comp
      (measurable_pi_apply (⟨0, d⟩ : Dart).head))

/-- IID field and an independent uniform outgoing port at the origin. -/
noncomputable def particleLaw (q : ℝ) (hq : 0 < q ∧ q < 1) :
    Measure (Config × Direction) :=
  (4 : ℝ≥0∞)⁻¹ • ∑ d : Direction, (iidLaw q hq).map (fun ω ↦ (ω, d))

instance particleLaw_probability (q : ℝ) (hq : 0 < q ∧ q < 1) :
    IsProbabilityMeasure (particleLaw q hq) where
  measure_univ := by
    have hmeas (d : Direction) : Measurable (fun ω : Config ↦ (ω, d)) :=
      measurable_id.prodMk measurable_const
    have hcard : Fintype.card Direction = 4 := by decide
    rw [particleLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    simp [Measure.map_apply (hmeas _) MeasurableSet.univ, hcard]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem particleShift_measurePreserving (q : ℝ) (hq : 0 < q ∧ q < 1) :
    MeasurePreserving particleShift (particleLaw q hq) (particleLaw q hq) := by
  classical
  refine ⟨measurable_particleShift, ?_⟩
  let root (d : Direction) (ω : Config) := (ω, d)
  let paired (d : Direction) (ω : Config) := (ω, (ω 0).mate d.opposite)
  have hr (d : Direction) : Measurable (root d) := measurable_id.prodMk measurable_const
  have hp (d : Direction) : Measurable (paired d) :=
    measurable_id.prodMk ((measurable_of_finite (fun b : Pairing ↦ b.mate d.opposite)).comp (measurable_pi_apply (0 : Vertex)))
  have htranslate (d : Direction) : Measurable (translateConfig d.step) :=
    .of_eval fun x ↦ measurable_pi_apply (x + d.step)
  unfold particleLaw
  rw [← Measure.mapₗ_apply_of_measurable measurable_particleShift, map_smul, map_sum]
  congr 1
  have hmap (d : Direction) :
      Measure.mapₗ particleShift ((iidLaw q hq).map (root d)) =
        (iidLaw q hq).map (paired d) := by
    rw [Measure.mapₗ_apply_of_measurable measurable_particleShift,
      Measure.map_map measurable_particleShift (hr d),
      show particleShift ∘ root d = paired d ∘ translateConfig d.step by
        funext ω
        simp [root, paired, particleShift, Dart.head,
          successor, pairAtTail, Dart.reverse, translateConfig],
      ← Measure.map_map (hp d) (htranslate d), iidLaw_translate]
  change (∑ d, Measure.mapₗ particleShift ((iidLaw q hq).map (root d))) =
    ∑ d, (iidLaw q hq).map (root d)
  simp_rw [hmap]
  ext s hs
  simp only [Measure.finsetSum_apply, Measure.map_apply (hp _) hs,
    Measure.map_apply (hr _) hs]
  simp_rw [← lintegral_indicator_one (hs.preimage (hp _)),
    ← lintegral_indicator_one (hs.preimage (hr _))]
  rw [← lintegral_finsetSum, ← lintegral_finsetSum]
  · apply lintegral_congr
    intro ω
    let next : Direction ≃ Direction :=
      ⟨fun d ↦ (ω 0).mate d.opposite, fun d ↦ ((ω 0).mate d).opposite,
        by intro d; simp, by intro d; simp⟩
    simpa only [Set.indicator_apply, Set.mem_preimage, paired, root, next, Equiv.coe_fn_mk, Pi.one_apply] using
      Equiv.sum_comp next (fun d ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (root d ω))
  · intro d _
    exact measurable_const.indicator (hs.preimage (hr d))
  · intro d _
    exact measurable_const.indicator (hs.preimage (hp d))

def rootSurvival : Set (Config × Direction) :=
  {s | ¬ Periodic s.1 (⟨0, s.2⟩ : Dart)}

theorem measurableSet_rootSurvival : MeasurableSet rootSurvival := by
  have heq : rootSurvival =
      ⋃ d : Direction, Prod.fst ⁻¹' {ω | Periodic ω (⟨0, d⟩ : Dart)}ᶜ ∩
        Prod.snd ⁻¹' {d} := by
    ext s
    simp [rootSurvival]
  rw [heq]
  exact MeasurableSet.iUnion fun d ↦
    ((measurableSet_periodic _).compl.preimage measurable_fst).inter
      ((measurableSet_singleton _).preimage measurable_snd)

theorem particleShift_preimage_rootSurvival : particleShift ⁻¹' rootSurvival = rootSurvival := by
  ext s
  let e : Dart := ⟨0, s.2⟩
  let next : Dart := ⟨0, (successor s.1 e).direction⟩
  let v := e.head
  have he : next.translate v = successor s.1 e := by
    apply Dart.ext
    · simp [next, v, Dart.translate]
    · rfl
  have ht : Function.Injective (Dart.translate v) := by
    intro d f h
    apply Dart.ext
    · exact add_right_cancel (congrArg Dart.tail h)
    · have hd := congrArg Dart.direction h
      exact hd
  have hperiod : Periodic (translateConfig v s.1) next ↔ Periodic s.1 (next.translate v) := by
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨n, hn, ((translate_successor v s.1).iterate_right n next).symm.trans
        (congrArg (Dart.translate v) h)⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨n, hn, ht (((translate_successor v s.1).iterate_right n next).trans h)⟩
  change (¬ Periodic (translateConfig v s.1) next) ↔ ¬ Periodic s.1 e
  rw [hperiod, he]
  exact not_congr (by simpa [orbit] using periodic_orbit_iff s.1 e 1)

theorem particleShift_measurePreserving_on_survival (q : ℝ) (hq : 0 < q ∧ q < 1) :
    MeasurePreserving particleShift ((particleLaw q hq).restrict rootSurvival)
      ((particleLaw q hq).restrict rootSurvival) := by
  refine ⟨measurable_particleShift, ?_⟩
  rw [← particleShift_preimage_rootSurvival,
    ← Measure.restrict_map measurable_particleShift measurableSet_rootSurvival,
    (particleShift_measurePreserving q hq).map_eq, particleShift_preimage_rootSurvival]

theorem LastRayHypotheses.positive_particleSurvival {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) : 0 < particleLaw q hq rootSurvival := by
  classical
  have hmeas (d : Direction) : Measurable (fun ω : Config ↦ (ω, d)) :=
    measurable_id.prodMk measurable_const
  have he : (fun ω : Config ↦ (ω, Direction.east)) ⁻¹' rootSurvival =
      {ω | ¬ Periodic ω (⟨0, .east⟩ : Dart)} := rfl
  rw [particleLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have hle :
      (iidLaw q hq).map (fun ω ↦ (ω, Direction.east)) rootSurvival ≤
        ∑ d : Direction, (iidLaw q hq).map (fun ω ↦ (ω, d)) rootSurvival :=
    Finset.single_le_sum
      (f := fun d : Direction ↦ (iidLaw q hq).map (fun ω ↦ (ω, d)) rootSurvival)
      (fun _ _ ↦ zero_le) (Finset.mem_univ Direction.east)
  rw [Measure.map_apply (hmeas _) measurableSet_rootSurvival, he] at hle
  exact ENNReal.mul_pos (by simp) (h.rootedSurvival.trans_le hle).ne'

theorem LastRayHypotheses.positive_restricted_particleLaw {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) : 0 < ((particleLaw q hq).restrict rootSurvival).real Set.univ := by
  rw [Measure.real_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos h.positive_particleSurvival.ne' (measure_ne_top _ _)

def checkerboard (v : Vertex) : ℝ := if Even (v.1 + v.2) then 1 else -1

theorem checkerboard_add_step (v : Vertex) (d : Direction) :
    checkerboard (v + d.step) = -checkerboard v := by
  cases d <;>
    simp only [checkerboard, Direction.step, Prod.fst_add, Prod.snd_add, add_zero, Int.even_iff] <;>
    split_ifs <;> first | omega | norm_num

/-- Integer coordinates of the lower-left vertex of the face on the
left of an oriented dart. -/
def leftFace (e : Dart) : Vertex :=
  match e.direction with
  | .east => e.tail
  | .north => (e.tail.1 - 1, e.tail.2)
  | .west => (e.tail.1 - 1, e.tail.2 - 1)
  | .south => (e.tail.1, e.tail.2 - 1)

theorem checkerboard_leftFace_reverse (e : Dart) :
    checkerboard (leftFace e.reverse) = -checkerboard (leftFace e) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d <;>
    simp [leftFace, Dart.reverse, Dart.head, Direction.step, Direction.opposite,
      checkerboard, Int.even_iff] <;>
    split_ifs <;> first | omega | norm_num

theorem checkerboard_leftFace_successor (ω : Config) (e : Dart) :
    checkerboard (leftFace (successor ω e)) =
      if (successor ω e).direction = e.direction then -checkerboard (leftFace e)
      else checkerboard (leftFace e) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  change checkerboard (leftFace ⟨(x, y) + d.step, (ω ((x, y) + d.step)).mate d.opposite⟩) =
    if (ω ((x, y) + d.step)).mate d.opposite = d then
      -checkerboard (leftFace ⟨(x, y), d⟩) else checkerboard (leftFace ⟨(x, y), d⟩)
  generalize ω ((x, y) + d.step) = b
  cases b <;> cases d <;>
    simp [leftFace, Direction.opposite, Pairing.mate, Direction.step, checkerboard, Int.even_iff] <;>
    split_ifs <;> first | omega | norm_num

def cyclicPortIndex : Direction → ℕ
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

/-- Strictly between two ports, following their counterclockwise order. -/
def portBetween (a b v : Direction) : Prop :=
  let i := cyclicPortIndex a
  let j := cyclicPortIndex b
  let k := cyclicPortIndex v
  if i < j then i < k ∧ k < j else i < k ∨ k < j

/-- Two distinct passages at a vertex alternate on the boundary of a
small disk exactly for the straight pairing. -/
theorem transverse_port_pairs_iff_straight (p : Pairing) (a b : Direction)
    (hab : b ≠ a) (hpair : b ≠ p.mate a) :
    (portBetween a (p.mate a) b ↔ ¬ portBetween a (p.mate a) (p.mate b)) ↔
      p = Pairing.straight := by
  cases p <;> cases a <;> cases b <;>
    simp_all [portBetween, cyclicPortIndex, Pairing.mate, Direction.opposite]

/-- The two possible absolute start parities give opposite signed window
sums, for any fixed list of sampled values. -/
theorem parity_shift_sum (m n : ℕ) (values : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, (-1 : ℝ) ^ (m + 1 + j) * values j) =
      -(∑ j ∈ Finset.range n, (-1 : ℝ) ^ (m + j) * values j) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show m + 1 + j = (m + j) + 1 by omega, pow_succ]
  ring

/-- A sign that flips at each step becomes constant after alternating its
time sign. -/
theorem alternating_iterate {State : Type*} (shift : State → State) (sign : State → ℝ)
    (hstep : ∀ s, sign (shift s) = -sign s) (s : State) (n : ℕ) :
    sign (shift^[n] s) = (-1 : ℝ) ^ n * sign s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hstep, ih, pow_succ]
    ring

section MaximalAverage

variable {State : Type*}

/-- The positive maximum of the sums over prefixes of length at most the
given horizon. The empty prefix has sum zero. -/
def maxPrefixSum (shift : State → State) (f : State → ℝ) : ℕ → State → ℝ
  | 0, _ => 0
  | n + 1, s => max 0 (f s + maxPrefixSum shift f n (shift s))

theorem maxPrefixSum_nonneg (shift : State → State) (f : State → ℝ) (n : ℕ) (s : State) :
    0 ≤ maxPrefixSum shift f n s := by
  cases n <;> simp [maxPrefixSum]

theorem maxPrefixSum_mono (shift : State → State) (f : State → ℝ) (s : State) :
    Monotone fun n ↦ maxPrefixSum shift f n s := by
  suffices h : ∀ n s, maxPrefixSum shift f n s ≤ maxPrefixSum shift f (n + 1) s from
    monotone_nat_of_le_succ fun n ↦ h n s
  intro n
  induction n with
  | zero => exact maxPrefixSum_nonneg shift f 1
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (add_le_add_right (ih (shift x)) _)

def prefixSum (shift : State → State) (f : State → ℝ) (n : ℕ) (s : State) : ℝ :=
  ∑ j ∈ Finset.range n, f (shift^[j] s)

theorem prefixSum_succ (shift : State → State) (f : State → ℝ) (n : ℕ) (s : State) :
    prefixSum shift f (n + 1) s = f s + prefixSum shift f n (shift s) := by
  rw [prefixSum, Finset.sum_range_succ']
  simp [prefixSum, Function.iterate_succ_apply, add_comm]

theorem prefixSum_le_maxPrefixSum (shift : State → State) (f : State → ℝ)
    {k n : ℕ} (h : k ≤ n) (s : State) :
    prefixSum shift f k s ≤ maxPrefixSum shift f n s := by
  induction k generalizing s n with
  | zero => simpa [prefixSum] using maxPrefixSum_nonneg shift f n s
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [prefixSum_succ, maxPrefixSum]
      exact le_max_of_le_right (add_le_add_right (ih (by omega) (shift s)) _)

theorem maxPrefixSum_eq_some_prefix (shift : State → State) (f : State → ℝ)
    (n : ℕ) (s : State) : ∃ k ≤ n, maxPrefixSum shift f n s = prefixSum shift f k s := by
  induction n generalizing s with
  | zero => exact ⟨0, le_rfl, by simp [maxPrefixSum, prefixSum]⟩
  | succ n ih =>
    have hprefix := ih (shift s)
    by_cases h : 0 ≤ f s + maxPrefixSum shift f n (shift s)
    · obtain ⟨k, hk, heq⟩ := hprefix
      exact ⟨k + 1, Nat.succ_le_succ hk,
        by rw [maxPrefixSum, max_eq_right h, heq, prefixSum_succ]⟩
    · exact ⟨0, Nat.zero_le _, by simp [maxPrefixSum, prefixSum, max_eq_left (le_of_not_ge h)]⟩

variable [MeasurableSpace State]

theorem measurable_maxPrefixSum {shift : State → State} {f : State → ℝ}
    (hs : Measurable shift) (hf : Measurable f) (n : ℕ) :
    Measurable (maxPrefixSum shift f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hs))

theorem integrable_maxPrefixSum {μ : Measure State} {shift : State → State} {f : State → ℝ}
    (hs : MeasurePreserving shift μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (maxPrefixSum shift f n) μ := by
  induction n with
  | zero => exact integrable_zero State ℝ μ
  | succ n ih =>
    exact (integrable_zero State ℝ μ).sup (hf.add (hs.integrable_comp_of_integrable ih))

/-- Finite-horizon maximal ergodic inequality, for the sign-averaging step. -/
theorem integral_nonneg_on_positive_maxPrefixSum {μ : Measure State} {shift : State → State}
    {f : State → ℝ} (hs : MeasurePreserving shift μ μ) (hm : Measurable f)
    (hf : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ s in {s | 0 < maxPrefixSum shift f (n + 1) s}, f s ∂μ := by
  let M := maxPrefixSum shift f (n + 1)
  let E := {s | 0 < M s}
  have hmM : Measurable M := measurable_maxPrefixSum hs.measurable hm _
  have hiM : Integrable M μ := integrable_maxPrefixSum hs hf _
  have hiMT : Integrable (M ∘ shift) μ := hs.integrable_comp_of_integrable hiM
  have he : MeasurableSet E := measurableSet_lt measurable_const hmM
  have hbound (s : State) : M s - M (shift s) ≤ E.indicator f s := by
    by_cases h : s ∈ E
    · have hp : 0 < max 0 (f s + maxPrefixSum shift f n (shift s)) := h
      have hpos : 0 < f s + maxPrefixSum shift f n (shift s) := by
        by_contra! hn
        rw [max_eq_left hn] at hp
        exact lt_irrefl 0 hp
      rw [Set.indicator_of_mem h]
      have hm₁ : M s = f s + maxPrefixSum shift f n (shift s) :=
        max_eq_right hpos.le
      have hm₂ : maxPrefixSum shift f n (shift s) ≤ M (shift s) :=
        maxPrefixSum_mono shift f (shift s) (Nat.le_succ n)
      linarith
    · have hn : M s ≤ 0 := le_of_not_gt h
      rw [Set.indicator_of_notMem h]
      exact sub_nonpos.mpr (hn.trans (maxPrefixSum_nonneg shift f _ _))
  have hcomp : (∫ s, M (shift s) ∂μ) = ∫ s, M s ∂μ := by
    rw [← integral_map hs.measurable.aemeasurable hmM.aestronglyMeasurable, hs.map_eq]
  have hcompare :=
    integral_mono (hiM.sub hiMT) (hf.indicator he) hbound
  rw [integral_sub' hiM hiMT, show (∫ s, (M ∘ shift) s ∂μ) = _ from hcomp,
    sub_self, integral_indicator he] at hcompare
  exact hcompare

theorem integral_nonneg_on_exists_positive_prefixSum {μ : Measure State}
    {shift : State → State} {f : State → ℝ} (hs : MeasurePreserving shift μ μ)
    (hm : Measurable f) (hf : Integrable f μ) :
    0 ≤ ∫ s in {s | ∃ n, 0 < prefixSum shift f n s}, f s ∂μ := by
  let E (n : ℕ) := {s | 0 < maxPrefixSum shift f (n + 1) s}
  have hE : (⋃ n, E n) = {s | ∃ n, 0 < prefixSum shift f n s} := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨k, _, hk⟩ := maxPrefixSum_eq_some_prefix shift f (n + 1) s
      exact ⟨k, hk ▸ hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn.trans_le (prefixSum_le_maxPrefixSum shift f (Nat.le_succ _) s)⟩
  have hmeas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (measurable_maxPrefixSum hs.measurable hm _)
  have hmono : Monotone E := fun _ _ h _ hx ↦
    hx.trans_le (maxPrefixSum_mono shift f _ (Nat.succ_le_succ h))
  rw [← hE]
  exact ge_of_tendsto' (tendsto_setIntegral_of_monotone hmeas hmono hf.integrableOn)
    (integral_nonneg_on_positive_maxPrefixSum hs hm hf)

/-- If a local observable approximates the alternating sign in mean, this
inequality controls the set where any prefix accumulates too much error. -/
theorem measure_prefix_error_le {μ : Measure State} [IsFiniteMeasure μ]
    {shift : State → State} {g : State → ℝ} (hs : MeasurePreserving shift μ μ)
    (hm : Measurable g) (hi : Integrable g μ) (hg : ∀ s, 0 ≤ g s) (η : ℝ) :
    μ.real {s | ∃ n : ℕ, η * (n : ℝ) < prefixSum shift g n s} * η ≤ ∫ s, g s ∂μ := by
  let E := {s | ∃ n : ℕ, η * (n : ℝ) < prefixSum shift g n s}
  have heq : {s | ∃ n, 0 < prefixSum shift (fun s ↦ g s - η) n s} = E := by
    ext s
    simp only [E, Set.mem_ofPred_eq, prefixSum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_pos, mul_comm η]
  have h : 0 ≤ ∫ s in {s | ∃ n, 0 < prefixSum shift (fun s ↦ g s - η) n s},
      g s - η ∂μ :=
    integral_nonneg_on_exists_positive_prefixSum hs (hm.sub measurable_const)
      (hi.sub (integrable_const η))
  rw [heq, integral_sub hi.integrableOn (integrable_const η).integrableOn,
    setIntegral_const, smul_eq_mul] at h
  exact (sub_nonneg.mp h).trans (setIntegral_le_integral hi (Eventually.of_forall hg))

end MaximalAverage

/-- A uniform prefix bound on approximation error also controls the error
over each shorter segment of a trajectory. -/
theorem alternating_segment_pos_of_values {State : Type*} (shift : State → State)
    (sign observable : State → ℝ) (s : State)
    (hvalues : ∀ j, sign (shift^[j] s) = (-1 : ℝ) ^ j) (start length : ℕ)
    {η loss : ℝ}
    (herror : prefixSum shift (fun x ↦ |observable x - sign x|) (start + length) s ≤
      η * ((start + length : ℕ) : ℝ))
    (hpositive : η * ((start + length : ℕ) : ℝ) + loss < length) :
    loss < ∑ j ∈ Finset.range length, (-1 : ℝ) ^ (start + j) * observable (shift^[start + j] s) := by
  let err (j : ℕ) := |observable (shift^[j] s) - sign (shift^[j] s)|
  have hsegerr : ∑ j ∈ Finset.range length, err (start + j) ≤
      η * ((start + length : ℕ) : ℝ) := by
    rw [prefixSum, Finset.sum_range_add] at herror
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range start, err j :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    change (∑ j ∈ Finset.range start, err j) + (∑ j ∈ Finset.range length, err (start + j)) ≤ _ at herror
    linarith
  have hpoint (j : ℕ) :
      1 - err (start + j) ≤ (-1 : ℝ) ^ (start + j) * observable (shift^[start + j] s) := by
    rw [show err (start + j) = |observable (shift^[start + j] s) - (-1 : ℝ) ^ (start + j)| by
      simp [err, hvalues]]
    rcases (neg_one_pow_eq_or ℝ (start + j)) with hp | hp
    · rw [hp, one_mul]
      linarith [neg_abs_le (observable (shift^[start + j] s) - 1)]
    · rw [hp, neg_one_mul]
      linarith [le_abs_self (observable (shift^[start + j] s) - -1)]
  have hsum := Finset.sum_le_sum (fun j _ ↦ hpoint j) (s := Finset.range length)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  linarith

theorem alternating_segment_pos {State : Type*} (shift : State → State)
    (sign observable : State → ℝ) (s : State) (hstart : sign s = 1)
    (hstep : ∀ x, sign (shift x) = -sign x) (start length : ℕ)
    {η loss : ℝ}
    (herror : prefixSum shift (fun x ↦ |observable x - sign x|) (start + length) s ≤
      η * ((start + length : ℕ) : ℝ))
    (hpositive : η * ((start + length : ℕ) : ℝ) + loss < length) :
    loss < ∑ j ∈ Finset.range length, (-1 : ℝ) ^ (start + j) * observable (shift^[start + j] s) :=
  alternating_segment_pos_of_values shift sign observable s
    (fun j ↦ by simp [alternating_iterate shift sign hstep, hstart]) start length herror hpositive

end Lorentz.UniqueRay
