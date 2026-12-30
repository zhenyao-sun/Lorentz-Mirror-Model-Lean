import LorentzMirror.Homogenization.TerminalLimit
import Mathlib.Algebra.Ring.Periodic

open Filter Function MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Names for elementary and terminal darts that do not depend on the
finite box. The terminal's site and port are both retained. -/
abbrev PhysicalDart (d : ℕ) := State d ⊕ State d

def physicalDartSite : PhysicalDart d → Site d := Sum.elim Prod.fst Prod.fst

def finiteDartName (V : CutVolume d) : V.Dart → PhysicalDart d :=
  Sum.map (CutVolume.PortAt.state V) (fun b => b.val.state)

theorem finiteDartName_injective (V : CutVolume d) :
    Function.Injective (finiteDartName V) := by
  refine Sum.map_injective.mpr ⟨?_, ?_⟩
  · intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd : State d → Port d) h)
  · intro a b h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd : State d → Port d) h))

/-- The infinite physical cross on globally named darts. -/
def namedCross (cut : PhysicalBond d → Bool) : PhysicalDart d → PhysicalDart d
  | .inl a => if cut (physicalBond a) = true then .inr a else .inl (reverseState a)
  | .inr a => .inl a

/-- Physical turn, hidden at the retained core and the terminal. -/
noncomputable def namedTurn (ω : Environment d) (core : Set (Site d)) :
    PhysicalDart d → PhysicalDart d
  | .inl a => if a.1 ∈ core then .inl a else .inl (a.1, ω a.1 a.2)
  | .inr a => .inr a

noncomputable def namedStep (ω : Environment d) (cut : PhysicalBond d → Bool)
    (core : Set (Site d)) : PhysicalDart d → PhysicalDart d :=
  namedTurn ω core ∘ namedCross cut

private theorem finiteDartName_cross (V : CutVolume d) (a : V.Dart)
    (hnear : ∀ x, finiteDartName V a = .inl x → (reverseState x).1 ∈ V.sites) :
    finiteDartName V (V.cross a) = namedCross V.cut (finiteDartName V a) := by
  classical
  cases a with
  | inr t => rfl
  | inl x =>
    have hx := hnear x.state rfl
    change x.neighbor ∈ V.sites at hx
    by_cases h : V.cut (physicalBond x.state) = true
    · have ht : V.IsTerminated x := Or.inr h
      simp [CutVolume.cross, finiteDartName, namedCross, ht, h]
    · have ht : ¬ V.IsTerminated x := fun he => he.elim (fun hm => hm hx) h
      simp only [CutVolume.cross, dite_eq_right ht, finiteDartName, Sum.map_inl, namedCross,
        ite_eq_right h]
      rfl

/-- The cut field seen by a finite box kills every crossing of its boundary. -/
noncomputable def finiteBoxCut (V : CutVolume d) (e : PhysicalBond d) : Bool :=
  if ∀ x ∈ e, x ∈ V.sites then V.cut e else true

theorem finiteDartName_cross_boxCut (V : CutVolume d) (a : V.Dart) :
    finiteDartName V (V.cross a) = namedCross (finiteBoxCut V) (finiteDartName V a) := by
  classical
  cases a with
  | inr t => rfl
  | inl x =>
    have hnear : (∀ y ∈ physicalBond x.state, y ∈ V.sites) ↔ x.neighbor ∈ V.sites := by
      constructor
      · intro h
        exact h _ (Sym2.mem_mk_right _ _)
      · intro h y hy
        rcases Sym2.mem_iff.mp hy with h' | h'
        · subst y
          exact x.1.property
        · exact h' ▸ h
    have hterm : V.IsTerminated x ↔ finiteBoxCut V (physicalBond x.state) = true := by
      by_cases h : x.neighbor ∈ V.sites <;> simp [CutVolume.IsTerminated,finiteBoxCut,hnear,h]
    by_cases h : V.IsTerminated x
    · simp [CutVolume.cross,finiteDartName,namedCross,h,hterm.mp h]
    · simp only [CutVolume.cross,dite_eq_right h,finiteDartName,Sum.map_inl,namedCross,
        ite_eq_right (fun h' => h (hterm.mpr h'))]
      rfl

theorem finiteDartName_turn (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (K : Set (Site d)) (a : V.Dart)
    (hag : physicalDartSite (finiteDartName V a) ∈ core ↔
      physicalDartSite (finiteDartName V a) ∈ K) :
    finiteDartName V (V.exposedTurn ω core a) = namedTurn ω K (finiteDartName V a) := by
  classical
  cases a with
  | inr t => rfl
  | inl x =>
    change x.1.val ∈ core ↔ x.1.val ∈ K at hag
    by_cases hx : x.1.val ∈ core
    · simp [CutVolume.exposedTurn, namedTurn, finiteDartName, CutVolume.PortAt.state, hx, hag.mp hx]
    · have hn : x.1.val ∉ K := fun h => hx (hag.mpr h)
      simp [CutVolume.exposedTurn, namedTurn, CutVolume.scatter, finiteDartName,
        CutVolume.PortAt.state, hx, hn]

/-- Iterating in a box is exactly iterating the named route in the
physical cut configuration with its boundary bonds killed. -/
theorem finiteDartName_iterate_boxCut (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (a : V.ActiveDart ω) (n : ℕ) :
    finiteDartName V (((V.alternating ω core).step^[n]) a).val =
      (namedStep ω (finiteBoxCut V) (core : Set (Site d)))^[n] (finiteDartName V a.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    let x := ((V.alternating ω core).step^[n]) a
    change finiteDartName V (V.exposedTurn ω core (V.cross x.val)) =
      namedTurn ω (core : Set (Site d)) (namedCross (finiteBoxCut V) (finiteDartName V x.val))
    rw [finiteDartName_turn V ω core (core : Set (Site d)) (V.cross x.val) Iff.rfl,
      finiteDartName_cross_boxCut]

private theorem finiteNamedStep_eq (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (K : Set (Site d)) (a : V.ActiveDart ω)
    (hnear : ∀ x, finiteDartName V a.val = .inl x → (reverseState x).1 ∈ V.sites)
    (hag : physicalDartSite (namedCross V.cut (finiteDartName V a.val)) ∈ core ↔
      physicalDartSite (namedCross V.cut (finiteDartName V a.val)) ∈ K) :
    finiteDartName V ((V.alternating ω core).step a).val =
      namedStep ω V.cut K (finiteDartName V a.val) := by
  change finiteDartName V (V.exposedTurn ω core (V.cross a.val)) = _
  have hCross := finiteDartName_cross V a.val hnear
  rw [← hCross] at hag
  rw [finiteDartName_turn V ω core K (V.cross a.val) hag, hCross]
  rfl

/-- Setting the core to stop can only shorten the next route. As long
as the exposed run has no stop, its elementary states equal the
fully paired run. -/
theorem namedIterate_eq_full_before_stop (ω : Environment d)
    (c : PhysicalBond d → Bool) (K : Set (Site d)) (start : PhysicalDart d) (n : ℕ)
    (h : ∀ k, 0 < k → k ≤ n →
      namedTurn ω K ((namedStep ω c K)^[k] start) ≠ (namedStep ω c K)^[k] start) :
    (namedStep ω c K)^[n] start = (namedStep ω c ∅)^[n] start := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := h (n + 1) (Nat.succ_pos _) le_rfl
    rw [Function.iterate_succ_apply'] at hs ⊢
    let y := (namedStep ω c K)^[n] start
    have he : namedStep ω c K y = namedStep ω c ∅ y := by
      change namedTurn ω K (namedCross c y) = namedTurn ω ∅ (namedCross c y)
      cases hy : namedCross c y with
      | inr t => rfl
      | inl a =>
        have hn : a.1 ∉ K := by
          intro ha
          apply hs
          change namedTurn ω K (namedTurn ω K (namedCross c y)) = namedTurn ω K (namedCross c y)
          simp [hy, namedTurn, ha]
        simp [namedTurn, hn]
    rw [he]
    dsimp only [y]
    rw [ih (fun k hk hle => h k hk (Nat.le_succ_of_le hle)),
      Function.iterate_succ_apply' (namedStep ω c ∅)]

/-- A terminal witness for the fully paired run gives a positive finite
first return in any exposed core, possibly to an earlier core port. -/
theorem exists_namedFirstReturn_of_terminal (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) (start : PhysicalDart d) (n : ℕ) (hn : 0 < n)
    {t : State d} (h : (namedStep ω c ∅)^[n] start = .inr t) :
    ∃ m, 0 < m ∧ m ≤ n ∧
      namedTurn ω K ((namedStep ω c K)^[m] start) = (namedStep ω c K)^[m] start ∧
      ∀ k, 0 < k → k < m →
        namedTurn ω K ((namedStep ω c K)^[k] start) ≠ (namedStep ω c K)^[k] start := by
  classical
  have hex : ∃ m, 0 < m ∧ m ≤ n ∧ namedTurn ω K ((namedStep ω c K)^[m] start) =
      (namedStep ω c K)^[m] start := by
    by_contra hnone
    have hp (k : ℕ) (hk : 0 < k) (hle : k ≤ n) :
        namedTurn ω K ((namedStep ω c K)^[k] start) ≠ (namedStep ω c K)^[k] start :=
      fun he => hnone ⟨k,hk,hle,he⟩
    have hh := hp n hn le_rfl
    rw [namedIterate_eq_full_before_stop ω c K start n hp, h] at hh
    exact hh rfl
  have hm := Nat.find_spec hex
  exact ⟨Nat.find hex,hm.1,hm.2.1,hm.2.2,fun k hk hlt he =>
    Nat.find_min hex hlt ⟨hk,hlt.le.trans hm.2.1,he⟩⟩

private def infiniteDartName (c : PhysicalBond d → Bool) : CutDart c → PhysicalDart d :=
  Sum.map id Subtype.val

private theorem infiniteDartName_step (c : PhysicalBond d → Bool) (ω : Environment d)
    (K : Set (Site d)) (a : CutDart c) :
    infiniteDartName c ((InfiniteNetwork.alternating c ω K).step a) =
      namedStep ω c K (infiniteDartName c a) := by
  classical
  have crossName (b : CutDart c) :
      infiniteDartName c (InfiniteNetwork.cross c b) = namedCross c (infiniteDartName c b) := by
    cases b with
    | inl x => by_cases h : c (physicalBond x) = true <;>
        simp [infiniteDartName, namedCross, InfiniteNetwork.cross, h]
    | inr t => rfl
  have turnName (b : CutDart c) :
      infiniteDartName c (InfiniteNetwork.exposed c ω K b) =
        namedTurn ω K (infiniteDartName c b) := by
    cases b with
    | inl x => by_cases h : x.1 ∈ K <;>
        simp [infiniteDartName, namedTurn, InfiniteNetwork.exposed, h]
    | inr t => rfl
  change infiniteDartName c (InfiniteNetwork.exposed c ω K (InfiniteNetwork.cross c a)) = _
  rw [turnName, crossName]
  rfl

/-- Each escaping physical outward ray has a finite named exposed jump,
simultaneously over all possible retained core sets. -/
theorem all_escaping_namedFirstReturns_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ a : State d, Nonreturning ω a → ∀ K : Set (Site d),
      ∃ m, 0 < m ∧
        namedTurn ω K ((namedStep ω c K)^[m] (.inl a)) = (namedStep ω c K)^[m] (.inl a) ∧
        ∀ k, 0 < k → k < m → namedTurn ω K ((namedStep ω c K)^[k] (.inl a)) ≠
          (namedStep ω c K)^[k] (.inl a) := by
  filter_upwards [InfiniteNetwork.all_escaping_rays_reach_terminal_ae ω rate hpos] with c hc a ha K
  obtain ⟨n,t,ht⟩ := hc a ha
  have hcomm : Function.Semiconj (infiniteDartName c) (InfiniteNetwork.alternating c ω ∅).step
      (namedStep ω c ∅) := infiniteDartName_step c ω ∅
  have hterm := (hcomm.iterate_right (n + 1)) (Sum.inl a)
  rw [ht] at hterm
  obtain ⟨m,hm,_,hstop,hearly⟩ := exists_namedFirstReturn_of_terminal ω c K (.inl a)
    (n + 1) (Nat.succ_pos _) (t := t.val) hterm.symm
  exact ⟨m,hm,hstop,hearly⟩

/-- On a returning active component a cut seen by the reverse ray
is also reached by the forward ray, by periodicity on physical states. -/
theorem forward_cut_of_returning_active (ω : Environment d) (c : PhysicalBond d → Bool)
    (a : State d) (h : ¬ Nonreturning ω a) (ha : Retention.Active ω (infiniteKept c) a) :
    ∃ n, c (physicalBond (stateAt ω a n)) = true := by
  rcases ha with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact ⟨n, Bool.eq_true_of_not_eq_false (fun he => hn ((physicalBond_mem_infiniteKept _ _).mpr he))⟩
  simp only [Nonreturning, not_forall, not_not] at h
  obtain ⟨p,hp,hr⟩ := h
  have hperiod : Function.Periodic (stateAtInt ω a) (p : ℤ) := by
    intro x
    rw [← stateAtInt_add]
    exact congrArg (fun s => stateAtInt ω s x) hr
  let i : ℤ := n * (p : ℤ) - n
  have hi : 0 ≤ i := by
    change 0 ≤ (n : ℤ) * (p : ℤ) - n
    have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith only [mul_le_mul_of_nonneg_left hp' (show (0 : ℤ) ≤ n by exact_mod_cast Nat.zero_le n)]
  have hstate : stateAt ω a i.toNat = stateAtInt ω a (-(n : ℤ)) := by
    change stateAtInt ω a (i.toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hi]
    exact hperiod.nat_mul_sub_eq (x := (n : ℤ)) n
  have hbond : physicalBond (stateAt ω a i.toNat) =
      physicalBond (stateAt ω (reverseState a) n) := by
    rw [hstate]
    have h := reverseState_stateAtInt ω (reverseState a) (n : ℤ)
    rw [reverseState_reverseState] at h
    rw [← h, physicalBond_reverseState]
    rfl
  exact ⟨i.toNat, Bool.eq_true_of_not_eq_false (fun he =>
    hn ((physicalBond_mem_infiniteKept _ _).mpr (hbond ▸ he)))⟩

/-- No extra escape hypothesis is needed for a jump out of an active
physical dart at positive cut rate. The returning case uses a cut on its
finite orbit, and the escaping case uses the independent cuts. -/
theorem all_active_namedFirstReturns_ae (ω : Environment d) (rate : unitInterval)
    (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ a : State d,
      Retention.Active ω (infiniteKept c) a → ∀ K : Set (Site d),
      ∃ m, 0 < m ∧
        namedTurn ω K ((namedStep ω c K)^[m] (.inl a)) = (namedStep ω c K)^[m] (.inl a) ∧
        ∀ k, 0 < k → k < m → namedTurn ω K ((namedStep ω c K)^[k] (.inl a)) ≠
          (namedStep ω c K)^[k] (.inl a) := by
  filter_upwards [every_nonreturning_orbit_cut_ae ω rate hpos] with c hc a ha K
  have hcut : ∃ n, c (physicalBond (stateAt ω a n)) = true := by
    by_cases h : Nonreturning ω a
    · obtain ⟨n,_,hn⟩ := (hc a h).1 0
      exact ⟨n,hn⟩
    · exact forward_cut_of_returning_active ω c a h ha
  obtain ⟨n,t,ht⟩ := InfiniteNetwork.terminal_witness_of_cut c ω a hcut
  have hcomm : Function.Semiconj (infiniteDartName c) (InfiniteNetwork.alternating c ω ∅).step
      (namedStep ω c ∅) := infiniteDartName_step c ω ∅
  have hterm := (hcomm.iterate_right (n + 1)) (Sum.inl a)
  rw [ht] at hterm
  obtain ⟨m,hm,_,hstop,hearly⟩ := exists_namedFirstReturn_of_terminal ω c K (.inl a)
    (n + 1) (Nat.succ_pos _) (t := t.val) hterm.symm
  exact ⟨m,hm,hstop,hearly⟩

/-- The projected finite dart at each step of an agreed elementary
route, including every internal departure label. -/
theorem finiteNamedIterate_eq (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (K : Set (Site d)) (a : V.ActiveDart ω) (m : ℕ)
    (near : ∀ k < m, ∀ x, (namedStep ω V.cut K)^[k] (finiteDartName V a.val) = .inl x →
      (reverseState x).1 ∈ V.sites)
    (agree : ∀ k ≤ m,
      physicalDartSite ((namedStep ω V.cut K)^[k] (finiteDartName V a.val)) ∈ core ↔
      physicalDartSite ((namedStep ω V.cut K)^[k] (finiteDartName V a.val)) ∈ K) :
    ∀ k ≤ m, finiteDartName V (((V.alternating ω core).step)^[k] a).val =
      (namedStep ω V.cut K)^[k] (finiteDartName V a.val) := by
  let A := V.alternating ω core
  let step := namedStep ω V.cut K
  let start := finiteDartName V a.val
  have ht (y : PhysicalDart d) :
      physicalDartSite (step y) = physicalDartSite (namedCross V.cut y) := by
    unfold step namedStep
    change physicalDartSite (namedTurn ω K (namedCross V.cut y)) = _
    cases namedCross V.cut y with
    | inr z => rfl
    | inl z =>
      by_cases hz : z.1 ∈ K <;> simp [namedTurn, physicalDartSite, hz]
  intro k hk
  change finiteDartName V (A.step^[k] a).val = step^[k] start
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hlast := ih (Nat.le_of_succ_le hk)
    rw [finiteNamedStep_eq V ω core K]
    · rw [hlast]
    · intro x hx
      exact near k (Nat.lt_of_succ_le hk) x (hlast.symm.trans hx)
    · rw [hlast, ← ht, ← Function.iterate_succ_apply' step k start]
      exact agree (k + 1) hk

/-- The finite first-return route agrees with its infinite named witness
until the witnessed return, with tests only on the crossed endpoints. -/
theorem finiteFirstReturn_name_eq_of_witness (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (K : Set (Site d)) (a : V.Jump ω core) (m : ℕ)
    (hm : 0 < m)
    (near : ∀ k < m, ∀ x, (namedStep ω V.cut K)^[k] (finiteDartName V a.val.val) = .inl x →
      (reverseState x).1 ∈ V.sites)
    (agree : ∀ k ≤ m,
      physicalDartSite ((namedStep ω V.cut K)^[k] (finiteDartName V a.val.val)) ∈ core ↔
      physicalDartSite ((namedStep ω V.cut K)^[k] (finiteDartName V a.val.val)) ∈ K)
    (stop : namedTurn ω K ((namedStep ω V.cut K)^[m] (finiteDartName V a.val.val)) =
      (namedStep ω V.cut K)^[m] (finiteDartName V a.val.val))
    (noEarlier : ∀ k, 0 < k → k < m →
      namedTurn ω K ((namedStep ω V.cut K)^[k] (finiteDartName V a.val.val)) ≠
        (namedStep ω V.cut K)^[k] (finiteDartName V a.val.val)) :
    (V.alternating ω core).length a = m ∧
      finiteDartName V ((V.alternating ω core).opposite a).val.val =
        (namedStep ω V.cut K)^[m] (finiteDartName V a.val.val) := by
  let A := V.alternating ω core
  let step := namedStep ω V.cut K
  let start := finiteDartName V a.val.val
  have hiterate (k : ℕ) (hk : k ≤ m) :
      finiteDartName V (A.step^[k] a.val).val = step^[k] start :=
    finiteNamedIterate_eq V ω core K a.val m near agree k hk
  have hturn (k : ℕ) (hk : k ≤ m) :
      finiteDartName V (A.turn (A.step^[k] a.val)).val =
        namedTurn ω K (step^[k] start) := by
    change finiteDartName V (V.exposedTurn ω core (A.step^[k] a.val).val) = _
    rw [finiteDartName_turn V ω core K, hiterate k hk]
    rw [hiterate k hk]
    exact agree k hk
  have hhit : A.turn (A.step^[m] a.val) = A.step^[m] a.val := by
    apply Subtype.ext
    apply (finiteDartName_injective V)
    rw [hturn m le_rfl, hiterate m le_rfl]
    exact stop
  have hlen : A.length a = m := by
    apply le_antisymm (A.length_le_of_hit a hm hhit)
    by_contra! hlt
    have hfinal := (A.opposite a).property
    change A.turn (A.step^[A.length a] a.val) = A.step^[A.length a] a.val at hfinal
    apply noEarlier _ (A.length_pos a) hlt
    rw [← hturn _ hlt.le, hfinal, hiterate _ hlt.le]
  refine ⟨hlen, ?_⟩
  change finiteDartName V (A.step^[A.length a] a.val).val = _
  rw [hlen]
  exact hiterate m le_rfl

/-- A finite named first-return witness is reproduced by every sufficiently
large physical volume with locally stabilized core tests. -/
theorem eventually_finiteFirstReturn_name_eq {ι : Type*} {l : Filter ι}
    (ω : Environment d) (cut : PhysicalBond d → Bool) (K : Set (Site d))
    (box core : ι → Finset (Site d)) (start : PhysicalDart d) (m : ℕ) (hm : 0 < m)
    (hbox : ∀ x, ∀ᶠ n in l, x ∈ box n)
    (hcore : ∀ x, ∀ᶠ n in l, x ∈ core n ↔ x ∈ K)
    (hstop : namedTurn ω K ((namedStep ω cut K)^[m] start) = (namedStep ω cut K)^[m] start)
    (hprev : ∀ k, 0 < k → k < m →
      namedTurn ω K ((namedStep ω cut K)^[k] start) ≠ (namedStep ω cut K)^[k] start) :
    ∀ᶠ n in l, ∀ e : (CutVolume.mk (box n) cut).Jump ω (core n),
      finiteDartName (CutVolume.mk (box n) cut) e.val.val = start →
      ((CutVolume.mk (box n) cut).alternating ω (core n)).length e = m ∧
        finiteDartName (CutVolume.mk (box n) cut)
          (((CutVolume.mk (box n) cut).alternating ω (core n)).opposite e).val.val =
            (namedStep ω cut K)^[m] start := by
  have hnear (k : Fin m) : ∀ᶠ n in l, ∀ x, (namedStep ω cut K)^[k.val] start = .inl x →
      (reverseState x).1 ∈ box n := by
    cases h : (namedStep ω cut K)^[k.val] start with
    | inr t => exact Eventually.of_forall fun _ _ he => by contradiction
    | inl y =>
      filter_upwards [hbox (reverseState y).1] with n hn x hx
      exact (Sum.inl.inj hx) ▸ hn
  have hc (k : Fin (m + 1)) : ∀ᶠ n in l,
      physicalDartSite ((namedStep ω cut K)^[k.val] start) ∈ core n ↔
      physicalDartSite ((namedStep ω cut K)^[k.val] start) ∈ K := hcore _
  filter_upwards [eventually_all.mpr hnear, eventually_all.mpr hc] with n hn hc e he
  have h := finiteFirstReturn_name_eq_of_witness (CutVolume.mk (box n) cut) ω (core n) K e m hm
    (fun k hk => by rw [he]; exact hn ⟨k,hk⟩)
    (fun k hk => by rw [he]; exact hc ⟨k,Nat.lt_succ_of_le hk⟩)
    (by rw [he]; exact hstop) (by rw [he]; exact hprev)
  rw [he] at h
  exact h

end LorentzMirror.Homogenization
