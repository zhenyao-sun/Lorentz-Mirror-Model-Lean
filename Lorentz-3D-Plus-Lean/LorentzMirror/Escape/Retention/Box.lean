import LorentzMirror.Escape.Retention.Terminal

namespace LorentzMirror.Retention

/-- Uncut internal lattice bonds of a finite region. -/
def keptBonds (region : Finset (Site d)) (cuts : Set (PhysicalBond d)) : Set (PhysicalBond d) :=
  {b | (∃ s : State d, physicalBond s = b) ∧ b ∉ cuts ∧ ∀ x ∈ b, x ∈ region}

@[simp] theorem physicalBond_mem_keptBonds {region : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} {s : State d} :
    physicalBond s ∈ keptBonds region cuts ↔
      physicalBond s ∉ cuts ∧ s.1 ∈ region ∧ (reverseState s).1 ∈ region := by
  have hex : ∃ t : State d, physicalBond t = physicalBond s := ⟨s, rfl⟩
  simp only [keptBonds, Set.mem_ofPred_eq, hex, true_and]
  simp only [physicalBond, reverseState, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

theorem keptBonds_finite (region : Finset (Site d)) (cuts : Set (PhysicalBond d)) :
    (keptBonds region cuts).Finite := by
  let f : (↑region : Set (Site d)) × Port d → PhysicalBond d :=
    fun s => physicalBond (s.1.val, s.2)
  apply (Set.finite_range f).subset
  rintro _ ⟨⟨s, rfl⟩, _, hs⟩
  exact ⟨⟨⟨s.1, hs _ (Sym2.mem_mk_left _ _)⟩, s.2⟩, rfl⟩

/-- A boundary half-bond or cut half-bond points into the region. -/
abbrev BoxTerminal (region : Finset (Site d)) (cuts : Set (PhysicalBond d)) :=
  {s : Terminal (keptBonds region cuts) // (reverseState s.val).1 ∈ region}

private theorem terminalPartner_in_region (ω : Environment d) {region : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} (s : BoxTerminal region cuts)
    (n : ℕ) (h : TerminalTraversal ω (keptBonds region cuts) s.val.val n) :
    (stateAt ω s.val.val n).1 ∈ region := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.positive.ne'
  rw [show k.succ = k + 1 by rfl, stateAt_succ]
  change (reverseState (stateAt ω s.val.val k)).1 ∈ region
  cases k with
  | zero => exact s.property
  | succ k =>
    exact (physicalBond_mem_keptBonds.mp (h.interior (k + 1) (by omega) (by omega))).2.2

/-- The boundary and cut half-bonds of the box carry a perfect matching induced
by the physical trajectories of the frozen environment. -/
noncomputable def boxPartner (ω : Environment d) {region : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} (s : BoxTerminal region cuts) : BoxTerminal region cuts :=
  let hf := keptBonds_finite region cuts
  ⟨terminalPartner ω hf s.val, by
    change (reverseState (reverseState (stateAt ω s.val.val (terminalLength ω hf s.val)))).1 ∈ region
    rw [reverseState_reverseState]
    exact terminalPartner_in_region ω s _ (terminalLength_spec ω hf s.val)⟩

theorem boxPartner_involutive (ω : Environment d) (region : Finset (Site d))
    (cuts : Set (PhysicalBond d)) : Function.Involutive (boxPartner ω (region := region) (cuts := cuts)) :=
  fun s => Subtype.ext (terminalPartner_involutive ω (keptBonds_finite region cuts) s.val)

theorem boxPartner_ne (ω : Environment d) {region : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} (s : BoxTerminal region cuts) : boxPartner ω s ≠ s :=
  fun h => terminalPartner_ne ω (keptBonds_finite region cuts) s.val (congrArg Subtype.val h)

private theorem stateAt_agree_on_arrivals {ω σ : Environment d} {s : State d} {n : ℕ}
    (h : ∀ k < n, ω (reverseState (stateAt ω s k)).1 = σ (reverseState (stateAt ω s k)).1) :
    stateAt ω s n = stateAt σ s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ, stateAt_succ, ← ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    exact congrArg (fun m : Matching d =>
      ((reverseState (stateAt ω s n)).1, m (stateAt ω s n).2.opposite))
        (h n (Nat.lt_succ_self _))

/-- The induced terminal matching depends only on matchings at the kept
region's sites. In particular an erased domain's exterior pairing can be
read before revealing any matching in the erased domain. -/
theorem boxPartner_congr {ω σ : Environment d} {region : Finset (Site d)}
    {cuts : Set (PhysicalBond d)} (h : ∀ u ∈ region, ω u = σ u)
    (s : BoxTerminal region cuts) : boxPartner ω s = boxPartner σ s := by
  let hf := keptBonds_finite region cuts
  let n := terminalLength ω hf s.val
  have ht : TerminalTraversal ω (keptBonds region cuts) s.val.val n :=
    terminalLength_spec ω hf s.val
  have hstate (k : ℕ) (hk : k ≤ n) : stateAt ω s.val.val k = stateAt σ s.val.val k := by
    apply stateAt_agree_on_arrivals
    intro j hj
    apply h
    cases j with
    | zero => exact s.property
    | succ j =>
      exact (physicalBond_mem_keptBonds.mp (ht.interior (j + 1) (by omega) (by omega))).2.2
  have ht' : TerminalTraversal σ (keptBonds region cuts) s.val.val n := by
    refine ⟨ht.entry, ht.positive, ?_, ?_⟩
    · rw [← hstate n le_rfl]
      exact ht.exit
    · intro k hk hkn
      rw [← hstate k hkn.le]
      exact ht.interior k hk hkn
  have hn := (terminalLength_spec σ hf s.val).length_unique ht'
  apply Subtype.ext
  apply Subtype.ext
  change reverseState (stateAt ω s.val.val n) =
    reverseState (stateAt σ s.val.val (terminalLength σ hf s.val))
  rw [hn, hstate n le_rfl]

end LorentzMirror.Retention
