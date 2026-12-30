import LorentzMirror.Homogenization.SeparatedRootSigns

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- The physical terminal name that owns the fair sign. The bit value
which makes the oriented departure forward is the associated comparison. -/
noncomputable def outgoingBitKey (rank : State d → ℕ) (a b : State d) : State d :=
  if rank a < rank b then a else b

noncomputable def outgoingBitValue (rank : State d → ℕ) (a b : State d) : Bool :=
  decide (rank a < rank b)

theorem outgoingBit_eq_iff (rank : State d → ℕ) (bits : State d → Bool) (a b : State d) :
    bits (outgoingBitKey rank a b) = outgoingBitValue rank a b ↔
      sharedPathForward rank bits a b = true := by
  by_cases h : rank a < rank b <;> simp [outgoingBitKey,outgoingBitValue,sharedPathForward,h]

private theorem reverse_readout {ω : Environment d} {kept : Set (PhysicalBond d)}
    {a b : State d} {n : ℕ} (h : terminalReadout ω kept a = some (n,b)) :
    terminalReadout ω kept (reverseState b) = some (n,reverseState a) := by
  obtain ⟨ht,he⟩ := terminalReadout_eq_some_iff.mp h
  rw [← he]
  exact terminalReadout_eq_some_iff.mpr ⟨ht.reverse,stateAt_reverse_end ω a n⟩

theorem separatedRoot_outgoingBitKeys_ne (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) {a b c : State d} {n m : ℕ}
    (hb : terminalReadout ω (infiniteKept cut) a = some (n,b))
    (hc : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,c))
    (hsep : b ≠ a) :
    outgoingBitKey rank (reverseState a) b ≠ outgoingBitKey rank a c := by
  have hca : c ≠ reverseState a := by
    intro he
    subst c
    have h := reverse_readout hc
    rw [reverseState_reverseState,hb] at h
    exact hsep (congrArg Prod.snd (Option.some.inj h))
  have hbc : b ≠ c := by
    intro he
    subst c
    have h := (reverse_readout hb).symm.trans (reverse_readout hc)
    exact reverseState_ne a (by simpa using
      (congrArg (fun z => reverseState z.2) (Option.some.inj h)).symm)
  unfold outgoingBitKey
  split <;> split
  · exact reverseState_ne _
  · exact hca.symm
  · exact hsep
  · exact hbc

/-- For the two actual separated readouts, every finite sign pattern
on other named terminals retains its fair product probability when
both root signs are forced outward. -/
theorem separatedRoot_cond_offRootSignPattern (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) {a b c : State d} {n m : ℕ}
    (hb : terminalReadout ω (infiniteKept cut) a = some (n,b))
    (hc : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,c))
    (hsep : b ≠ a) {R : Type*} [Fintype R] (key : R ↪ State d) (v : R → Bool)
    (hleft : ∀ i, key i ≠ outgoingBitKey rank (reverseState a) b)
    (hright : ∀ i, key i ≠ outgoingBitKey rank a c) :
    (commonSignLaw d)[{bits | ∀ i, bits (key i) = v i} |
      {bits | sharedPathForward rank bits (reverseState a) b = true ∧
        sharedPathForward rank bits a c = true}] = ((2:ℝ≥0∞)⁻¹)^Fintype.card R := by
  classical
  let left := outgoingBitKey rank (reverseState a) b
  let right := outgoingBitKey rank a c
  let f : Bool → State d := fun t => if t then left else right
  let values : Bool → Bool :=
    fun t => if t then outgoingBitValue rank (reverseState a) b else outgoingBitValue rank a c
  have hne : left ≠ right := separatedRoot_outgoingBitKeys_ne ω cut rank hb hc hsep
  have hf : Function.Injective f := by
    intro i j hij
    cases i <;> cases j <;> simp_all [f]
  let joined : Bool ⊕ R ↪ State d := ⟨Sum.elim f key, by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (hf h)
      | inr j => cases i <;> exact (by
          first | exact (hright j h.symm).elim | exact (hleft j h.symm).elim)
    | inr i =>
      cases y with
      | inl j => cases j <;> exact (by
          first | exact (hright i h).elim | exact (hleft i h).elim)
      | inr j => exact congrArg Sum.inr (key.injective h)⟩
  let S : Set (State d → Bool) := {bits |
    sharedPathForward rank bits (reverseState a) b = true ∧ sharedPathForward rank bits a c = true}
  let T : Set (State d → Bool) := {bits | ∀ i, bits (key i) = v i}
  have hs : S = {bits | ∀ i, bits (f i) = values i} := by
    ext bits
    constructor
    · intro h i
      cases i
      · exact (outgoingBit_eq_iff rank bits a c).mpr h.2
      · exact (outgoingBit_eq_iff rank bits (reverseState a) b).mpr h.1
    · intro h
      exact ⟨(outgoingBit_eq_iff rank bits (reverseState a) b).mp (h true),
        (outgoingBit_eq_iff rank bits a c).mp (h false)⟩
  have hmS : MeasurableSet S := by
    rw [hs, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply (f i) : Measurable fun bits : State d → Bool => bits (f i))
        (measurableSet_singleton (values i))
  have hST : S ∩ T = {bits | ∀ i, bits (joined i) = Sum.elim values v i} := by
    rw [hs]
    ext bits
    constructor
    · intro h i
      cases i with
      | inl j => exact h.1 j
      | inr j => exact h.2 j
    · exact fun h => ⟨fun j => h (.inl j),fun j => h (.inr j)⟩
  change (commonSignLaw d)[T | S] = _
  rw [cond_apply hmS,hST,commonSignLaw_injective_pattern,Fintype.card_sum,Fintype.card_bool,
    pow_add,separatedRoot_twoOutgoing_signLaw ω cut rank hb hc hsep,← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]

/-- A named sign can appear at a cut only through one of its two
physical terminal readouts. -/
def cutUsesTerminalBit (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) (key : State d) (c : PhysicalBond d) : Prop :=
  ∃ (a e : State d) (n : ℕ), physicalBond a = c ∧
    terminalReadout ω (infiniteKept cut) (reverseState a) = some (n,e) ∧
    outgoingBitKey rank a e = key

/-- On frozen paths and cuts a shared terminal bit can contribute
to at most two distinct physical cut bonds. -/
theorem cutUsesTerminalBit_card_le_two (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) (key : State d) (W : Finset (PhysicalBond d)) :
    (W.filter (cutUsesTerminalBit ω cut rank key)).card ≤ 2 := by
  classical
  by_cases h : ∃ (n : ℕ) (e : State d),
      terminalReadout ω (infiniteKept cut) (reverseState key) = some (n,e)
  · obtain ⟨n,e,he⟩ := h
    calc
      _ ≤ ({physicalBond key,physicalBond e} : Finset (PhysicalBond d)).card := by
        apply Finset.card_le_card
        intro c hc
        obtain ⟨_,a,t,m,hac,hat,hk⟩ := Finset.mem_filter.mp hc
        by_cases hlt : rank a < rank t
        · have ha : a = key := by simpa [outgoingBitKey,hlt] using hk
          simp [← hac,ha]
        · have ht : t = key := by simpa [outgoingBitKey,hlt] using hk
          have hr := reverse_readout hat
          rw [ht,reverseState_reverseState,he] at hr
          have ha : e = a := congrArg Prod.snd (Option.some.inj hr)
          simp [← hac,← ha]
      _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  · calc
      _ ≤ ({physicalBond key} : Finset (PhysicalBond d)).card := by
        apply Finset.card_le_card
        intro c hc
        obtain ⟨_,a,t,m,hac,hat,hk⟩ := Finset.mem_filter.mp hc
        by_cases hlt : rank a < rank t
        · have ha : a = key := by simpa [outgoingBitKey,hlt] using hk
          simp [← hac,ha]
        · have ht : t = key := by simpa [outgoingBitKey,hlt] using hk
          have hr := reverse_readout hat
          rw [ht,reverseState_reverseState] at hr
          exact (h ⟨m,a,hr⟩).elim
      _ ≤ 2 := by simp

/-- A cut with two finite readouts depends only on the two named bits
of those readouts. -/
theorem cutUsesTerminalBit_eq_two_keys (ω : Environment d) (cut : PhysicalBond d → Bool)
    (rank : State d → ℕ) {a c e : State d} {n m : ℕ}
    (hc : terminalReadout ω (infiniteKept cut) a = some (n,c))
    (he : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,e))
    (key : State d) :
    cutUsesTerminalBit ω cut rank key (physicalBond a) ↔
      key = outgoingBitKey rank (reverseState a) c ∨ key = outgoingBitKey rank a e := by
  constructor
  · rintro ⟨b,t,j,hb,ht,hk⟩
    rcases physicalBond_eq_iff.mp hb.symm with h | h
    · subst b
      have hte : t = e := congrArg Prod.snd (Option.some.inj (ht.symm.trans he))
      exact Or.inr (hte ▸ hk.symm)
    · subst b
      rw [reverseState_reverseState] at ht
      have htc : t = c := congrArg Prod.snd (Option.some.inj (ht.symm.trans hc))
      exact Or.inl (htc ▸ hk.symm)
  · rintro (h | h)
    · exact ⟨reverseState a,c,n,physicalBond_reverseState a,
        by rwa [reverseState_reverseState],h.symm⟩
    · exact ⟨a,e,m,rfl,he,h.symm⟩

/-- Consequently each cut's two-piece sign test has at most four
possibly dependent cut tests in any candidate window, including itself. -/
theorem cutUsesTerminalBit_dependency_card_le_four
    (ω : Environment d) (cut : PhysicalBond d → Bool) (rank : State d → ℕ)
    {a c e : State d} {n m : ℕ}
    (hc : terminalReadout ω (infiniteKept cut) a = some (n,c))
    (he : terminalReadout ω (infiniteKept cut) (reverseState a) = some (m,e))
    (W : Finset (PhysicalBond d)) :
    (W.filter fun b => ∃ key, cutUsesTerminalBit ω cut rank key (physicalBond a) ∧
      cutUsesTerminalBit ω cut rank key b).card ≤ 4 := by
  classical
  let l := outgoingBitKey rank (reverseState a) c
  let r := outgoingBitKey rank a e
  let A := W.filter (cutUsesTerminalBit ω cut rank l)
  let B := W.filter (cutUsesTerminalBit ω cut rank r)
  calc
    _ ≤ (A ∪ B).card := by
      apply Finset.card_le_card
      intro b hb
      obtain ⟨hw,key,hkey,hb⟩ := Finset.mem_filter.mp hb
      rcases (cutUsesTerminalBit_eq_two_keys ω cut rank hc he key).mp hkey with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa only [l,← h] using hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,by simpa only [r,← h] using hb⟩)
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ 4 := add_le_add (cutUsesTerminalBit_card_le_two ω cut rank l W)
      (cutUsesTerminalBit_card_le_two ω cut rank r W)

end LorentzMirror.Homogenization
