import LorentzMirror.Homogenization.PhysicalWalkChart
import LorentzMirror.Moments.FiniteWalkSampling

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {A E U : Type*}

/-- Apply a row-dependent coin rule to an independent coin tape,
advancing the state using each selected label. -/
def readCoinTape (step : A → E → A) (choose : A → U → E) :
    (n : ℕ) → A → ChoiceTape U n → ChoiceTape E n
  | 0, _, _ => PUnit.unit
  | n + 1, a, z =>
    (choose a z.1, readCoinTape step choose n (step a (choose a z.1)) z.2)

private noncomputable def readCoinTape_fibre_succ (step : A → E → A)
    (choose : A → U → E) (n : ℕ) (a : A) (e : E) (z : ChoiceTape E n) :
    {u : ChoiceTape U (n + 1) // readCoinTape step choose (n + 1) a u = (e,z)} ≃
      {u : U // choose a u = e} ×
        {u : ChoiceTape U n // readCoinTape step choose n (step a e) u = z} := by
  let forward (u : {u : ChoiceTape U (n + 1) // readCoinTape step choose (n + 1) a u = (e,z)}) :
      {u : U // choose a u = e} ×
        {u : ChoiceTape U n // readCoinTape step choose n (step a e) u = z} := by
    have h₁ := congrArg Prod.fst u.property
    have h₂ := congrArg Prod.snd u.property
    change choose a u.val.1 = e at h₁
    change readCoinTape step choose n (step a (choose a u.val.1)) u.val.2 = z at h₂
    rw [h₁] at h₂
    exact (⟨u.val.1,h₁⟩,⟨u.val.2,h₂⟩)
  let backward (u : {u : U // choose a u = e} ×
        {u : ChoiceTape U n // readCoinTape step choose n (step a e) u = z}) :
      {u : ChoiceTape U (n + 1) // readCoinTape step choose (n + 1) a u = (e,z)} := by
    refine ⟨(u.1.val,u.2.val),?_⟩
    change (choose a u.1.val,readCoinTape step choose n (step a (choose a u.1.val)) u.2.val) = (e,z)
    rw [u.1.property, u.2.property]
  exact ⟨forward,backward,fun u => Subtype.ext (Prod.eta _),
    fun u => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- Uniform common tapes reproduce the exact finite outgoing tape law
whenever each row's one-coin probabilities were identified. The result
includes cemetery rows and preserves the full sequence of labels. -/
theorem readCoinTape_probability [Fintype U]
    (step : A → E → A) (choose : A → U → E) (p : A → E → ℝ)
    (hp : ∀ a e, (Nat.card {u : U // choose a u = e} : ℝ) / Fintype.card U = p a e)
    (n : ℕ) (a : A) (z : ChoiceTape E n) :
    (Nat.card {u : ChoiceTape U n // readCoinTape step choose n a u = z} : ℝ) /
      Fintype.card (ChoiceTape U n) = ChoiceTape.weight step p n a z := by
  induction n generalizing a with
  | zero =>
    have hz : z = PUnit.unit := by cases z; rfl
    subst z
    have he : {u : ChoiceTape U 0 // readCoinTape step choose 0 a u = PUnit.unit} ≃ PUnit :=
      ⟨fun u => u.val,fun u => ⟨u,rfl⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr he]
    change (Nat.card (PUnit) : ℝ) / Fintype.card (PUnit) = 1
    simp
  | succ n ih =>
    obtain ⟨e,z⟩ := z
    rw [Nat.card_congr (readCoinTape_fibre_succ step choose n a e z), Nat.card_prod]
    have hc : Fintype.card (ChoiceTape U (n + 1)) =
        Fintype.card U * Fintype.card (ChoiceTape U n) :=
      Fintype.card_prod _ _
    rw [hc, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hp, ih]
    rfl


/-- Every finite tape observable has the same uniform coin expectation
as under the state-dependent labelled walk weights. -/
theorem readCoinTape_expectation [Fintype U] [Fintype E]
    (step : A → E → A) (choose : A → U → E) (p : A → E → ℝ)
    (hp : ∀ a e, (Nat.card {u : U // choose a u = e} : ℝ) / Fintype.card U = p a e)
    (n : ℕ) (a : A) (test : ChoiceTape E n → ℝ) :
    (∑ u : ChoiceTape U n, test (readCoinTape step choose n a u)) /
        Fintype.card (ChoiceTape U n) =
      ∑ z, ChoiceTape.weight step p n a z * test z := by
  rw [← Fintype.sum_fiberwise (readCoinTape step choose n a)
    (fun u => test (readCoinTape step choose n a u)), Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h (u : {u : ChoiceTape U n // readCoinTape step choose n a u = z}) :
      test (readCoinTape step choose n a u.val) = test z := congrArg test u.property
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_right_comm, ← Nat.card_eq_fintype_card,
    readCoinTape_probability step choose p hp]

section Physical

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

private theorem mem_of_selectPhysicalPort {S : Finset (Port d)} {u : PortCoin d} {p : Port d}
    (h : selectPhysicalPort S u = some p) : p ∈ S := by
  unfold selectPhysicalPort at h
  split at h
  · rw [← Option.some.inj h, ← mem_orderedPhysicalPorts]
    exact List.get_mem _ _
  · contradiction

private theorem selectPhysicalPort_ne_none (S : Finset (Port d)) (h : S.Nonempty) (u : PortCoin d) :
    selectPhysicalPort S u ≠ none := by
  unfold selectPhysicalPort
  rw [dite_eq_left (Finset.card_pos.mpr h)]
  exact fun he => by cases he

/-- Use the common physical port order and return the actual labelled
outgoing arrow, or the absorbing choice after a terminal. -/
noncomputable def physicalArrowCoin (x : Option (V.Interior ω core)) (u : PortCoin d) :
    Option (V.Arrow ω core O) :=
  x.bind fun y => (selectPhysicalPort (physicalOutgoingPorts V ω core O y.val.val) u).bind fun p =>
    if h : ∃ e : V.Arrow ω core O, physicalArrowName V ω core O e = .inl (y.val.val,p)
    then some (Classical.choose h) else none

private theorem physicalArrowCoin_some (x : V.Interior ω core)
    (e : V.Arrow ω core O) (p : Port d) (u : PortCoin d)
    (h : physicalArrowName V ω core O e = .inl (x.val.val,p)) :
    physicalArrowCoin V ω core O (some x) u = some e ↔
      selectPhysicalPort (physicalOutgoingPorts V ω core O x.val.val) u = some p := by
  unfold physicalArrowCoin
  cases hp : selectPhysicalPort (physicalOutgoingPorts V ω core O x.val.val) u with
  | none => simp [hp]
  | some q =>
    have hq := (mem_physicalOutgoingPorts_iff V ω core O x.val.val q).mp (mem_of_selectPhysicalPort hp)
    simp only [Option.bind_some, hp, dite_eq_left hq, Option.some.injEq]
    constructor
    · intro he
      exact congrArg Prod.snd (Sum.inl.inj ((Classical.choose_spec hq).symm.trans (he ▸ h)))
    · rintro rfl
      exact physicalArrowName_injective V ω core O ((Classical.choose_spec hq).trans h.symm)

private theorem physicalArrowCoin_some_tail (x : V.Interior ω core) (e : V.Arrow ω core O)
    (u : PortCoin d) (h : physicalArrowCoin V ω core O (some x) u = some e) :
    (V.directed ω core O).tail e = .inl x := by
  unfold physicalArrowCoin at h
  cases hp : selectPhysicalPort (physicalOutgoingPorts V ω core O x.val.val) u with
  | none => simp [hp] at h
  | some p =>
    have hex := (mem_physicalOutgoingPorts_iff V ω core O _ _).mp (mem_of_selectPhysicalPort hp)
    simp only [Option.bind_some, hp, dite_eq_left hex, Option.some.injEq] at h
    exact (physicalArrowName_tail_site V ω core O e x).mpr
      ⟨p,h ▸ Classical.choose_spec hex⟩

/-- A live chart step driven by the tape coin reads the actual opposite
dart of the same selected physical arrow. -/
theorem physicalArrowCoin_nextHead (x : V.Interior ω core) (q : Port d)
    (u : PortCoin d) (e : V.Arrow ω core O)
    (h : physicalArrowCoin V ω core O (some x) u = some e) :
    (physicalPortWalkChart V ω core O).nextHead (.inl (x.val.val,q)) u =
      physicalArrowEnd V ω core O e := by
  obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω core O e x).mp
    (physicalArrowCoin_some_tail V ω core O x e u h)
  have hselect := (physicalArrowCoin_some V ω core O x e p u hp).mp h
  change (match selectPhysicalPort (physicalOutgoingPorts V ω core O x.val.val) u with
    | none => (Sum.inl (x.val.val,q) : PhysicalDart d)
    | some p => (physicalPortWalkChart V ω core O).jumpEnd (x.val.val,p)) = _
  rw [hselect]
  exact physicalPortWalkChart_jumpEnd V ω core O e _ hp

theorem physicalArrowCoin_live (hs : (V.directed ω core O).ReachesSink)
    (x : V.Interior ω core) (u : PortCoin d) :
    physicalArrowCoin V ω core O (some x) u ≠ none := by
  have hx : (physicalOutgoingPorts V ω core O x.val.val).Nonempty := by
    obtain ⟨t, ht⟩ := hs x
    rcases ht.cases_head with h | ⟨v,⟨e,he,_⟩,_⟩
    · cases h
    · obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω core O e x).mp he
      exact ⟨p,(mem_physicalOutgoingPorts_iff V ω core O _ _).mpr ⟨e,hp⟩⟩
  unfold physicalArrowCoin
  cases he : selectPhysicalPort (physicalOutgoingPorts V ω core O x.val.val) u with
  | none => exact False.elim (selectPhysicalPort_ne_none _ hx _ he)
  | some p =>
    have hex := (mem_physicalOutgoingPorts_iff V ω core O _ _).mp (mem_of_selectPhysicalPort he)
    simp only [Option.bind_some, he, dite_eq_left hex]
    exact fun he => by cases he

/-- A single common coin has the exact outgoing-arrow distribution on
the physical graph, including the absorbing choice. -/
theorem physicalArrowCoin_probability (hs : (V.directed ω core O).ReachesSink)
    (a : Option (V.Interior ω core)) (b : Option (V.Arrow ω core O)) :
    (Nat.card {u : PortCoin d // physicalArrowCoin V ω core O a u = b} : ℝ) /
      Fintype.card (PortCoin d) = (V.directed ω core O).outgoingChoiceWeight a b := by
  let G := V.directed ω core O
  cases a with
  | none =>
    cases b with
    | none =>
      have he : {u : PortCoin d // physicalArrowCoin V ω core O none u = none} ≃ PortCoin d :=
        ⟨Subtype.val,fun u => ⟨u,rfl⟩,fun _ => rfl,fun _ => rfl⟩
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, div_self]
      · rfl
      · simp [Nat.factorial_ne_zero]
    | some e =>
      have : IsEmpty {u : PortCoin d // physicalArrowCoin V ω core O none u = some e} :=
        ⟨fun u => by have h := u.property; cases h⟩
      simp [DirectedNetwork.outgoingChoiceWeight, Nat.card_eq_fintype_card]
  | some a =>
    cases b with
    | none =>
      have : IsEmpty {u : PortCoin d // physicalArrowCoin V ω core O (some a) u = none} :=
        ⟨fun u => physicalArrowCoin_live V ω core O hs a u.val u.property⟩
      simp [DirectedNetwork.outgoingChoiceWeight, Nat.card_eq_fintype_card]
    | some e =>
      by_cases he : G.tail e = .inl a
      · obtain ⟨p,hp⟩ := (physicalArrowName_tail_site V ω core O e a).mp he
        have hSet : {u : PortCoin d | physicalArrowCoin V ω core O (some a) u = some e} =
            {u : PortCoin d | selectPhysicalPort (physicalOutgoingPorts V ω core O a.val.val) u = some p} :=
          Set.ext fun u => physicalArrowCoin_some V ω core O a e p u hp
        change (Nat.card ↥{u : PortCoin d | physicalArrowCoin V ω core O (some a) u = some e} : ℝ) / _ = _
        rw [hSet, Fintype.card_fin]
        exact physicalPortCoin_choice_weight V ω core O a e p hp
      · have : IsEmpty {u : PortCoin d // physicalArrowCoin V ω core O (some a) u = some e} :=
          ⟨fun u => he (physicalArrowCoin_some_tail V ω core O a e u.val u.property)⟩
        change (Nat.card {u : PortCoin d // physicalArrowCoin V ω core O (some a) u = some e} : ℝ) / _ =
          G.outgoingChoiceWeight (some a) (some e)
        simp [DirectedNetwork.outgoingChoiceWeight, he, Nat.card_eq_fintype_card]

/-- The finite physical common-coin tape has exactly the outgoing walk's
weight, retaining every labelled arrow and terminal absorption. -/
theorem physicalArrowCoin_tape_probability (hs : (V.directed ω core O).ReachesSink)
    (n : ℕ) (x : Option (V.Interior ω core)) (z : ChoiceTape (Option (V.Arrow ω core O)) n) :
    let G := V.directed ω core O
    (Nat.card {u : ChoiceTape (PortCoin d) n //
      readCoinTape G.outgoingStep (physicalArrowCoin V ω core O) n x u = z} : ℝ) /
      Fintype.card (ChoiceTape (PortCoin d) n) =
      ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n x z := by
  exact readCoinTape_probability _ _ _ (physicalArrowCoin_probability V ω core O hs) n x z

end Physical

end LorentzMirror.Homogenization
