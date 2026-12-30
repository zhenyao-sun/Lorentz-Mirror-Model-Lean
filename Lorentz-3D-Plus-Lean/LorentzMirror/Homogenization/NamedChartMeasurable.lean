import LorentzMirror.Homogenization.RootedExitCylinder

open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

local instance : MeasurableSpace (PhysicalDart d) := ⊤
local instance : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩

/-- The physical route's crossing is measurable in the cut field and
the incoming named dart. -/
theorem measurable_namedCross {cut : Ω → PhysicalBond d → Bool} (hc : Measurable cut)
    {a : Ω → PhysicalDart d} (ha : Measurable a) :
    Measurable (fun z => namedCross (cut z) (a z)) := by
  have h : Measurable (fun z : Ω × PhysicalDart d => namedCross (cut z.1) z.2) := by
    apply measurable_from_prod_countable_left
    intro e
    cases e with
    | inr u => exact measurable_const
    | inl u =>
      exact measurable_const.ite
        (((measurable_pi_apply (physicalBond u)).comp hc) (measurableSet_singleton true))
          measurable_const
  exact h.comp (measurable_id.prodMk ha)

/-- The physical turn needs only the matching at the current site and
measurable membership of that site in the retained core. -/
theorem measurable_namedTurn {ω : Ω → Environment d} (hω : Measurable ω)
    {K : Ω → Set (Site d)} (hK : ∀ x, MeasurableSet {z | x ∈ K z})
    {a : Ω → PhysicalDart d} (ha : Measurable a) :
    Measurable (fun z => namedTurn (ω z) (K z) (a z)) := by
  have h : Measurable (fun z : Ω × PhysicalDart d => namedTurn (ω z.1) (K z.1) z.2) := by
    apply measurable_from_prod_countable_left
    intro e
    cases e with
    | inr u => exact measurable_const
    | inl u =>
      have hm : Measurable (fun z => (ω z u.1) u.2) :=
        (measurable_of_countable (fun m : Matching d => m u.2)).comp
          ((measurable_pi_apply u.1).comp hω)
      exact measurable_const.ite (hK u.1)
        ((measurable_of_countable (fun p : Port d => (Sum.inl (u.1,p) : PhysicalDart d))).comp hm)
  exact h.comp (measurable_id.prodMk ha)

theorem measurable_namedIterate {ω : Ω → Environment d} (hω : Measurable ω)
    {cut : Ω → PhysicalBond d → Bool} (hc : Measurable cut)
    {K : Ω → Set (Site d)} (hK : ∀ x, MeasurableSet {z | x ∈ K z})
    {a : Ω → PhysicalDart d} (ha : Measurable a) (n : ℕ) :
    Measurable (fun z => (namedStep (ω z) (cut z) (K z))^[n] (a z)) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact measurable_namedTurn hω hK (measurable_namedCross hc ih)

local instance : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance : MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- Readout of the actual first-return arrow is jointly measurable in
the marked field, cut flags, core membership and named initial dart. -/
theorem measurable_namedReturn {ω : Ω → Environment d} (hω : Measurable ω)
    {cut : Ω → PhysicalBond d → Bool} (hc : Measurable cut)
    {K : Ω → Set (Site d)} (hK : ∀ x, MeasurableSet {z | x ∈ K z})
    {a : Ω → PhysicalDart d} (ha : Measurable a) :
    Measurable (fun z => namedReturn (ω z) (cut z) (K z) (a z)) := by
  let q (n : ℕ) (z : Ω) := (namedStep (ω z) (cut z) (K z))^[n] (a z)
  let Stop (n : ℕ) := {z : Ω | namedTurn (ω z) (K z) (q n z) = q n z}
  have hq (n : ℕ) : Measurable (q n) := measurable_namedIterate hω hc hK ha n
  have hstop (n : ℕ) : MeasurableSet (Stop n) :=
    measurableSet_eq_fun (measurable_namedTurn hω hK (hq n)) (hq n)
  have hs (z : Ω) (n : ℕ) (b : PhysicalDart d) :
      namedReturn (ω z) (cut z) (K z) (a z) = some (n,b) ↔
        0 < n ∧ z ∈ Stop n ∧ (∀ k, 0 < k → k < n → z ∉ Stop k) ∧ q n z = b := by
    constructor
    · intro h
      unfold namedReturn at h
      split at h
      · rename_i he
        obtain ⟨hn,hb⟩ := Prod.mk.inj (Option.some.inj h)
        subst n
        exact ⟨(Nat.find_spec he).1,(Nat.find_spec he).2,
          fun k hk hkn hsk => Nat.find_min he hkn ⟨hk,hsk⟩,hb⟩
      · contradiction
    · rintro ⟨hn,hStop,hPrev,rfl⟩
      exact namedReturn_eq_of_witness (ω z) (cut z) (K z) (a z) n hn hStop hPrev
  have hm (n : ℕ) (b : PhysicalDart d) :
      MeasurableSet {z : Ω | namedReturn (ω z) (cut z) (K z) (a z) = some (n,b)} := by
    have he : {z : Ω | namedReturn (ω z) (cut z) (K z) (a z) = some (n,b)} =
        {z : Ω | 0 < n} ∩ Stop n ∩ (⋂ k : ℕ, ⋂ _ : 0 < k, ⋂ _ : k < n, (Stop k)ᶜ) ∩
          {z | q n z = b} := by
      ext z
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff,hs]
      tauto
    rw [he]
    have hn : MeasurableSet {z : Ω | 0 < n} := by
      by_cases h : 0 < n <;> simp [h]
    exact (((hn.inter (hstop n))).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (hstop k).compl)).inter (hq n (measurableSet_singleton b))
  apply measurable_to_countable'
  rintro (_ | ⟨n,b⟩)
  · have he : {z : Ω | namedReturn (ω z) (cut z) (K z) (a z) = none} =
        (⋃ n : ℕ, ⋃ b : PhysicalDart d,
          {z | namedReturn (ω z) (cut z) (K z) (a z) = some (n,b)})ᶜ := by
      ext z
      cases h : namedReturn (ω z) (cut z) (K z) (a z) with
      | none => simp [h]
      | some b =>
        obtain ⟨n,b⟩ := b
        simp only [mem_ofPred_eq,h,reduceCtorEq,mem_compl_iff,mem_iUnion, false_iff, not_not]
        exact ⟨n,b,rfl⟩
    change MeasurableSet {z : Ω | namedReturn (ω z) (cut z) (K z) (a z) = none}
    rw [he]
    exact (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun b => hm n b).compl
  · exact hm n b

end LorentzMirror.Homogenization
