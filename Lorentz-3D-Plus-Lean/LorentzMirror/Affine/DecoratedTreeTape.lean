import LorentzMirror.Affine.IdealDecoratedTree
import LorentzMirror.Affine.JointStagePairLaw

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine

/-- A vertex slot records the entire route from the root. An edge slot
also records the outgoing port at its source, including at the last level. -/
def DecoratedSeedSlot (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ (Port d × DecoratedSeedSlot d n)

def DecoratedWaitSlot (d : ℕ) : ℕ → Type
  | 0 => Port d
  | n+1 => Port d ⊕ (Port d × DecoratedWaitSlot d n)

instance decoratedSeedSlotFintype (d : ℕ) : (n : ℕ) → Fintype (DecoratedSeedSlot d n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := decoratedSeedSlotFintype d n
    exact inferInstanceAs (Fintype (Unit ⊕ (Port d × DecoratedSeedSlot d n)))
termination_by structural n => n

instance decoratedWaitSlotFintype (d : ℕ) : (n : ℕ) → Fintype (DecoratedWaitSlot d n)
  | 0 => inferInstanceAs (Fintype (Port d))
  | n+1 => by
    letI := decoratedWaitSlotFintype d n
    exact inferInstanceAs (Fintype (Port d ⊕ (Port d × DecoratedWaitSlot d n)))
termination_by structural n => n

abbrev DecoratedTape (d n : ℕ) :=
  (DecoratedSeedSlot d n → PortSeed d) × (DecoratedWaitSlot d n → ℕ)

noncomputable def decoratedTapeLaw (d : ℕ) (p : I) (n : ℕ) : Measure (DecoratedTape d n) :=
  (Measure.pi (fun _ => portSeedLaw d)).prod (Measure.pi (fun _ => geometricMeasure p))

/-- Decode all slots simultaneously, leaving no padded or incoming
branch with a reused descendant. -/
def decodeDecoratedTape {d : ℕ} : (n : ℕ) → DecoratedTape d n → IdealDecoratedTree d n
  | 0, z => (z.1 (), z.2)
  | n+1, z =>
    ((z.1 (.inl ()), fun v => z.2 (.inl v)),
      fun v => decodeDecoratedTape n (fun a => z.1 (.inr (v,a)), fun a => z.2 (.inr (v,a))))

def encodeDecoratedTape {d : ℕ} : (n : ℕ) → IdealDecoratedTree d n → DecoratedTape d n
  | 0, z => (fun _ => z.1, z.2)
  | n+1, z =>
    (Sum.elim (fun _ => z.1.1) (fun (v,a) => (encodeDecoratedTape n (z.2 v)).1 a),
     Sum.elim z.1.2 (fun (v,a) => (encodeDecoratedTape n (z.2 v)).2 a))

theorem encode_decodeDecoratedTape {d : ℕ} (n : ℕ) (z : DecoratedTape d n) :
    encodeDecoratedTape n (decodeDecoratedTape n z) = z := by
  induction n with
  | zero => exact Prod.ext (funext fun u => by cases u; rfl) rfl
  | succ n ih =>
    apply Prod.ext
    · funext a
      rcases a with u | ⟨v,a⟩
      · cases u; rfl
      · exact congrFun (congrArg Prod.fst (ih _)) a
    · funext a
      rcases a with v | ⟨v,a⟩
      · rfl
      · exact congrFun (congrArg Prod.snd (ih _)) a

theorem decode_encodeDecoratedTape {d : ℕ} (n : ℕ) (z : IdealDecoratedTree d n) :
    decodeDecoratedTape n (encodeDecoratedTape n z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext rfl (funext fun v => ih (z.2 v))

private theorem product_atom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (z : X × Y) :
    (μ.prod ν) {z} = μ {z.1} * ν {z.2} := by
  rcases z with ⟨x,y⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

set_option backward.isDefEq.respectTransparency false in
private theorem decoratedTape_atom {d : ℕ} (p : I) (n : ℕ) (z : IdealDecoratedTree d n) :
    decoratedTapeLaw d p n {encodeDecoratedTape n z} = idealDecoratedLaw d p n {z} := by
  have : IsProbabilityMeasure (portSeedLaw d) := by unfold portSeedLaw; infer_instance
  induction n with
  | zero =>
    change PortSeed d × (Port d → ℕ) at z
    rcases z with ⟨s,w⟩
    change (Measure.pi (fun _ : Unit => portSeedLaw d)).prod
        (Measure.pi (fun _ : Port d => geometricMeasure p)) {(fun _ => s,w)} =
      ((portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) {(s,w)}
    rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod, Measure.pi_singleton, Fintype.prod_unique]
  | succ n ih =>
    change (PortSeed d × (Port d → ℕ)) × (Port d → IdealDecoratedTree d n) at z
    rcases z with ⟨⟨s,w⟩,f⟩
    change decoratedTapeLaw d p (n+1) {encodeDecoratedTape (n+1) ((s,w),f)} =
      ((idealForwardLaw d p 0).prod (Measure.pi fun _ : Port d => idealDecoratedLaw d p n)) {((s,w),f)}
    unfold idealForwardLaw
    rw [← Set.singleton_prod_singleton (a := (s,w)) (b := f), Measure.prod_prod, Measure.pi_singleton]
    change _ = ((portSeedLaw d).prod (Measure.pi fun _ : Port d => geometricMeasure p)) {(s,w)} * _
    rw [← Set.singleton_prod_singleton (a := s) (b := w), Measure.prod_prod, Measure.pi_singleton]
    simp_rw [← ih]
    change _ = (_ * _) * ∏ v : Port d, decoratedTapeLaw d p n {encodeDecoratedTape n (f v)}
    unfold decoratedTapeLaw
    simp only [product_atom, Measure.pi_singleton]
    change ((∏ a : Unit ⊕ (Port d × DecoratedSeedSlot d n), _) *
      (∏ a : Port d ⊕ (Port d × DecoratedWaitSlot d n), _)) = _
    simp only [Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [encodeDecoratedTape, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, Finset.prod_mul_distrib]
    ac_rfl

/-- Independent seed and wait coordinates decode to the existing full
decorated-tree law, including every branch that a score discards. -/
theorem decodeDecoratedTape_measurePreserving {d : ℕ} (p : I) (n : ℕ) :
    MeasurePreserving (decodeDecoratedTape (d := d) n) (decoratedTapeLaw d p n) (idealDecoratedLaw d p n) := by
  have hm : Measurable (decodeDecoratedTape (d := d) n) := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun z => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton z)]
  have he : decodeDecoratedTape n ⁻¹' {z} = {encodeDecoratedTape n z} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, encode_decodeDecoratedTape]
    · rintro rfl
      exact decode_encodeDecoratedTape n z
  rw [he, decoratedTape_atom]

end LorentzMirror.Affine
