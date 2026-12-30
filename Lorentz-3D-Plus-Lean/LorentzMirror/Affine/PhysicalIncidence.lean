import LorentzMirror.Affine.ProjectedResidual

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

/-- Both oriented incidence lists together use at most the actual
(2d) ports at each core site. Reversing incoming arrows keeps the
domain disjoint, including a loop's two incidences. -/
theorem totalDegree_le_ports (x : V.Interior ω core) :
    (V.directed ω core O).outDegree x + (V.directed ω core O).inDegree x ≤ (2*d : ℕ) := by
  let G := V.directed ω core O
  let Out := {e : V.Arrow ω core O // G.tail e = .inl x}
  let In := {e : V.Arrow ω core O // G.head e = .inl x}
  letI : DecidablePred (fun e : V.Arrow ω core O => G.tail e = .inl x) := Classical.decPred _
  letI : DecidablePred (fun e : V.Arrow ω core O => G.head e = .inl x) := Classical.decPred _
  let e (i : Out ⊕ In) : V.Jump ω core :=
    Sum.elim (fun a : Out => a.val.val) (fun a : In => V.reverseJump ω core a.val.val) i
  have he : Function.Injective e := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
      | inr b =>
        have hf := a.val.property
        change a.val.val = V.reverseJump ω core b.val.val at h
        rw [h,O.reverse_forward,b.val.property] at hf
        contradiction
    | inr a =>
      cases b with
      | inl b =>
        have hf := b.val.property
        change V.reverseJump ω core a.val.val = b.val.val at h
        rw [← h,O.reverse_forward,a.val.property] at hf
        contradiction
      | inr b =>
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext
          ((Function.Involutive.injective (V.reverseJump_reverseJump ω core)) h)))
  have htail (i : Out ⊕ In) : V.activeTail ω core (e i) = .inl x := by
    cases i with
    | inl a => exact a.property
    | inr b => exact b.property
  have hport (i : Out ⊕ In) : ∃ y : V.PortAt, (e i).val.val = .inl y ∧ y.1 = x.val := by
    have ht := htail i
    cases h : (e i).val.val with
    | inl y =>
      have hs : V.tail ω core (e i) = .inl y.1 := congrArg V.endpoint h
      unfold Moments.CutVolume.activeTail at ht
      split at ht
      · rename_i z hz
        rw [hs] at hz
        have hzx : z = x.val := congrArg Subtype.val (Sum.inl.inj ht)
        exact ⟨y,rfl,(Sum.inl.inj hz).trans hzx⟩
      · contradiction
    | inr t =>
      exfalso
      rw [V.terminalJump_unique ω core t (e i) h,V.activeTail_terminalJump] at ht
      contradiction
  choose y hy hs using hport
  have hj : Function.Injective (fun i : Out ⊕ In => (y i).2) := by
    intro i j h
    apply he
    exact Subtype.ext (Subtype.ext ((hy i).trans ((congrArg Sum.inl
      (Prod.ext ((hs i).trans (hs j).symm) h)).trans (hy j).symm)))
  have hcard := Fintype.card_le_of_injective _ hj
  have hp : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
  rw [Fintype.card_sum,hp] at hcard
  change G.outDegree x + G.inDegree x ≤ _
  have hout : G.outDegree x = (Fintype.card Out : ℝ) := by
    rw [outDegree,outFlux,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : G.tail e = .inl x <;> simp [h]
  have hin : G.inDegree x = (Fintype.card In : ℝ) := by
    rw [inDegree,inFlux,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : G.head e = .inl x <;> simp [h]
  rw [hout,hin]
  exact_mod_cast hcard

end LorentzMirror.Affine.CutVolume
