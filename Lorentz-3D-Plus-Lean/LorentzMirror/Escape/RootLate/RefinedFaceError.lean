import LorentzMirror.Escape.RootLate.RefinedProjectedMeans

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : ArrowGraph V E) {R : G.Reports} {contacts : Finset E}
    (hR : Nonempty (G.ReportCompletions R))

local notation "C" => G.contactCompression R contacts hR

/-- The energy of the actual selected leg at each distinct midpoint.
Choosing which side of a face supplies a mark costs at most two,
because any refined edge has only one head and one tail. -/
theorem faceLeg_energy_charge {I : Type*} [Fintype I]
    (face : I ↪ ↥contacts) (before : I → Bool) (u : (V ⊕ E) → ℝ) :
    let edge i := if before i then ContactCompression.arrive hR (face i)
      else ContactCompression.depart hR (face i)
    (∑ i, (grounded u ((C).graph.tail (edge i)) - grounded u ((C).graph.head (edge i)))^2)
      ≤ 2 * (C).graph.edgeEnergy u := by
  intro edge
  have hn : Function.Injective (fun i => (edge i,before i)) := by
    intro i j h
    have hb : before i = before j := congrArg Prod.snd h
    have he : edge i = edge j := congrArg Prod.fst h
    cases hflag : before j with
    | false =>
      have hh : ContactCompression.depart hR (face i) = ContactCompression.depart hR (face j) := by
        simpa only [edge,hb,hflag,Bool.false_eq_true,ite_false] using he
      have hc := congrArg (C).graph.tail hh
      rw [ContactCompression.depart_tail,ContactCompression.depart_tail] at hc
      exact face.injective (Subtype.ext (Sum.inr.inj (Option.some.inj hc)))
    | true =>
      have hh : ContactCompression.arrive hR (face i) = ContactCompression.arrive hR (face j) := by
        simpa only [edge,hb,hflag,ite_true] using he
      have hc := congrArg (C).graph.head hh
      rw [ContactCompression.arrive_head,ContactCompression.arrive_head] at hc
      exact face.injective (Subtype.ext (Sum.inr.inj (Option.some.inj hc)))
  norm_num [Fintype.card_bool] at *
  have h := (C).graph.edgeEnergy_charge_slots edge before hn u
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using h

end LorentzMirror.Retention.ArrowGraph

namespace LorentzMirror.Escape.RootLate

open scoped Classical BigOperators

/-- Average the physical midpoint errors by their actual complete
port counts. The energy from the face legs and the mark-to-mean
comparison is each charged only once across all cells. -/
theorem normalized_face_error_of_legs {X : Type*} [Fintype X]
    {I : X → Type*} [∀ x, Fintype (I x)]
    (face mark : ∀ x, I x → ℝ) (mean : X → ℝ)
    (K A E : ℝ) (hK : 0 < K)
    (hports : ∀ x, K ≤ (Fintype.card (I x) : ℝ))
    (hleg : (∑ x, ∑ i, (face x i-mark x i)^2) ≤ 2*E)
    (hlocal : (∑ x, ∑ i, (mark x i-mean x)^2) ≤ A*E) :
    let faceMean x := (∑ i, face x i)/(Fintype.card (I x) : ℝ)
    (∑ x, (faceMean x - mean x)^2) ≤ ((4+2*A)/K)*E := by
  intro faceMean
  have hp (x : X) : (faceMean x-mean x)^2 ≤ (∑ i, (face x i-mean x)^2)/K := by
    let N := (Fintype.card (I x) : ℝ)
    have hN : 0 < N := hK.trans_le (hports x)
    have ht : faceMean x-mean x = (∑ i, (face x i-mean x))/N := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (∑ i, face x i)/N-mean x = ((∑ i, face x i)-N*mean x)/N
      rw [sub_div,mul_comm N, mul_div_cancel_right₀ _ hN.ne']
    rw [ht]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I x))
      (fun _ => (1:ℝ)) (fun i => face x i-mean x)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
    calc
      _ ≤ (∑ i, (face x i-mean x)^2)/N := by
        rw [div_pow]
        apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
        convert hcs using 1
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hK (hports x)
  have hsum (x : X) :
      (∑ i, (face x i-mean x)^2) ≤ 2*(∑ i, (face x i-mark x i)^2) +
        2*(∑ i, (mark x i-mean x)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith only [sq_nonneg (face x i-2*mark x i+mean x)]
  calc
    _ ≤ ∑ x, (∑ i, (face x i-mean x)^2)/K := Finset.sum_le_sum (fun x _ => hp x)
    _ = (∑ x, ∑ i, (face x i-mean x)^2)/K := (Finset.sum_div ..).symm
    _ ≤ ((4+2*A)/K)*E := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hK.le
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => hsum x)
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
      nlinarith only [h,hleg,hlocal]

end LorentzMirror.Escape.RootLate
