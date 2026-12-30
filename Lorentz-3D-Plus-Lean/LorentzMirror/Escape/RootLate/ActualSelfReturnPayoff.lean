import LorentzMirror.Escape.RootLate.FirstFaultEarlierCharge
import LorentzMirror.Escape.RootLate.FreshTurnTail

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d B : ℕ} {J : Type*}

private theorem prefix_terminal_mono {A : Type*} [Fintype A] (Q : List A → A → ℝ)
    (hQ : ∀ v a, 0 ≤ Q v a) {f g : List A → ℝ} (hfg : ∀ v, f v ≤ g v) (n : ℕ) (w : List A) :
    prefixPayoff Q f n w ≤ prefixPayoff Q g n w := by
  induction n generalizing w with
  | zero => exact hfg w
  | succ n ih =>
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) (hQ _ _)

theorem transverse_scatter_erase_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (u : Port d) :
    (∑ b ∈ Finset.univ.erase u.opposite, freshScatter p u b) ≤ p := by
  have h := Finset.sum_erase_add Finset.univ (freshScatter p u) (Finset.mem_univ u.opposite)
  have hstraight : freshScatter p u u.opposite = 1-freshTransverseProb d p := by
    simpa using freshScatter_forward_eq_flight p u.opposite u.opposite
  rw [freshScatter_row_sum,hstraight] at h
  linarith [freshTransverseProb_le hp.1 (Nat.zero_lt_of_lt u.1.isLt)]

set_option maxHeartbeats 500000 in
/-- The actual first return to the previous turn is paid at its earlier
fresh transverse departure. The marginal atom is propagated over the
full seed-vector sum, with no conditioning on future survival. -/
theorem weighted_actualSelfReturn_le (seeds : Finset J)
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep) (cap turnCap n : ℕ)
    (s : J → RootFlightTape (gridRegion low forward B)) (C : J → DepartureCylinder d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (atom : ℝ) (hatom : 0 ≤ atom) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let mass := fun x => ∑ j ∈ seeds, if (s j).arrival = x then (C j).mass p else 0
    (∀ x, mass x ≤ atom) →
    (∑ j ∈ seeds, (C j).mass p *
      prefixFirstFault (iidDeparture Subtype.val L (s j).arrival (C j) p)
        (livePreQuery low forward L cap turnCap (s j))
        (tapePhysicalFault low forward ω keep cap turnCap (s j) 3) n []) ≤
      n*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*atom*p := by
  intro L mass hm
  let S := shortSelfReturnArrivals (B := B) low forward ω keep
  let f := fun x : GridState (gridRegion low forward B) => if x ∈ S then p else 0
  have hf (j : J) :
      prefixFirstFault (iidDeparture Subtype.val L (s j).arrival (C j) p)
        (livePreQuery low forward L cap turnCap (s j))
        (tapePhysicalFault low forward ω keep cap turnCap (s j) 3) n [] ≤
      ∑ k ∈ Finset.range n, (freshPull L p)^[k] f (s j).arrival := by
    let x := (s j).arrival
    let Q := iidDeparture Subtype.val L x (C j) p
    let safe := livePreQuery low forward L cap turnCap (s j)
    let fault := tapePhysicalFault low forward ω keep cap turnCap (s j) 3
    let charge (w : List (Port d)) (b : Port d) :=
      ∃ y R, routedHistory Subtype.val L x (C j) w = some (y,R) ∧ y ∈ S ∧ b.1 ≠ y.2.1
    let seen (w : List (Port d)) := ∃ pre b post, w = pre++b::post ∧ charge pre b
    have hQ (w : List (Port d)) (b : Port d) := (routed_rows Subtype.val L x (C j) hp w).2.2.1 b
    have hr (w : List (Port d)) := (routed_rows Subtype.val L x (C j) hp w).2.2.2
    have hnew (w : List (Port d)) (b : Port d) (hn : ¬seen w) (hc : seen (w++[b])) : charge w b := by
      obtain ⟨pre,a,post,he,hc⟩ := hc
      cases post using List.reverseRecOn with
      | nil =>
        obtain ⟨rfl,hab⟩ := List.append_inj' he rfl
        exact (List.cons.inj hab).1.symm ▸ hc
      | append_singleton post c =>
        have he' : w++[b] = (pre++a::post)++[c] := by rw [he,List.append_assoc]; rfl
        exact (hn ⟨pre,a,post,List.append_inj_left' he' rfl,hc⟩).elim
    have hseen (w : List (Port d)) (b : Port d) (hc : fault w b) : seen (w++[b]) := by
      obtain ⟨t,ht,pre,a,post,u,next,he,hu,_,_,haxis,haz⟩ := hc
      obtain ⟨R,hR⟩ := RootFlightTape.run_route low forward L cap turnCap pre (s j) u (C j) hu
      exact ⟨pre,a,post,he,u.arrival,R,hR,haz,haxis⟩
    have hh := prefixFirstFault_le_prefixCharge Q safe fault charge seen hQ hr hnew hseen n []
      (by rintro ⟨a,b,c,h,_⟩; simp at h)
    rw [prefixCharge_append_sum] at hh
    refine hh.trans (Finset.sum_le_sum fun k _ => ?_)
    have hloc (w : List (Port d)) :
        (∑ b, Q w b * @ite ℝ (charge w b) (Classical.propDecidable _) 1 0) ≤
          (routedHistory Subtype.val L x (C j) w).elim 0 (fun r => f r.1) := by
      rcases Option.eq_none_or_eq_some (routedHistory Subtype.val L x (C j) w) with hw | ⟨⟨y,R⟩,hw⟩
      · simp [Q,iidDeparture,hw]
      · conv_rhs => rw [hw]
        have he (b : Port d) : charge w b ↔ y ∈ S ∧ b.1 ≠ y.2.1 := by
          constructor
          · rintro ⟨y',R',hrep,hy',hb'⟩
            have hy := congrArg Prod.fst (Option.some.inj (hw.symm.trans hrep))
            change y = y' at hy
            subst y'
            exact ⟨hy',hb'⟩
          · rintro ⟨hy,hb⟩
            exact ⟨y,R,hw,hy,hb⟩
        simp_rw [he]
        by_cases hS : y ∈ S
        · simp only [hS,true_and,hw,Option.elim_some,f,if_pos]
          have hk : (∑ b, Q w b * (if b.1 ≠ y.2.1 then 1 else 0)) ≤
              ∑ b ∈ Finset.univ.erase y.2.opposite, freshScatter p y.2 b := by
            calc
              _ ≤ ∑ b, if b ≠ y.2.opposite then Q w b else 0 := by
                apply Finset.sum_le_sum
                intro b _
                by_cases hb : b.1 = y.2.1
                · rw [if_neg (fun hn : b.1 ≠ y.2.1 => hn hb),mul_zero]
                  split
                  · exact hQ _ _
                  · exact le_rfl
                · have hb' : b ≠ y.2.opposite := fun he => hb (show b.1 = y.2.opposite.1 from congrArg (fun q : Port d => q.1) he)
                  simp [hb,hb']
              _ = ∑ b ∈ Finset.univ.erase y.2.opposite, Q w b := by
                rw [← Finset.sum_filter]
                congr 1
                ext b
                simp
              _ ≤ _ := by
                apply Finset.sum_le_sum
                intro b _
                unfold Q iidDeparture
                rw [hw]
                cases hm : L.move (y.1,b) with
                | none => simpa [hm] using freshScatter_nonneg hp y.2 b
                | some z => simp [hm]
          exact hk.trans (transverse_scatter_erase_le hp y.2)
        · simp [hS,hw,f]
    have he := iidPrefixPayoff_eq_freshPull Subtype.val L x (C j) p f k []
    change prefixPayoff Q (fun w => (routedHistory Subtype.val L x (C j) w).elim 0 (fun r => f r.1))
      k [] = (freshPull L p)^[k] f x at he
    rw [← he]
    exact @prefix_terminal_mono (Port d) _ Q hQ
      (fun w => ∑ b, Q w b * @ite ℝ (charge w b) (Classical.propDecidable _) 1 0)
      (fun w => (routedHistory Subtype.val L x (C j) w).elim 0 (fun r => f r.1))
      hloc k []
  calc
    _ ≤ ∑ j ∈ seeds, (C j).mass p * ∑ k ∈ Finset.range n, (freshPull L p)^[k] f (s j).arrival :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) ENNReal.toReal_nonneg
    _ = ∑ k ∈ Finset.range n, ∑ y, (propagateMass (L.kernel p))^[k] mass y * f y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← freshPull_mass_dual_iterate]
      unfold mass
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (s j).arrival]
      · rw [if_pos rfl]
      · intro y _ hne
        rw [if_neg hne.symm,zero_mul]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    _ ≤ _ := by
      have hcard : S.card ≤ (2*d)*B^(d-1)*Fintype.card (Port d) :=
        (Finset.card_le_card (shortSelfReturnArrivals_subset low forward ω keep hkeep)).trans
          ((hopTurnArrivals_card L _).trans (Nat.mul_le_mul_right _ (gridCrossingPorts_card low forward B)))
      have hsum (k : ℕ) :
          (∑ y, (propagateMass (L.kernel p))^[k] mass y * f y) =
            ∑ y ∈ S, (propagateMass (L.kernel p))^[k] mass y * p := by
        have he : S = Finset.univ.filter (fun y => y ∈ S) := by simp
        conv_rhs => rw [he,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y ∈ S <;> simp [f,hy]
      simp_rw [hsum]
      calc
        _ ≤ ∑ _ ∈ Finset.range n, ∑ _ ∈ S, atom*p := by
          exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (L.propagateMass_kernel_iterate hp mass atom hatom hm k y) hp.1
        _ ≤ (n:ℝ)*(((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ):ℝ)*(atom*p) := by
          simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
          have hc : (S.card:ℝ) ≤ (((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ):ℝ) := by
            exact_mod_cast hcard
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (mul_nonneg hatom hp.1))
            (Nat.cast_nonneg _)
        _ = _ := by ring

end LorentzMirror.Escape.RootLate
