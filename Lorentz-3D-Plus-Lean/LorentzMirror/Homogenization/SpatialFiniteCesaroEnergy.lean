import LorentzMirror.Homogenization.SpatialPrefixHarmonic
import LorentzMirror.Homogenization.SpatialEnergyDrift

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "A" => physicalPortWalkChart V ω K O
local notation "Vertex" => V.Interior ω K ⊕ V.Terminal

/-- Finite-prefix averages use the actual physical starts. At a cut
source the first deterministic crossing is performed before averaging. -/
noncomputable def physicalCesaroWalk (f : State d → ℂ) (M : ℕ) : Vertex → ℂ :=
  Sum.elim
    (fun x => chartCesaroMean A f M (.inl (x.val.val,(actualOutgoing_nonempty V ω K s x).choose)))
    (fun t => if h : V.IsSource ω K O t then
      chartCesaroMean A f M (physicalArrowEnd V ω K O (actualSourceArrow V ω K s t h))
      else chartCesaroMean A f M (.inr t.val.state))

theorem physicalCesaroWalk_interior (f : State d → ℂ) (M : ℕ)
    (x : V.Interior ω K) (p : Port d) :
    physicalCesaroWalk V ω K s f M (.inl x) = chartCesaroMean A f M (.inl (x.val.val,p)) :=
  chartCesaroMean_congr_incoming A f M x.val.val _ p (actualOutgoing_nonempty V ω K s x)

private theorem physicalCesaroWalk_head (f : State d → ℂ) (M : ℕ) (e : V.Arrow ω K O) :
    physicalCesaroWalk V ω K s f M ((G).head e) =
      chartCesaroMean A f M (physicalArrowEnd V ω K O e) := by
  have h := physicalArrowEnd_represents V ω K O e
  cases hh : (G).head e with
  | inl x =>
    rw [hh] at h
    obtain ⟨p,hp⟩ := h
    rw [hp]
    exact physicalCesaroWalk_interior V ω K s f M x p
  | inr t =>
    rw [hh] at h
    rw [h]
    unfold physicalCesaroWalk
    simp only [Sum.elim_inr,dite_eq_right (head_terminal_not_source V ω K s hh)]

private theorem physicalCesaroWalk_star_defect (f : State d → ℂ) (M : ℕ) (hM : M ≠ 0)
    (hf : ∀ a, ‖f a‖ ≤ 1) (v : Vertex) :
    ‖∑ e ∈ endpointFibre (G).tail v,
        (physicalCesaroWalk V ω K s f M ((G).head e) - physicalCesaroWalk V ω K s f M v)‖ ≤
      (1 / (M : ℝ)) * (endpointFibre (G).tail v).card := by
  let u := physicalCesaroWalk V ω K s f M
  let S := endpointFibre (G).tail v
  have hM' : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  cases v with
  | inr t =>
    by_cases ht : V.IsSource ω K O t
    · let e := actualSourceArrow V ω K s t ht
      have he : endpointFibre (G).tail (.inr t) = {e} := by
        ext a
        rw [Finset.mem_singleton]
        exact (by
          simpa only [endpointFibre,Finset.mem_filter,Finset.mem_univ,true_and] using
            (V.tail_terminal_iff ω K O t a).trans
              (show a.val = V.terminalJump ω K t ↔ a = e from ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))
      have hs : u (.inr t) = u ((G).head e) := by
        rw [show u ((G).head e) = chartCesaroMean A f M (physicalArrowEnd V ω K O e) from
          physicalCesaroWalk_head V ω K s f M e]
        simp [u,physicalCesaroWalk,ht,e]
      rw [he,Finset.sum_singleton]
      change ‖u ((G).head e) - u (.inr t)‖ ≤ _
      rw [hs,sub_self,norm_zero]
      positivity
    · have he : endpointFibre (G).tail (.inr t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have hh : (G).tail e = .inr t := by simpa [endpointFibre] using he
        have ha := (V.tail_terminal_iff ω K O t e).mp hh
        apply ht
        rw [CutVolume.IsSource,← ha]
        exact e.property
      simp [he]
  | inl x =>
    let p := (actualOutgoing_nonempty V ω K s x).choose
    let R := (A).outgoing x.val.val
    let T := endpointFibre (G).tail (.inl x)
    let eqv : {e // e ∈ T} ≃ {q // q ∈ R} :=
      (Equiv.subtypeEquivRight (fun e => by simp [T,endpointFibre])).trans
        (physicalOutgoingEquiv V ω K O x)
    have hname (e : {e // e ∈ T}) :
        physicalArrowName V ω K O e.val = .inl (x.val.val,(eqv e).val) := by
      have he : (G).tail e.val = .inl x := by simpa [T,endpointFibre] using e.property
      exact Classical.choose_spec ((physicalArrowName_tail_site V ω K O e.val x).mp he)
    have hc : T.card = R.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr eqv
    have hsum :
        (∑ e ∈ T, (u ((G).head e) - u (.inl x))) =
          ∑ q ∈ R, (chartCesaroMean A f M ((A).jumpEnd (x.val.val,q)) -
            chartCesaroMean A f M (.inl (x.val.val,p))) := by
      rw [← Finset.sum_attach T,← Finset.sum_attach R]
      exact Fintype.sum_equiv eqv _ _ fun e => by
        rw [physicalPortWalkChart_jumpEnd V ω K O _ _ (hname e)]
        exact congrArg₂ (· - ·) (physicalCesaroWalk_head V ω K s f M e.val)
          (physicalCesaroWalk_interior V ω K s f M x p)
    change ‖∑ e ∈ T, (u ((G).head e) - u (.inl x))‖ ≤ (1 / (M : ℝ)) * T.card
    rw [hsum,hc,chartCesaroMean_star_defect A f M x.val.val p (actualOutgoing_nonempty V ω K s x)]
    rw [chartPrefixMean_zero_interior,sub_zero,norm_div,norm_mul,Complex.norm_natCast,
      Complex.norm_natCast]
    have h := norm_chartPrefixMean_le A f M (.inl (x.val.val,p)) zero_le_one hf
    rw [div_mul_eq_mul_div,one_mul]
    apply div_le_div_of_nonneg_right _ hM'.le
    exact mul_le_of_le_one_right (Nat.cast_nonneg R.card) h

/-- At fixed physical cut rate, the uniform finite-box energy budget
survives a finite-prefix approximation, with an explicit inverse-time
error times the actual number of arrows. -/
theorem physicalCesaroWalk_grounded_energy_le (f : State d → ℂ) (M : ℕ) (hM : M ≠ 0)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    let u := physicalCesaroWalk V ω K s f M
    let u₀ : Vertex → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    (∑ e, Complex.normSq (u₀ ((G).head e) - u₀ ((G).tail e))) ≤
      (∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1) +
      Fintype.card V.Terminal + 2 / (M : ℝ) * (Fintype.card (V.Arrow ω K O) : ℝ) := by
  intro u u₀
  have hu (v : Vertex) : ‖u v‖ ≤ 1 := by
    cases v with
    | inl x => exact norm_chartCesaroMean_le_one A f M _ hf
    | inr t =>
      dsimp only [u,physicalCesaroWalk,Sum.elim_inr]
      split <;> exact norm_chartCesaroMean_le_one A f M _ hf
  simpa [div_eq_mul_inv,mul_assoc] using
    physical_grounded_energy_le_of_drift V ω K s u hu (1 / (M : ℝ))
      (physicalCesaroWalk_star_defect V ω K s f M hM hf)

/-- Each actual arrow occupies a distinct physical port or terminal slot.
This bounds the time-averaging error uniformly in the tile height. -/
theorem physicalArrow_card_le_four_dim_sites :
    Fintype.card (V.Arrow ω K O) ≤ 4 * d * V.sites.card := by
  have hArrow := Fintype.card_le_of_injective
    (fun e : V.Arrow ω K O => (e.val.val.val : V.Dart))
    (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have hTerminal := Fintype.card_le_of_injective
    (fun t : V.Terminal => (t.val : V.PortAt)) Subtype.val_injective
  have hPort : Fintype.card V.PortAt = V.sites.card * (d * 2) := by simp [Port]
  change Fintype.card (V.Arrow ω K O) ≤ _ at hArrow
  rw [show Fintype.card V.Dart = Fintype.card V.PortAt + Fintype.card V.Terminal from
    Fintype.card_sum] at hArrow
  calc
    _ ≤ Fintype.card V.PortAt + Fintype.card V.PortAt := hArrow.trans (Nat.add_le_add_left hTerminal _)
    _ = _ := by rw [hPort]; ring

theorem physicalCesaroWalk_grounded_energy_le_per_site (f : State d → ℂ) (M : ℕ) (hM : M ≠ 0)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    let u := physicalCesaroWalk V ω K s f M
    let u₀ : Vertex → ℂ := Sum.elim (fun x => u (.inl x)) (fun _ => 0)
    (∑ e, Complex.normSq (u₀ ((G).head e) - u₀ ((G).tail e))) ≤
      (∑ t : V.Terminal, if V.IsSource ω K O t then (0 : ℝ) else 1) +
      Fintype.card V.Terminal + (8 * (d : ℝ) / (M : ℝ)) * (V.sites.card : ℝ) := by
  refine (physicalCesaroWalk_grounded_energy_le V ω K s f M hM hf).trans ?_
  have hCard : (Fintype.card (V.Arrow ω K O) : ℝ) ≤ 4 * (d : ℝ) * V.sites.card := by
    exact_mod_cast physicalArrow_card_le_four_dim_sites V ω K s
  have hMul := mul_le_mul_of_nonneg_left hCard (show 0 ≤ (2 : ℝ) / M by positivity)
  rw [show (2 : ℝ) / M * (4 * (d : ℝ) * V.sites.card) =
    (8 * (d : ℝ) / (M : ℝ)) * V.sites.card by ring] at hMul
  exact add_le_add_right hMul _

end LorentzMirror.Homogenization
