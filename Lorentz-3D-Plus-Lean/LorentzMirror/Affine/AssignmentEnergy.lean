import LorentzMirror.Affine.WalkEnergy
import LorentzMirror.Moments.FiniteExitLaw

open MeasureTheory Filter
open scoped Topology BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork Retention

variable {I T E : Type*} [Fintype I] [Fintype T] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section
open Classical

/-- Acyclic completions with the labelled directed graph fixed. -/
abbrev Completions := {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph}

/-- The uniform count for the physical terminal label reached from a source. -/
def endpointRatio (s : E) (b : T) : ℝ :=
  (Nat.card {P : Completions G //
    ∃ t, EndsAt (P.val.next G.arrowGraph) s t ∧ G.head t = .inr b} : ℝ) /
      Nat.card (Completions G)

private theorem endsAt_from_terminal_iff (P : Completions G) {s t : E} {b : T}
    (hs : G.head s = .inr b) :
    EndsAt (P.val.next G.arrowGraph) s t ↔ t = s := by
  have hh : G.arrowGraph.head s = none := by simp [arrowGraph, hs, interiorOption]
  have hnone : P.val.next G.arrowGraph s = none := by
    simp [ArrowGraph.DirectedAssignment.next, hh]
  constructor
  · intro h
    exact (EndsAt.unique h (EndsAt.terminal hnone))
  · rintro rfl
    exact EndsAt.terminal hnone

private theorem next_target_interior_tail (P : Completions G) {s t : E}
    (h : P.val.next G.arrowGraph s = some t) : ∃ x, G.tail t = .inl x := by
  unfold ArrowGraph.DirectedAssignment.next at h
  split at h
  · contradiction
  · rename_i hn
    have ht := Option.some.inj h
    have hh := (P.val.pair ⟨s, hn⟩).property
    rw [ht] at hh
    exact exists_interior_of_option_ne hh

private theorem endsAt_target_interior_tail (P : Completions G) {s t : E}
    (h : EndsAt (P.val.next G.arrowGraph) s t) :
    t = s ∨ ∃ x, G.tail t = .inl x := by
  induction h with
  | terminal _ => exact Or.inl rfl
  | step hnext _ ih =>
    rcases ih with rfl | hz
    · exact Or.inr (next_target_interior_tail G P hnext)
    · exact Or.inr hz

private theorem exitPrefix_zero_of_no_interior_exit (b : T)
    (h : ∀ t : E, ∀ y : I, G.tail t = .inl y → G.head t ≠ .inr b) :
    ∀ n x, G.exitPrefix (sinkPayoff b) n x = 0 := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    unfold exitPrefix outAverage outFlux
    have hsum : (∑ e, if G.tail e = .inl x then
        potential (G.exitPrefix (sinkPayoff b) n) (sinkPayoff b) (G.head e) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      by_cases ht : G.tail e = .inl x
      · cases hh : G.head e with
        | inl y => simp [ht, hh, potential, ih]
        | inr z =>
          have hz : z ≠ b := fun hzb => h e x ht (hzb ▸ hh)
          simp [ht, hh, potential, sinkPayoff, hz]
      · simp [ht]
    rw [hsum, zero_div]

private theorem endpointRatio_eq_for_unique_sink (s t : E) (b : T)
    (ht : G.head t = .inr b) (hu : ∀ t', G.head t' = .inr b → t' = t) :
    endpointRatio G s b =
      (Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph ∧
        EndsAt (P.next G.arrowGraph) s t} : ℝ) / Nat.card (Completions G) := by
  unfold endpointRatio
  congr 2
  apply Nat.card_congr
  refine
    { toFun := fun P => ⟨P.val.val, P.val.property, ?_⟩
      invFun := fun P => ⟨⟨P.val, P.property.1⟩, ⟨t, P.property.2, ht⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨t', he, ht'⟩ := P.property
  rwa [hu t' ht'] at he

/-- All finite terminal-label probabilities, including the two degenerate
cases: a direct terminal-to-terminal edge and a label unreachable from any
interior-tail edge. The walk and the uniform completion count agree. -/
theorem endpointRatio_is_walk_limit (hg : G.ReachesGround) (hb : G.Balanced)
    (hfeas : Nonempty (Completions G))
    (hunique : ∀ (b : T) (t t' : E), G.head t = .inr b → G.head t' = .inr b → t = t')
    (s : E) (a b : T) (hs : G.tail s = .inr a) :
    Tendsto (fun n => potential (G.exitPrefix (sinkPayoff b) n) (sinkPayoff b) (G.head s))
      atTop (𝓝 (endpointRatio G s b)) := by
  rcases hh : G.head s with x | z
  · by_cases he : ∃ (t : E) (y : I), G.head t = .inr b ∧ G.tail t = .inl y
    · obtain ⟨t, y, ht, hy⟩ := he
      have hu (t' : E) (ht' : G.head t' = .inr b) : t' = t := hunique b t' t ht' ht
      rw [endpointRatio_eq_for_unique_sink G s t b ht hu]
      rw [G.uniform_assignment_exit_ratio hg hb hs hh ht hy hfeas]
      simpa only [hh, potential] using G.exitPrefix_tendsto_green hg hb t b y ht hy hu x
    · have hz : ∀ t y, G.tail t = .inl y → G.head t ≠ .inr b :=
        fun t y ht hh' => he ⟨t, y, hh', ht⟩
      let A := {P : Completions G //
        ∃ t, EndsAt (P.val.next G.arrowGraph) s t ∧ G.head t = .inr b}
      have hEmpty : IsEmpty A := ⟨fun P => by
        obtain ⟨t, ht, hterminal⟩ := P.property
        rcases endsAt_target_interior_tail G P.val ht with rfl | ⟨y, hy⟩
        · rw [hh] at hterminal
          cases hterminal
        · exact hz t y hy hterminal⟩
      have hzero : endpointRatio G s b = 0 := by
        unfold endpointRatio
        rw [Nat.card_eq_zero.mpr (Or.inl hEmpty)]
        simp
      simpa only [hh, potential, hzero, exitPrefix_zero_of_no_interior_exit G b hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hratio : endpointRatio G s b = sinkPayoff b z := by
      by_cases hbz : z = b
      · subst b
        rw [endpointRatio_eq_for_unique_sink G s s z hh (fun t ht => hunique z t s ht hh)]
        have heq : {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph ∧
          EndsAt (P.next G.arrowGraph) s s} ≃ Completions G :=
          { toFun := fun P => ⟨P.val, P.property.1⟩
            invFun := fun P => ⟨P.val, P.property, (endsAt_from_terminal_iff G P hh).2 rfl⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        haveI : Finite G.arrowGraph.DirectedAssignment :=
          Finite.of_injective (fun P : G.arrowGraph.DirectedAssignment => P.pair)
            (fun _ _ he => ArrowGraph.DirectedAssignment.ext_pair _ he)
        have hpos : 0 < Nat.card (Completions G) := Finite.card_pos_iff.mpr hfeas
        rw [Nat.card_congr heq, div_self (by exact_mod_cast hpos.ne')]
        simp [sinkPayoff]
      · let A := {P : Completions G //
          ∃ t, EndsAt (P.val.next G.arrowGraph) s t ∧ G.head t = .inr b}
        have hEmpty : IsEmpty A := ⟨fun P => by
          obtain ⟨t, ht, hterminal⟩ := P.property
          have hts := (endsAt_from_terminal_iff G P.val hh).1 ht
          rw [hts, hh, Sum.inr.injEq] at hterminal
          exact hbz hterminal⟩
        unfold endpointRatio
        rw [Nat.card_eq_zero.mpr (Or.inl hEmpty)]
        simp [sinkPayoff, hbz]
    simpa only [hh, potential, hratio] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => sinkPayoff b z) atTop (𝓝 (sinkPayoff b z)))

private theorem potential_sum_sinkPayoff {g : T → ℝ} (n : ℕ)
    (h : ∀ x, G.exitPrefix g n x = ∑ b, g b * G.exitPrefix (sinkPayoff b) n x)
    (y : I ⊕ T) :
    potential (G.exitPrefix g n) g y =
      ∑ b, g b * potential (G.exitPrefix (sinkPayoff b) n) (sinkPayoff b) y := by
  cases y with
  | inl x => exact h x
  | inr t =>
    simp only [potential, sinkPayoff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ t]
    simp

private theorem exitPrefix_sum_sinkPayoff (g : T → ℝ) (n : ℕ) (x : I) :
    G.exitPrefix g n x = ∑ b, g b * G.exitPrefix (sinkPayoff b) n x := by
  induction n generalizing x with
  | zero => simp [exitPrefix]
  | succ n ih =>
    simp only [exitPrefix, outAverage, outFlux, potential_sum_sinkPayoff G n ih]
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, mul_ite, mul_zero]
    apply congrArg (fun z : ℝ => z / G.outDegree x)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : G.tail e = .inl x <;> simp [h]

/-- Arbitrary terminal payoffs can be summed against the actual
uniform-assignment endpoint count after taking the outgoing walk limit. -/
theorem assignmentPayoff_is_walk_limit (hg : G.ReachesGround) (hb : G.Balanced)
    (hfeas : Nonempty (Completions G))
    (hunique : ∀ (b : T) (t t' : E), G.head t = .inr b → G.head t' = .inr b → t = t')
    (s : E) (a : T) (hs : G.tail s = .inr a) (g : T → ℝ) :
    Tendsto (fun n => potential (G.exitPrefix g n) g (G.head s)) atTop
      (𝓝 (∑ b, g b * endpointRatio G s b)) := by
  simp only [potential_sum_sinkPayoff G _ (exitPrefix_sum_sinkPayoff G g _)]
  exact tendsto_finsetSum _ fun b _ =>
    (endpointRatio_is_walk_limit G hg hb hfeas hunique s a b hs).const_mul (g b)

/-- At fixed directed exposure the affine edge energy equals the sum of
squared endpoint displacements under uniform acyclic completions. The
terminal labels and the first edges of direct paths are retained. -/
theorem energy_eq_uniform_assignment (hg : G.ReachesGround) (hb : G.Balanced)
    (hfeas : Nonempty (Completions G))
    (hunique : ∀ (b : T) (t t' : E), G.head t = .inr b → G.head t' = .inr b → t = t')
    {u q : I ⊕ T → ℝ} (hu : G.Harmonic u) (hq : G.Harmonic q)
    (hboundary : ∀ t, q (.inr t) = (u (.inr t))^2) :
    (∑ e, (G.gradient u e)^2) =
      ∑ s, match G.tail s with
        | .inl _ => 0
        | .inr a => ∑ b, (u (.inr b) - u (.inr a))^2 * endpointRatio G s b := by
  have h := summed_walk_limit_eq_energy G hb hg hu hq hboundary
  apply tendsto_nhds_unique h
  apply tendsto_finsetSum
  intro s _
  cases ht : G.tail s with
  | inl x => exact tendsto_const_nhds
  | inr a => exact assignmentPayoff_is_walk_limit G hg hb hfeas hunique s a ht _


end

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (signs : V.PathSigns ω) (axis : Fin d) (p : ℝ)

open Classical in
/-- For a physical cut graph and its oriented compressed exposure, the finite
affine energy is exactly the uniform-completion endpoint energy. This
statement uses the physical matching only to establish feasibility. -/
theorem affineEnergy_eq_uniform_completion :
    let O := V.orientationFromSigns ω core signs
    let N := V.directed ω core O
    ∃ chi : V.Interior ω core → ℝ, N.dirichlet chi = N.outFlux (increment V ω core signs axis p) ∧
      affineEnergy N (increment V ω core signs axis p) chi =
        ∑ s, match N.tail s with
          | .inl _ => 0
          | .inr a => ∑ b, (physicalPotential V ω core axis p (.inr b) -
            physicalPotential V ω core axis p (.inr a))^2 * endpointRatio N s b := by
  let O := V.orientationFromSigns ω core signs
  let N := V.directed ω core O
  obtain ⟨chi, q, hchi, hu, hq, hterminal, henergy⟩ :=
    exists_harmonic_terminal_energy V ω core signs axis p
  let u := physicalPotential V ω core axis p + zeroExtend chi
  have hg : N.ReachesGround := V.reachesGround ω core O
  have hb : N.Balanced := V.orientationFromSigns_balanced ω core signs
  have hunique (b : V.Terminal) (t t' : V.Arrow ω core O)
      (ht : N.head t = .inr b) (ht' : N.head t' = .inr b) : t = t' := by
    apply Subtype.ext
    exact ((V.head_terminal_iff ω core O b t).1 ht).trans
      ((V.head_terminal_iff ω core O b t').1 ht').symm
  have henergy' := energy_eq_uniform_assignment N hg hb
    (V.physicalAssignment_nonempty ω core signs) hunique (u := u) (q := q) hu hq hterminal
  have hterminalAction := harmonic_terminal_energy N hb hg (u := u) (q := q) hu hq hterminal
  have hzero (b : V.Terminal) : u (.inr b) = physicalPotential V ω core axis p (.inr b) := by
    simp [u]
  refine ⟨chi, hchi, ?_⟩
  calc
    _ = ∑ e, (N.gradient u e)^2 := by
      rw [henergy, hterminalAction]
      apply Finset.sum_congr rfl
      intro e _
      cases (N.tail e) <;> rfl
    _ = _ := by
      rw [henergy']
      apply Finset.sum_congr rfl
      intro e _
      have hh : (V.directed ω core (V.orientationFromSigns ω core signs)).tail e = N.tail e := rfl
      rw [hh]
      cases ht : N.tail e <;> simp [hzero] <;> rfl

end CutVolume


end LorentzMirror.Affine
