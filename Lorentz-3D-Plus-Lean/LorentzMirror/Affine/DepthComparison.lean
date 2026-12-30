import LorentzMirror.Affine.BulkTrial

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

variable {I T E J U F : Type*} [Fintype E] [Fintype F]
  (G : DirectedNetwork I T E) (H : DirectedNetwork J U F)
  (a : E → ℝ) (b : F → ℝ)

/-- Outgoing edge labels over a specified root. Loops and parallel arrows
are kept as separate labels. -/
abbrev Outgoing (G : DirectedNetwork I T E) (x : I) := {e : E // G.tail e = .inl x}

theorem outFlux_eq_sum_outgoing (G : DirectedNetwork I T E) (v : E → ℝ) (x : I) :
    G.outFlux v x = ∑ e : Outgoing G x, v e.val := by
  unfold outFlux
  rw [← Finset.sum_filter, ← Finset.sum_subtype]
  intro e
  simp

/-- One layer of a directed exploration, with equality of all outgoing
increments and a match of the next vertices. A matched pair of killed
heads is allowed. -/
def DepthAgrees (R : I → J → Prop) (x : I) (y : J) : Prop :=
  ∃ φ : Outgoing G x ≃ Outgoing H y, ∀ e,
    a e.val = b (φ e).val ∧
      ((∃ x' y', G.head e.val = .inl x' ∧ H.head (φ e).val = .inl y' ∧ R x' y') ∨
       (∃ t u, G.head e.val = .inr t ∧ H.head (φ e).val = .inr u))

variable (R : ℕ → I → J → Prop)
  (layers : ∀ n x y, R (n+1) x y → DepthAgrees G H a b (R n) x y)

private theorem layer_outFlux_eq {x : I} {y : J}
    (φ : Outgoing G x ≃ Outgoing H y) {v : E → ℝ} {w : F → ℝ}
    (h : ∀ e, v e.val = w (φ e).val) :
    G.outFlux v x = H.outFlux w y := by
  rw [outFlux_eq_sum_outgoing, outFlux_eq_sum_outgoing]
  exact Finset.sum_equiv φ (by simp) (fun e _ => h e)

private theorem layer_degree_eq {x : I} {y : J} (φ : Outgoing G x ≃ Outgoing H y) :
    G.outDegree x = H.outDegree y :=
  layer_outFlux_eq G H φ (v := fun _ => 1) (w := fun _ => 1) (fun _ => rfl)

private theorem layer_drift_eq {x : I} {y : J} {S : I → J → Prop}
    (localMatch : DepthAgrees G H a b S x y) :
    drift G a x = drift H b y := by
  obtain ⟨φ,h⟩ := localMatch
  unfold drift outMean
  rw [layer_outFlux_eq G H φ (fun e => (h e).1), layer_degree_eq G H φ]

private theorem layer_killed_eq {x : I} {y : J} {S : I → J → Prop}
    (localMatch : DepthAgrees G H a b S x y) {v : I → ℝ} {w : J → ℝ}
    (hvw : ∀ x' y', S x' y' → v x' = w y') : killed G v x = killed H w y := by
  obtain ⟨φ,h⟩ := localMatch
  unfold killed outAverage
  rw [layer_degree_eq G H φ]
  congr 1
  apply layer_outFlux_eq G H φ
  intro e
  rcases (h e).2 with ⟨x',y',hx,hy,hr⟩ | ⟨t,u,ht,hu⟩
  · simpa only [hx,hy,zeroExtend] using hvw x' y' hr
  · simp only [ht,hu,zeroExtend]

include layers

/-- Transfer the depth-truncated corrector by checking only its directed
outgoing neighbourhood. Nothing outside these checked layers is used. -/
theorem trial_eq_of_layers (K : ℕ) {x : I} {y : J} (hroot : R K x y) :
    trial G a K x = trial H b K y := by
  induction K generalizing x y with
  | zero => simp [trial]
  | succ n ih =>
    have h := layers n x y hroot
    change drift G a x + killed G (trial G a n) x = _
    rw [layer_drift_eq G H a b h, layer_killed_eq G H a b h (fun _ _ hr => ih hr)]
    rfl

/-- The residual uses one more checked layer than the trial itself. -/
theorem remaining_eq_of_layers (K : ℕ) {x : I} {y : J} (hroot : R (K+1) x y) :
    remaining G a K x = remaining H b K y := by
  have hdeg := layer_degree_eq G H (layers K x y hroot).choose
  have h (n : ℕ) : ∀ x' y', R (n+1) x' y' →
      (killed G)^[n] (drift G a) x' = (killed H)^[n] (drift H b) y' := by
    intro x' y' hxy
    induction n generalizing x' y' with
    | zero => exact layer_drift_eq G H a b (layers 0 x' y' hxy)
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact layer_killed_eq G H a b (layers (n+1) x' y' hxy) ih
  rw [remaining,remaining,hdeg,h K x y hroot]

/-- Equality of the corrected root scores requires the root's potential
and the child potentials on the same two directed windows. -/
theorem rootEnergy_eq_of_layers (K : ℕ) {x : I} {y : J} (hroot : R (K+1) x y)
    (htrialRoot : R K x y) :
    G.outFlux (fun e => (corrected G a (trial G a K) e)^2) x =
      H.outFlux (fun e => (corrected H b (trial H b K) e)^2) y := by
  obtain ⟨φ,h⟩ := layers K x y hroot
  apply layer_outFlux_eq G H φ
  intro e
  have ht := trial_eq_of_layers G H a b R layers K htrialRoot
  have hv : zeroExtend (trial G a K) (G.head e.val) =
      zeroExtend (trial H b K) (H.head (φ e).val) := by
    rcases (h e).2 with ⟨x',y',hx,hy,hr⟩ | ⟨t,u,ht,hu⟩
    · simpa only [hx,hy,zeroExtend] using trial_eq_of_layers G H a b R layers K hr
    · simp only [ht,hu,zeroExtend]
  simp only [corrected,gradient,(h e).1,e.property,(φ e).property,hv]
  change (_ + (_ - trial G a K x))^2 = (_ + (_ - trial H b K y))^2
  rw [ht]

/-- The face observation uses the signed central edge and the corrector
on its head. A head match transports the actual flux weight exactly. -/
theorem crossingScore_eq_of_layers (K : ℕ) (e : E) (f : F) (σ : ℝ)
    {x : I} {y : J} (hx : G.head e = .inl x) (hy : H.head f = .inl y)
    (hab : a e = b f) (hhead : R K x y) :
    σ * G.fluxWeight a (trial G a K) e = σ * H.fluxWeight b (trial H b K) f := by
  simp only [fluxWeight,hab,hx,hy,zeroExtend,trial_eq_of_layers G H a b R layers K hhead]

omit layers

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (signs : V.PathSigns ω) (axis : Fin d) (p : ℝ)

local notation "N" => V.directed ω core (V.orientationFromSigns ω core signs)
local notation "inc" => increment V ω core signs axis p

/-- At a retained site whose outgoing arrows stay in the core, the
uniform-site bulk score is its genuine outgoing trial score. -/
theorem bulkTrialAt_eq_outgoing_root (K : ℕ) (x : V.Interior ω core)
    (hreg : ∀ e : Outgoing (N) x, e.val ∈ (N).regularEdges) :
    bulkTrialAt V ω core signs axis p K x.val =
      (N).outFlux (fun e => (corrected (N) (inc) (trial (N) (inc) K) e)^2) x := by
  unfold bulkTrialAt
  have h (i : V.Interior ω core) : (i.val = x.val) ↔ i = x :=
    ⟨Subtype.ext,congrArg Subtype.val⟩
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ x,if_pos (Finset.mem_univ _),
    outFlux_eq_sum_outgoing,outFlux_eq_sum_outgoing]
  exact Finset.sum_congr rfl (fun e _ => ite_eq_left (hreg e))

/-- Compare the physical marked-root score and its residual on an actual
cut sample to a labelled ideal directed window. The hypotheses concern
the oriented outgoing labels and increments at each checked layer. -/
theorem physical_root_scores_eq_of_layers {J U F : Type*} [Fintype F]
    (H : DirectedNetwork J U F) (b : F → ℝ)
    (R : ℕ → V.Interior ω core → J → Prop)
    (layers : ∀ n x y, R (n+1) x y → DepthAgrees (N) H (inc) b (R n) x y)
    (K : ℕ) (x : V.Interior ω core) (y : J)
    (hroot : R (K+1) x y) (htrialRoot : R K x y)
    (hreg : ∀ e : Outgoing (N) x, e.val ∈ (N).regularEdges) :
    bulkTrialAt V ω core signs axis p K x.val =
      H.outFlux (fun e => (corrected H b (trial H b K) e)^2) y ∧
    remaining (N) (inc) K x = remaining H b K y := by
  rw [bulkTrialAt_eq_outgoing_root V ω core signs axis p K x hreg]
  exact ⟨rootEnergy_eq_of_layers (N) H (inc) b R layers K hroot htrialRoot,
    remaining_eq_of_layers (N) H (inc) b R layers K hroot⟩

end CutVolume

end LorentzMirror.Affine
