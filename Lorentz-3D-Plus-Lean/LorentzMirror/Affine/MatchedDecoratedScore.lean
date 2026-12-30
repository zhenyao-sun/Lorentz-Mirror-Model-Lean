import LorentzMirror.Affine.IdealRootEnergy
import LorentzMirror.Affine.PhysicalOutgoing

open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

open Moments DirectedNetwork

noncomputable def sceneOutPorts {d : ℕ} (entry : Option (Port d)) (seed : PortSeed d) :
    Finset (Port d) :=
  match entry with
  | none => rootPorts seed
  | some v => forwardPorts seed v

theorem card_sceneOutPorts {d : ℕ} (entry : Option (Port d)) (seed : PortSeed d) :
    (sceneOutPorts entry seed).card = d := by
  cases entry with
  | none => exact card_rootPorts seed
  | some v => exact card_outgoing_ports_eq seed.1 _ (childOut_mate seed.1 seed.2 v.opposite)

theorem idealDecoratedCorrector_one {d : ℕ} (p : I) (i : Fin d)
    (entry : Option (Port d)) (t : IdealDecoratedTree d 0) :
    idealDecoratedCorrector p i 0 1 le_rfl entry t =
      (∑ v ∈ sceneOutPorts entry t.1, portCoordinate i v * kineticLength p (t.2 v)) / (d : ℝ) := by
  cases entry <;> simp [idealDecoratedCorrector,IdealDecoratedTree.level,
    idealRootScore,idealForwardScore,sceneOutPorts]

theorem idealDecoratedCorrector_branch {d : ℕ} (p : I) (i : Fin d)
    (n K : ℕ) (hK : K ≤ n+1) (entry : Option (Port d)) (t : IdealDecoratedTree d (n+1)) :
    idealDecoratedCorrector p i (n+1) (K+1) (by omega) entry t =
      (∑ v ∈ sceneOutPorts entry t.1.1, (idealDecoratedIncrement p i n t v +
        idealDecoratedCorrector p i n K hK (some v) (t.2 v))) / (d : ℝ) := by
  cases entry with
  | none => exact (idealDecorated_corrector_succ p i n K hK t).symm
  | some entry =>
    unfold idealDecoratedCorrector
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,IdealDecoratedTree.level,idealForwardScore,idealDecoratedIncrement,
      sceneOutPorts]
    rw [Finset.sum_add_distrib,add_div,← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]

variable {d : ℕ} {U T E : Type*} [Fintype E]
  (G : DirectedNetwork U T E) (a : E → ℝ) (p : Set.Icc (0 : ℝ) 1) (i : Fin d)

/-- Exact depth comparison to the decorated tree on physical outgoing
labels. At depth zero only increments are needed. At larger depths
each outgoing head is a physical interior point and matches the full
child scene for its entering velocity. -/
def MatchedDecorated : (n : ℕ) → U → Option (Port d) → IdealDecoratedTree d n → Prop
  | 0, x, entry, t =>
    ∃ φ : Outgoing G x ≃ ↥(sceneOutPorts entry t.1),
      ∀ e, a e.val = portCoordinate i (φ e).val * kineticLength p (t.2 (φ e).val)
  | n+1, x, entry, t =>
    ∃ φ : Outgoing G x ≃ ↥(sceneOutPorts entry t.1.1),
      ∀ e, a e.val = idealDecoratedIncrement p i n t (φ e).val ∧
        ∃ y, G.head e.val = .inl y ∧ MatchedDecorated n y (some (φ e).val) (t.2 (φ e).val)

private theorem degree_eq_card (x : U) {s : Finset (Port d)} (φ : Outgoing G x ≃ ↥s)
    (h : s.card = d) : G.outDegree x = (d : ℝ) := by
  rw [outDegree,outFlux_eq_sum_outgoing]
  have hcard := Fintype.card_congr φ
  simp only [Fintype.card_coe,h] at hcard
  simp [hcard]

theorem MatchedDecorated.outDegree {n : ℕ} {x : U} {entry : Option (Port d)} {t : IdealDecoratedTree d n}
    (h : MatchedDecorated G a p i n x entry t) : G.outDegree x = (d : ℝ) := by
  cases n with
  | zero =>
    obtain ⟨φ,_⟩ := h
    exact degree_eq_card G x φ (card_sceneOutPorts entry _)
  | succ n =>
    obtain ⟨φ,_⟩ := h
    exact degree_eq_card G x φ (card_sceneOutPorts entry _)

private theorem sum_ports_of_outgoing {x : U} {s : Finset (Port d)} (φ : Outgoing G x ≃ ↥s)
    (a : Outgoing G x → ℝ) (b : Port d → ℝ) (h : ∀ e, a e = b (φ e).val) :
    (∑ e, a e) = ∑ v ∈ s, b v := by
  calc
    _ = ∑ v : ↥s, b v.val := Fintype.sum_equiv φ a _ h
    _ = _ := Finset.sum_coe_sort _ _

theorem trial_eq_decorated_of_matched (K : ℕ) :
    ∀ n (hK : K ≤ n+1) x entry (t : IdealDecoratedTree d n),
      MatchedDecorated G a p i n x entry t →
      trial G a K x = idealDecoratedCorrector p i n K hK entry t := by
  induction K with
  | zero => intros; simp [trial,idealDecoratedCorrector]
  | succ K ih =>
    intro n hK x entry t h
    have hdeg := h.outDegree G a p i
    cases n with
    | zero =>
      have hk : K = 0 := by omega
      subst K
      obtain ⟨φ,he⟩ := h
      rw [idealDecoratedCorrector_one, trial]
      change G.outMean a x + G.outAverage (zeroExtend 0) x = _
      have hz (z : U ⊕ T) : zeroExtend (0 : U → ℝ) z = 0 := by cases z <;> rfl
      have hout : G.outFlux (fun e => zeroExtend (0 : U → ℝ) (G.head e)) x = 0 := by
        simp [outFlux,hz]
      rw [outMean,outAverage,hdeg,hout,zero_div,add_zero,outFlux_eq_sum_outgoing,
        sum_ports_of_outgoing G φ (fun e => a e.val) (fun v => portCoordinate i v * kineticLength p (t.2 v)) he]
    | succ n =>
      obtain ⟨φ,he⟩ := h
      rw [idealDecoratedCorrector_branch p i n K (by omega), trial]
      change G.outMean a x + G.outAverage (zeroExtend (trial G a K)) x = _
      rw [outMean,outAverage,hdeg,← add_div,outFlux_eq_sum_outgoing,outFlux_eq_sum_outgoing,
        ← Finset.sum_add_distrib]
      congr 1
      apply sum_ports_of_outgoing G φ
      intro e
      obtain ⟨ha,y,hy,hr⟩ := he e
      rw [ha,hy,zeroExtend_inl,ih n (by omega) y (some (φ e).val) (t.2 (φ e).val) hr]

/-- The same full-layer comparison transports the actual trial energy
at the root and the remaining iterate. -/
theorem rootEnergy_residual_eq_decorated_of_matched (n K : ℕ) (hK : K ≤ n+1)
    (x : U) (t : IdealDecoratedTree d (n+1)) (h : MatchedDecorated G a p i (n+1) x none t) :
    G.outFlux (fun e => (corrected G a (trial G a K) e)^2) x =
        idealDecoratedEnergy p i n K hK t ∧
      remaining G a K x = (d : ℝ) *
        idealRootScore p i K (IdealDecoratedTree.level (n+1) K hK t) := by
  have hd := h.outDegree G a p i
  have ht := trial_eq_decorated_of_matched G a p i K (n+1) (by omega) x none t h
  have ht' := trial_eq_decorated_of_matched G a p i (K+1) (n+1) (by omega) x none t h
  constructor
  · obtain ⟨φ,he⟩ := h
    rw [outFlux_eq_sum_outgoing,idealDecoratedEnergy]
    apply sum_ports_of_outgoing G φ
    intro e
    obtain ⟨ha,y,hy,hr⟩ := he e
    simp only [corrected,gradient,ha,hy,e.property,zeroExtend_inl,ht,
      trial_eq_decorated_of_matched G a p i K n hK y _ _ hr]
    congr 1
    ring
  · have hsub := congrFun (trial_succ_sub G a K) x
    change trial G a (K+1) x - trial G a K x = _ at hsub
    rw [remaining,hd,← hsub,ht',ht,idealDecorated_corrector_add_last p i n K hK t]
    ring

/-- The face observation uses the actual central pair and the same
forward corrector as the marked-root score comparison. -/
theorem crossingScore_eq_decorated_of_matched (n K : ℕ) (hK : K ≤ n+1)
    (y : U) (v : Port d) (t : IdealDecoratedTree d n)
    (h : MatchedDecorated G a p i n y (some v) t) (e : E) (he : G.head e = .inl y)
    (eps L : ℝ) (ha : a e = L * portCoordinate i v) :
    eps * G.fluxWeight a (trial G a K) e =
      eps * (L * portCoordinate i v / 2 + idealDecoratedCorrector p i n K hK (some v) t) := by
  rw [fluxWeight,ha,he,zeroExtend_inl,trial_eq_decorated_of_matched G a p i K n hK y _ _ h]

end LorentzMirror.Affine
