import LorentzMirror.Moments.WalkDecomposition
import LorentzMirror.Moments.FiniteWalkSampling
import LorentzMirror.Moments.ActualAssignment
import LorentzMirror.Moments.TraversalMoment

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- An outgoing-arrow prefix continues at the edge's interior head
and records a cemetery state when it reaches a terminal. -/
def outgoingStep (x : Option I) (e : Option E) : Option I :=
  x.bind fun _ => e.bind fun b => interiorOption (G.head b)

open Classical in
def outgoingChoiceWeight : Option I → Option E → ℝ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some x, some e => if G.tail e = .inl x then (G.outDegree x)⁻¹ else 0

def outgoingReward (a : E → ℝ) (y : I → ℝ) (x : Option I) (e : Option E) : ℝ :=
  x.elim 0 fun _ => e.elim 0 (G.outgoingCenter a y)

theorem outgoingChoiceWeight_nonneg (hs : G.ReachesSink) (x : Option I) (e : Option E) :
    0 ≤ G.outgoingChoiceWeight x e := by
  classical
  cases x with
  | none => cases e <;> norm_num [outgoingChoiceWeight]
  | some x =>
    cases e with
    | none => simp [outgoingChoiceWeight]
    | some e =>
      by_cases h : G.tail e = .inl x
      · simpa only [outgoingChoiceWeight, ite_eq_left h] using
          inv_nonneg.mpr (G.positive_outDegree hs x).le
      · simp [outgoingChoiceWeight, h]

theorem sum_outgoingChoiceWeight (hs : G.ReachesSink) (x : Option I) :
    (∑ e, G.outgoingChoiceWeight x e) = 1 := by
  classical
  rw [Fintype.sum_option]
  cases x with
  | none => simp [outgoingChoiceWeight]
  | some x =>
    have he (e : E) : G.outgoingChoiceWeight (some x) (some e) =
        (if G.tail e = .inl x then (1 : ℝ) else 0) * (G.outDegree x)⁻¹ := by
      by_cases h : G.tail e = .inl x <;> simp [outgoingChoiceWeight, h]
    simp only [he]
    rw [show G.outgoingChoiceWeight (some x) none = 0 from rfl, zero_add,
      ← Finset.sum_mul]
    change G.outDegree x * (G.outDegree x)⁻¹ = 1
    exact mul_inv_cancel₀ (G.positive_outDegree hs x).ne'

theorem outgoingReward_centered (hs : G.ReachesSink) (a : E → ℝ) (y : I → ℝ)
    (x : Option I) :
    (∑ e, G.outgoingChoiceWeight x e * G.outgoingReward a y x e) = 0 := by
  classical
  rw [Fintype.sum_option]
  cases x with
  | none => simp [outgoingChoiceWeight, outgoingReward]
  | some x =>
    have he (e : E) : G.outgoingChoiceWeight (some x) (some e) *
        G.outgoingReward a y (some x) (some e) =
        (G.outDegree x)⁻¹ * (if G.tail e = .inl x then G.outgoingCenter a y e else 0) := by
      by_cases h : G.tail e = .inl x <;> simp [outgoingChoiceWeight, outgoingReward, h]
    simp only [he]
    rw [show G.outgoingReward a y (some x) none = 0 from rfl, mul_zero, zero_add,
      ← Finset.mul_sum]
    change (G.outDegree x)⁻¹ * G.outFlux (G.outgoingCenter a y) x = 0
    rw [G.outFlux_outgoingCenter hs a y, mul_zero]

omit [Fintype E] in
private theorem outgoingStep_eq_some_iff (x z : I) (e : E) :
    G.outgoingStep (some x) (some e) = some z ↔ G.head e = .inl z := by
  change interiorOption (G.head e) = some z ↔ _
  cases G.head e <;> simp [interiorOption]

open Classical in
/-- Forgetting the arrow label in one outgoing step gives the existing
killed transition matrix used for the occupation and duration bounds. -/
theorem outgoingChoice_killedTransition (x z : I) :
    (∑ e : Option E, if G.outgoingStep (some x) e = some z then
      G.outgoingChoiceWeight (some x) e else 0) = G.killedTransition x z := by
  classical
  rw [Fintype.sum_option]
  have he (e : E) : (if G.outgoingStep (some x) (some e) = some z then
      G.outgoingChoiceWeight (some x) (some e) else 0) =
      (if G.tail e = .inl x then (if G.head e = .inl z then (1 : ℝ) else 0) else 0) *
        (G.outDegree x)⁻¹ := by
    simp only [G.outgoingStep_eq_some_iff]
    by_cases ht : G.tail e = .inl x <;> by_cases hh : G.head e = .inl z <;>
      simp [outgoingChoiceWeight, ht, hh]
  simp only [he]
  have hn : (if G.outgoingStep (some x) none = some z then
      G.outgoingChoiceWeight (some x) none else 0) = 0 := by simp [outgoingChoiceWeight]
  rw [hn, zero_add, ← Finset.sum_mul]
  rw [killedTransition, div_eq_mul_inv]
  rfl

/-- The square-function bound for the uniform outgoing walk started
from a given interior vertex. A sampled arrow keeps its label even when
different arrows have the same head. Cemetery steps have zero reward. -/
theorem outgoing_prefix_squareFunction (hs : G.ReachesSink) (a : E → ℝ)
    (y : I → ℝ) (n : ℕ) (x : I) :
    let w := ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x)
    let S (j : ℕ) (z : ChoiceTape (Option E) n) :=
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n (.some x) z j
    (∑ z, w z * |S n z| ^ (41 / 20 : ℝ)) ≤
      (((41 / 20 : ℝ) * (21 / 20)) *
        ((41 / 21 : ℝ) ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ) *
        ∑ z, w z * (∑ j ∈ Finset.range n, (S (j + 1) z - S j z) ^ 2) ^ (41 / 40 : ℝ) := by
  intro w S
  apply finite_martingale_squareFunction_41_20 w n S
  · exact ChoiceTape.weight_nonneg G.outgoingStep G.outgoingChoiceWeight
      (G.outgoingChoiceWeight_nonneg hs) n (.some x)
  · exact fun z => ChoiceTape.cumulative_zero G.outgoingStep (G.outgoingReward a y) n (.some x) z
  · exact ChoiceTape.cumulative_centered G.outgoingStep G.outgoingChoiceWeight (G.outgoingReward a y)
      (G.sum_outgoingChoiceWeight hs) (G.outgoingReward_centered hs a y) n (.some x)

/-- The number of live jumps in the prefix, including the jump into
a terminal and excluding cemetery continuations. -/
def outgoingLiveLength (G : DirectedNetwork I T E) : (n : ℕ) → Option I → ChoiceTape (Option E) n → ℕ
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some x, z =>
    1 + outgoingLiveLength G n (G.outgoingStep (some x) z.1) z.2

theorem outgoingLiveLength_le : ∀ n x z, G.outgoingLiveLength n x z ≤ n
  | 0, _, _ => Nat.le_refl _
  | _ + 1, none, _ => Nat.zero_le _
  | n + 1, some x, z => by
    have h := outgoingLiveLength_le n (G.outgoingStep (some x) z.1) z.2
    change 1 + G.outgoingLiveLength n (G.outgoingStep (some x) z.1) z.2 ≤ n + 1
    omega

theorem outgoing_cumulative_cemetery (a : E → ℝ) (y : I → ℝ) :
    ∀ n (z : ChoiceTape (Option E) n) k,
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n none z k = 0
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | n + 1, z, k + 1 => by
    simp only [ChoiceTape.cumulative, outgoingReward, Option.elim_none, outgoingStep,
      Option.bind_none, zero_add]
    exact outgoing_cumulative_cemetery a y n z.2 k

theorem outgoing_cumulative_constant_of_liveLength (a : E → ℝ) (y : I → ℝ) :
    ∀ n x z k, G.outgoingLiveLength n x z ≤ k →
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n x z (k + 1) =
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n x z k
  | 0, _, _, _, _ => rfl
  | n + 1, none, z, k, _ => by rw [G.outgoing_cumulative_cemetery, G.outgoing_cumulative_cemetery]
  | n + 1, some x, z, 0, hk => by
    change 1 + G.outgoingLiveLength n (G.outgoingStep (some x) z.1) z.2 ≤ 0 at hk
    omega
  | n + 1, some x, z, k + 1, hk => by
    simp only [ChoiceTape.cumulative]
    rw [outgoing_cumulative_constant_of_liveLength a y n _ z.2 k (by
      change 1 + G.outgoingLiveLength n (G.outgoingStep (some x) z.1) z.2 ≤ k + 1 at hk
      omega)]

theorem outgoing_square_sum_eq_liveLength (a : E → ℝ) (y : I → ℝ) (n : ℕ)
    (x : Option I) (z : ChoiceTape (Option E) n) :
    let S := ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n x z
    let T := G.outgoingLiveLength n x z
    (∑ j ∈ Finset.range n, (S (j + 1) - S j) ^ 2) =
      ∑ j : Fin T, (S ((j : ℕ) + 1) - S j) ^ 2 := by
  intro S T
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (S (j + 1) - S j) ^ 2)]
  symm
  apply Finset.sum_subset (Finset.range_mono (G.outgoingLiveLength_le n x z))
  intro j _ hj
  have hj' : T ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
  have hh : S (j + 1) = S j := G.outgoing_cumulative_constant_of_liveLength a y n x z j hj'
  rw [hh, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]

/-- On a bounded prefix, only the live jumps are charged to the traversal
moment. The estimate uses the actual duration of each sample. -/
theorem outgoing_prefix_traversalMoment (hs : G.ReachesSink) (a : E → ℝ)
    (y : I → ℝ) (n : ℕ) (x : I) :
    let w := ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x)
    let T := G.outgoingLiveLength n (.some x)
    let S (j : ℕ) (z : ChoiceTape (Option E) n) :=
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n (.some x) z j
    (∑ z, w z * |S n z| ^ (41 / 20 : ℝ)) ≤
      (((41 / 20 : ℝ) * (21 / 20)) *
        ((41 / 21 : ℝ) ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ) *
        ((∑ z, w z * (T z : ℝ) ^ 2) ^ (1 / 40 : ℝ) *
          (∑ z, w z * ∑ j : Fin (T z), |S (j + 1) z - S j z| ^ (82 / 39 : ℝ)) ^ (39 / 40 : ℝ)) := by
  intro w T S
  let Z (z : ChoiceTape (Option E) n) (j : Fin (T z)) : ℝ := S (j + 1) z - S j z
  have he (z : ChoiceTape (Option E) n) :
      (∑ j ∈ Finset.range n, (S (j + 1) z - S j z) ^ 2) = ∑ j : Fin (T z), Z z j ^ 2 :=
    G.outgoing_square_sum_eq_liveLength a y n (.some x) z
  have hprefix := G.outgoing_prefix_squareFunction hs a y n x
  dsimp only at hprefix
  change (∑ z, w z * |S n z| ^ (41 / 20 : ℝ)) ≤ _ at hprefix
  refine hprefix.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ z, w z * (∑ j ∈ Finset.range n, (S (j + 1) z - S j z) ^ 2) ^ (41 / 40 : ℝ)) ≤ _
  simp_rw [he]
  exact traversal_square_function_41_20 w T Z
    (ChoiceTape.weight_nonneg G.outgoingStep G.outgoingChoiceWeight
      (G.outgoingChoiceWeight_nonneg hs) n (.some x))

/-- The traversal bound for an arbitrary nonnegative initial mass on
interior vertices. In particular this can carry summed terminal inflow. -/
theorem outgoing_prefix_traversalMoment_initial [Fintype I]
    (hs : G.ReachesSink) (a : E → ℝ) (y : I → ℝ) (n : ℕ)
    (initial : I → ℝ) (hi : ∀ x, 0 ≤ initial x) :
    let P := I × ChoiceTape (Option E) n
    let W (z : P) := initial z.1 *
      ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some z.1) z.2
    let T (z : P) := G.outgoingLiveLength n (.some z.1) z.2
    let S (j : ℕ) (z : P) :=
      ChoiceTape.cumulative G.outgoingStep (G.outgoingReward a y) n (.some z.1) z.2 j
    (∑ z : P, W z * |S n z| ^ (41 / 20 : ℝ)) ≤
      (((41 / 20 : ℝ) * (21 / 20)) *
        ((41 / 21 : ℝ) ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ) *
        ((∑ z : P, W z * (T z : ℝ) ^ 2) ^ (1 / 40 : ℝ) *
          (∑ z : P, W z * ∑ j : Fin (T z), |S (j + 1) z - S j z| ^ (82 / 39 : ℝ)) ^ (39 / 40 : ℝ)) := by
  intro P W T S
  let C := (((41 / 20 : ℝ) * (21 / 20)) *
    ((41 / 21 : ℝ) ^ (41 / 20 : ℝ)) ^ (1 / 41 : ℝ)) ^ (41 / 40 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let Q (z : P) := ∑ j ∈ Finset.range n, (S (j + 1) z - S j z) ^ 2
  let Z (z : P) (j : Fin (T z)) : ℝ := S (j + 1) z - S j z
  have h₁ : (∑ z : P, W z * |S n z| ^ (41 / 20 : ℝ)) ≤
      C * ∑ z : P, W z * Q z ^ (41 / 40 : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    dsimp [W, S, Q]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (G.outgoing_prefix_squareFunction hs a y n x) (hi x)
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have he (z : P) : Q z = ∑ j : Fin (T z), Z z j ^ 2 :=
    G.outgoing_square_sum_eq_liveLength a y n (.some z.1) z.2
  simp_rw [he]
  exact traversal_square_function_41_20 W T Z (fun z => mul_nonneg (hi z.1)
    (ChoiceTape.weight_nonneg G.outgoingStep G.outgoingChoiceWeight
      (G.outgoingChoiceWeight_nonneg hs) n (.some z.1) z.2))

/-- Reversal keeps the physical arrow labels and swaps their endpoints. -/
def reverseNetwork : DirectedNetwork I T E := ⟨G.head, G.tail⟩

theorem reverseNetwork_balanced (hb : G.Balanced) : G.reverseNetwork.Balanced :=
  fun x => (hb x).symm

omit [Fintype E] in
theorem reverseNetwork_reachesGround (hg : G.ReachesGround) : G.reverseNetwork.ReachesGround := by
  intro x
  obtain ⟨t, ht⟩ := hg x
  refine ⟨t, Relation.ReflTransGen.mono ?_ _ _ ht⟩
  rintro u v ⟨e, he⟩
  exact ⟨e, he.symm⟩

theorem incomingWalk_reachesSink [Fintype I] (hb : G.Balanced) (hg : G.ReachesGround) :
    G.reverseNetwork.ReachesSink :=
  G.reverseNetwork.reachesSink_of_balanced (G.reverseNetwork_balanced hb)
    (G.reverseNetwork_reachesGround hg)

theorem reverseNetwork_outgoingCenter (a : E → ℝ) (y : I → ℝ) :
    G.reverseNetwork.outgoingCenter a y = G.incomingCenter a y := by
  funext e
  have hn (b : E) : G.reverseNetwork.gradient (zeroExtend y) b =
      -G.gradient (zeroExtend y) b := by
    dsimp [gradient, reverseNetwork]
    ring
  simp only [outgoingCenter, hn, ← sub_eq_add_neg]
  rfl

end

end LorentzMirror.Moments.DirectedNetwork
