module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic

/-! Finite scalar electrical networks on named wires. A vector-valued label is
handled by summing the scalar identities over its coordinates. -/

@[expose] public section

namespace Lorentz.Network

open scoped BigOperators

/-- A free vertex or an endpoint with a prescribed label. -/
inductive Endpoint (V : Type*)
  | free (vertex : V)
  | fixed (value : ℝ)

def Endpoint.label (u : V → ℝ) : Endpoint V → ℝ
  | .free v => u v
  | .fixed g => g

def Endpoint.variation (f : V → ℝ) : Endpoint V → ℝ
  | .free v => f v
  | .fixed _ => 0

/-- Orientations are used for signed steps. Energy is independent of orientation. -/
structure Wire (V : Type*) where
  tail : Endpoint V
  head : Endpoint V
  weight : ℝ
  weight_nonneg : 0 ≤ weight

def Wire.step (e : Wire V) (u : V → ℝ) : ℝ :=
  e.tail.label u - e.head.label u

def Wire.drop (e : Wire V) (f : V → ℝ) : ℝ :=
  e.tail.variation f - e.head.variation f

/-- Separate wire IDs can have the same endpoints. -/
abbrev Graph (V E : Type*) := E → Wire V

def energy [Fintype E] (G : Graph V E) (u : V → ℝ) : ℝ :=
  ∑ e, (G e).weight * (G e).step u ^ 2

def variationEnergy [Fintype E] (G : Graph V E) (f : V → ℝ) : ℝ :=
  ∑ e, (G e).weight * (G e).drop f ^ 2

def firstVariation [Fintype E] (G : Graph V E) (u f : V → ℝ) : ℝ :=
  ∑ e, (G e).weight * (G e).step u * (G e).drop f

def form [Fintype E] (G : Graph V E) (f g : V → ℝ) : ℝ :=
  ∑ e, (G e).weight * (G e).drop f * (G e).drop g

def IsHarmonic [Fintype E] (G : Graph V E) (u : V → ℝ) : Prop :=
  ∀ f, firstVariation G u f = 0

theorem energy_nonneg [Fintype E] (G : Graph V E) (u : V → ℝ) : 0 ≤ energy G u :=
  Finset.sum_nonneg fun e _ => mul_nonneg (G e).weight_nonneg (sq_nonneg _)

theorem variationEnergy_nonneg [Fintype E] (G : Graph V E) (f : V → ℝ) :
    0 ≤ variationEnergy G f :=
  Finset.sum_nonneg fun e _ => mul_nonneg (G e).weight_nonneg (sq_nonneg _)

theorem form_self [Fintype E] (G : Graph V E) (f : V → ℝ) :
    form G f f = variationEnergy G f := by
  unfold form variationEnergy
  exact Finset.sum_congr rfl fun e _ => by ring

theorem Wire.step_perturb (e : Wire V) (u f : V → ℝ) (t : ℝ) :
    e.step (fun v => u v + t * f v) = e.step u + t * e.drop f := by
  rcases e with ⟨a, b, w, hw⟩
  cases a <;> cases b <;> simp [step, drop, Endpoint.label, Endpoint.variation] <;> ring

theorem Wire.drop_sub (e : Wire V) (f g : V → ℝ) :
    e.drop (fun v => f v - g v) = e.drop f - e.drop g := by
  rcases e with ⟨a, b, w, hw⟩
  cases a <;> cases b <;> simp [drop, Endpoint.variation] <;> ring

theorem Wire.step_sub (e : Wire V) (u v : V → ℝ) :
    e.step u - e.step v = e.drop (fun x => u x - v x) := by
  rcases e with ⟨a, b, w, hw⟩
  cases a <;> cases b <;> simp [step, drop, Endpoint.label, Endpoint.variation]
  ring

theorem energy_perturb [Fintype E] (G : Graph V E) (u f : V → ℝ) (t : ℝ) :
    energy G (fun v => u v + t * f v) =
      energy G u + 2 * t * firstVariation G u f + t ^ 2 * variationEnergy G f := by
  unfold energy firstVariation variationEnergy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Wire.step_perturb]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem harmonic_iff_minimizes [Fintype E] (G : Graph V E) (u : V → ℝ) :
    IsHarmonic G u ↔ ∀ v, energy G u ≤ energy G v := by
  constructor
  · intro h v
    let f : V → ℝ := fun x => v x - u x
    have hv : (fun x => u x + 1 * f x) = v := by ext x; dsimp [f]; ring
    have he := energy_perturb G u f 1
    rw [hv, h f] at he
    linarith [variationEnergy_nonneg G f]
  · intro h f
    let a := firstVariation G u f
    let b := variationEnergy G f
    let t := -a / (b + 1)
    have hb : 0 < b + 1 := by linarith [variationEnergy_nonneg G f]
    have he := h (fun x => u x + t * f x)
    rw [energy_perturb] at he
    change energy G u ≤ energy G u + 2 * t * a + t ^ 2 * b at he
    have hn : 0 ≤ 2 * t * a + t ^ 2 * b := by linarith
    have hm := mul_nonneg hn (sq_nonneg (b + 1))
    have ht : t * (b + 1) = -a := div_mul_cancel₀ _ hb.ne'
    have hrewrite : (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 =
        2 * (t * (b + 1)) * a * (b + 1) + (t * (b + 1)) ^ 2 * b := by ring
    rw [hrewrite, ht] at hm
    by_contra ha
    change a ≠ 0 at ha
    have hp := mul_pos (sq_pos_of_ne_zero ha) (show 0 < b + 2 by linarith)
    nlinarith only [hm, hp]

theorem form_sub [Fintype E] (G : Graph V E) (u v f : V → ℝ) :
    form G (fun x => u x - v x) f = firstVariation G u f - firstVariation G v f := by
  unfold form firstVariation
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [← Wire.step_sub]; ring

/-- With the same prescribed data, the excess energy is exactly quadratic. -/
theorem energy_sub_minimum [Fintype E] (G : Graph V E) {u : V → ℝ}
    (hu : IsHarmonic G u) (v : V → ℝ) :
    energy G v - energy G u = variationEnergy G (fun x => v x - u x) := by
  have hv : (fun x => u x + 1 * (v x - u x)) = v := by ext x; ring
  have he := energy_perturb G u (fun x => v x - u x) 1
  rw [hv, hu] at he
  linarith

/-- The boolean names the end of the wire, even for a loop. -/
abbrev Incidence (E : Type*) := E × Bool

def endpoint (G : Graph V E) (i : Incidence E) : Endpoint V :=
  if i.2 then (G i.1).head else (G i.1).tail

def directedStep (G : Graph V E) (u : V → ℝ) (i : Incidence E) : ℝ :=
  if i.2 then -(G i.1).step u else (G i.1).step u

/-- Energy on selected directed incidences of ordinary unit wires. -/
def incidenceEnergy (G : Graph V E) (S : Finset (Incidence E)) (u : V → ℝ) : ℝ :=
  ∑ i ∈ S, directedStep G u i ^ 2

theorem incidenceEnergy_nonneg (G : Graph V E) (S : Finset (Incidence E)) (u : V → ℝ) :
    0 ≤ incidenceEnergy G S u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem incidenceEnergy_le [Fintype E] (G : Graph V E) (S : Finset (Incidence E))
    (hS : ∀ i ∈ S, (G i.1).weight = 1) (u : V → ℝ) :
    incidenceEnergy G S u ≤ 2 * energy G u := by
  classical
  have hEq : incidenceEnergy G S u = ∑ i ∈ S, (G i.1).weight * (G i.1).step u ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hS i hi, one_mul]
    cases i.2 <;> simp [directedStep]
  rw [hEq]
  calc
    _ ≤ ∑ i : Incidence E, (G i.1).weight * (G i.1).step u ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (G i.1).weight_nonneg (sq_nonneg _)
    _ = _ := by
      simp [Fintype.sum_prod_type, energy, ← Finset.mul_sum]

def Endpoint.homogeneous : Endpoint V → Endpoint V
  | .free v => .free v
  | .fixed _ => .fixed 0

def Wire.homogeneous (e : Wire V) : Wire V :=
  ⟨e.tail.homogeneous, e.head.homogeneous, e.weight, e.weight_nonneg⟩

@[simp] theorem Wire.step_homogeneous (e : Wire V) (f : V → ℝ) :
    e.homogeneous.step f = e.drop f := by
  rcases e with ⟨a, b, w, hw⟩
  cases a <;> cases b <;> rfl

def homogeneous (G : Graph V E) : Graph V E := fun e => (G e).homogeneous

theorem energy_homogeneous [Fintype E] (G : Graph V E) (f : V → ℝ) :
    energy (homogeneous G) f = variationEnergy G f := by
  simp [energy, variationEnergy, homogeneous, show ∀ e : Wire V, e.homogeneous.weight = e.weight
    from fun _ => rfl]

/-- A selected incidence energy, calculated with all fixed endpoints grounded. -/
def incidenceVariation (G : Graph V E) (S : Finset (Incidence E)) (f : V → ℝ) : ℝ :=
  incidenceEnergy (homogeneous G) S f

theorem incidenceVariation_le [Fintype E] (G : Graph V E) (S : Finset (Incidence E))
    (hS : ∀ i ∈ S, (G i.1).weight = 1) (f : V → ℝ) :
    incidenceVariation G S f ≤ 2 * variationEnergy G f := by
  rw [incidenceVariation, ← energy_homogeneous]
  exact incidenceEnergy_le (homogeneous G) S hS f

theorem incidenceEnergy_decompose (G : Graph V E) (S : Finset (Incidence E))
    (u v w : V → ℝ) (t : ℝ) :
    incidenceEnergy G S (fun x => u x + t * v x + w x) ≤
      3 * (incidenceEnergy G S u + t ^ 2 * incidenceVariation G S v +
        incidenceVariation G S w) := by
  unfold incidenceVariation incidenceEnergy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hs := (G i.1).step_perturb (fun x => u x + t * v x) w 1
  simp only [one_mul, Wire.step_perturb] at hs
  have hn (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  cases h : i.2 <;> simp [directedStep, h, homogeneous, hs] <;>
    nlinarith only [hn ((G i.1).step u) (t * (G i.1).drop v) ((G i.1).drop w)]

/-- The homogeneous response with load functional `load`. -/
def IsResponse [Fintype E] (G : Graph V E) (load : (V → ℝ) → ℝ) (f : V → ℝ) : Prop :=
  ∀ g, form G f g = load g

def IsUnitCurrent [Fintype E] (G : Graph V E) (a b : V) (f : V → ℝ) : Prop :=
  IsResponse G (fun g => g a - g b) f

theorem IsUnitCurrent.energy_eq [Fintype E] {G : Graph V E} {a b : V} {f : V → ℝ}
    (hf : IsUnitCurrent G a b f) : variationEnergy G f = f a - f b := by
  rw [← form_self]
  exact hf f


private noncomputable def weightedDrop [Fintype E] (G : Graph V E) :
    (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun f := WithLp.toLp 2 fun e => Real.sqrt (G e).weight * (G e).drop f
  map_add' f g := by
    ext e
    change Real.sqrt (G e).weight * (G e).drop (f + g) = _
    rcases h : G e with ⟨a, b, w, hw⟩
    cases a <;> cases b <;> simp [h, Wire.drop, Endpoint.variation, Pi.add_apply] <;> ring
  map_smul' t f := by
    ext e
    change Real.sqrt (G e).weight * (G e).drop (t • f) = _
    rcases h : G e with ⟨a, b, w, hw⟩
    cases a <;> cases b <;> simp [h, Wire.drop, Endpoint.variation, Pi.smul_apply] <;> ring

private noncomputable def weightedStep [Fintype E] (G : Graph V E) (u : V → ℝ) :
    EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun e => Real.sqrt (G e).weight * (G e).step u

private theorem weightedStep_add [Fintype E] (G : Graph V E) (u : V → ℝ) :
    weightedStep G u = weightedStep G 0 + weightedDrop G u := by
  ext e
  have h := (G e).step_perturb 0 u 1
  simp only [Pi.zero_apply, zero_add, one_mul] at h
  change Real.sqrt _ * (G e).step u = Real.sqrt _ * (G e).step 0 + Real.sqrt _ * (G e).drop u
  rw [h, mul_add]

private theorem inner_weightedStep_drop [Fintype E] (G : Graph V E) (u f : V → ℝ) :
    inner ℝ (weightedStep G u) (weightedDrop G f) = firstVariation G u f := by
  rw [show weightedDrop G f = WithLp.toLp 2
    (fun e => Real.sqrt (G e).weight * (G e).drop f) from rfl]
  unfold weightedStep firstVariation
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.star_apply, star_trivial]
  calc
    _ = (Real.sqrt (G e).weight) ^ 2 * (G e).step u * (G e).drop f := by ring
    _ = _ := by rw [Real.sq_sqrt (G e).weight_nonneg]

private theorem inner_weightedDrop [Fintype E] (G : Graph V E) (f g : V → ℝ) :
    inner ℝ (weightedDrop G f) (weightedDrop G g) = form G f g := by
  change inner ℝ (WithLp.toLp 2 (fun e => Real.sqrt (G e).weight * (G e).drop f))
    (WithLp.toLp 2 (fun e => Real.sqrt (G e).weight * (G e).drop g)) = _
  unfold form
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.star_apply, star_trivial]
  calc
    _ = (Real.sqrt (G e).weight) ^ 2 * (G e).drop f * (G e).drop g := by ring
    _ = _ := by rw [Real.sq_sqrt (G e).weight_nonneg]

/-- The affine set of weighted edge steps admits a least-squares projection,
even if some free components have no fixed endpoint. -/
theorem exists_harmonic [Fintype E] (G : Graph V E) : ∃ u, IsHarmonic G u := by
  let K := LinearMap.range (weightedDrop G)
  let p := K.starProjection (-weightedStep G 0)
  have hp : p ∈ K := K.starProjection_apply_mem _
  obtain ⟨u, hu⟩ := hp
  refine ⟨u, fun f => ?_⟩
  have hf : weightedDrop G f ∈ K := ⟨f, rfl⟩
  have h := K.starProjection_inner_eq_zero (-weightedStep G 0) (weightedDrop G f) hf
  change inner ℝ (-weightedStep G 0 - p) (weightedDrop G f) = 0 at h
  rw [← inner_weightedStep_drop, weightedStep_add, show weightedDrop G u = p from hu]
  rw [show weightedStep G 0 + p = -(-weightedStep G 0 - p) by abel, inner_neg_left, h, neg_zero]

theorem form_sq_le [Fintype E] (G : Graph V E) (f g : V → ℝ) :
    form G f g ^ 2 ≤ variationEnergy G f * variationEnergy G g := by
  simpa only [← sq, inner_weightedDrop, form_self] using
    real_inner_mul_inner_self_le (weightedDrop G f) (weightedDrop G g)

theorem firstVariation_sq_le [Fintype E] (G : Graph V E) (u f : V → ℝ) :
    firstVariation G u f ^ 2 ≤ energy G u * variationEnergy G f := by
  have hself : inner ℝ (weightedStep G u) (weightedStep G u) = energy G u := by
    unfold weightedStep energy
    rw [EuclideanSpace.inner_toLp_toLp]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.star_apply, star_trivial]
    calc
      _ = (Real.sqrt (G e).weight) ^ 2 * (G e).step u ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (G e).weight_nonneg]
  simpa only [← sq, inner_weightedStep_drop, inner_weightedDrop, form_self, hself] using
    real_inner_mul_inner_self_le (weightedStep G u) (weightedDrop G f)

/-- A signed flow written as edge current divided by conductance. The
telescoping condition can be supplied by a path or a spread over grid paths. -/
def IsUnitFlow [Fintype E] (G : Graph V E) (coeff : E → ℝ) (a b : V) : Prop :=
  ∀ f : V → ℝ, f a - f b = ∑ e, (G e).weight * coeff e * (G e).drop f

/-- The flow cost bounds squared voltage differences in the common weak grid. -/
theorem drop_sq_le_flow [Fintype E] (G : Graph V E) {coeff : E → ℝ} {a b : V}
    (hflow : IsUnitFlow G coeff a b) (f : V → ℝ) :
    (f a - f b) ^ 2 ≤ (∑ e, (G e).weight * coeff e ^ 2) * variationEnergy G f := by
  let x : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => Real.sqrt (G e).weight * coeff e
  have hinner (c : E → ℝ) :
      inner ℝ x (WithLp.toLp 2 (fun e => Real.sqrt (G e).weight * c e)) =
        ∑ e, (G e).weight * coeff e * c e := by
    unfold x
    rw [EuclideanSpace.inner_toLp_toLp]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.star_apply, star_trivial]
    calc
      _ = (Real.sqrt (G e).weight) ^ 2 * coeff e * c e := by ring
      _ = _ := by rw [Real.sq_sqrt (G e).weight_nonneg]
  have hh := real_inner_mul_inner_self_le x (weightedDrop G f)
  have hxf : inner ℝ x (weightedDrop G f) = f a - f b := by
    rw [hflow f]
    exact hinner _
  have hxx : inner ℝ x x = ∑ e, (G e).weight * coeff e ^ 2 := by
    rw [show inner ℝ x x = _ from hinner coeff]
    exact Finset.sum_congr rfl fun e _ => by ring
  simpa only [← sq, hxf, hxx, inner_weightedDrop, form_self] using hh

theorem form_symm [Fintype E] (G : Graph V E) (f g : V → ℝ) :
    form G f g = form G g f := by
  rw [← inner_weightedDrop, ← inner_weightedDrop, real_inner_comm]

/-- Grounding means the only zero-energy homogeneous label is zero.
The geometry adapter can prove this by exhibiting paths to fixed endpoints. -/
def IsGrounded [Fintype E] (G : Graph V E) : Prop :=
  ∀ f, variationEnergy G f = 0 → f = 0

/-- Reachability from any fixed endpoint by positive-conductance wires. -/
inductive GroundReach (G : Graph V E) : Endpoint V → Prop
  | fixed (value : ℝ) : GroundReach G (.fixed value)
  | tail (e : E) (hpos : 0 < (G e).weight) (h : GroundReach G (G e).head) :
      GroundReach G (G e).tail
  | head (e : E) (hpos : 0 < (G e).weight) (h : GroundReach G (G e).tail) :
      GroundReach G (G e).head

theorem isGrounded_of_groundReach [Fintype E] (G : Graph V E)
    (hG : ∀ v : V, GroundReach G (.free v)) : IsGrounded G := by
  intro f hf
  have hd (e : E) (he : 0 < (G e).weight) :
      (G e).tail.variation f = (G e).head.variation f := by
    have hsingle : (G e).weight * (G e).drop f ^ 2 ≤ variationEnergy G f :=
      Finset.single_le_sum (fun i _ => mul_nonneg (G i).weight_nonneg (sq_nonneg ((G i).drop f)))
        (Finset.mem_univ e)
    rw [hf] at hsingle
    have hzero : (G e).weight * (G e).drop f ^ 2 = 0 :=
      le_antisymm hsingle (mul_nonneg he.le (sq_nonneg _))
    have hsq := (mul_eq_zero.mp hzero).resolve_left he.ne'
    have hdrop : (G e).drop f = 0 := by simpa only [pow_two, mul_self_eq_zero] using hsq
    exact sub_eq_zero.mp hdrop
  have hz (x : Endpoint V) (hx : GroundReach G x) : x.variation f = 0 := by
    induction hx with
    | fixed _ => rfl
    | tail e he _ ih => exact (hd e he).trans ih
    | head e he _ ih => exact (hd e he).symm.trans ih
  funext v
  exact hz (.free v) (hG v)


theorem form_eq_of_row_eq [Fintype V] [Fintype E] (G : Graph V E) [DecidableEq V]
    (f : V → ℝ) (load : (V → ℝ) →ₗ[ℝ] ℝ)
    (hrows : ∀ x, form G f (Pi.single x 1) = load (Pi.single x 1)) (g : V → ℝ) :
    form G f g = load g := by
  let L : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := form G f
      map_add' a b := by simp only [← inner_weightedDrop, map_add, inner_add_right]
      map_smul' t a := by
        simp only [← inner_weightedDrop, map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hL : L = load := by
    ext x
    exact hrows x
  exact LinearMap.congr_fun hL g

/-- The homogeneous Euler system is solvable for any linear load on a
finite grounded network. -/
theorem exists_response [Fintype V] [Fintype E] (G : Graph V E)
    (hG : IsGrounded G) (load : (V → ℝ) →ₗ[ℝ] ℝ) :
    ∃ f, IsResponse G load f := by
  classical
  let M : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f x => form G f (Pi.single x 1)
      map_add' a b := by
        ext x
        simp only [← inner_weightedDrop, map_add, inner_add_left, Pi.add_apply]
      map_smul' t a := by
        ext x
        simp only [← inner_weightedDrop, map_smul, real_inner_smul_left, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul] }
  have hker : LinearMap.ker M = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 ?_
    intro f hf
    apply hG f
    rw [← form_self]
    refine form_eq_of_row_eq G f 0 ?_ f
    intro x
    exact congrFun hf x
  have hsurj := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  obtain ⟨f, hf⟩ := hsurj (fun x => load (Pi.single x 1))
  exact ⟨f, form_eq_of_row_eq G f load (congrFun hf)⟩

theorem exists_unitCurrent [Fintype V] [Fintype E] (G : Graph V E)
    (hG : IsGrounded G) (a b : V) : ∃ f, IsUnitCurrent G a b f := by
  let load : (V → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) a -
      LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) b
  obtain ⟨f, hf⟩ := exists_response G hG load
  refine ⟨f, fun g => ?_⟩
  simpa only [load, LinearMap.sub_apply, LinearMap.proj_apply] using hf g

/-- Canonical voltage for a unit current on a grounded graph. -/
noncomputable def unitVoltage [Fintype V] [Fintype E] (G : Graph V E)
    (hG : IsGrounded G) (a b : V) : V → ℝ :=
  (exists_unitCurrent G hG a b).choose

theorem unitVoltage_isUnitCurrent [Fintype V] [Fintype E] (G : Graph V E)
    (hG : IsGrounded G) (a b : V) : IsUnitCurrent G a b (unitVoltage G hG a b) :=
  (exists_unitCurrent G hG a b).choose_spec

noncomputable def effectiveResistance [Fintype V] [Fintype E] (G : Graph V E)
    (hG : IsGrounded G) (a b : V) : ℝ :=
  variationEnergy G (unitVoltage G hG a b)

theorem exists_groundCurrent [Fintype V] [Fintype E] (G : Graph V E)
    (hG : IsGrounded G) (a : V) : ∃ f, IsResponse G (fun g => g a) f := by
  let load : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) a
  obtain ⟨f, hf⟩ := exists_response G hG load
  exact ⟨f, fun g => hf g⟩


theorem IsUnitCurrent.drop_sq_le [Fintype E] {G : Graph V E} {a b : V} {f : V → ℝ}
    (hf : IsUnitCurrent G a b f) (g : V → ℝ) :
    (g a - g b) ^ 2 ≤ variationEnergy G f * variationEnergy G g := by
  have he : form G f g = g a - g b := hf g
  rw [← he]
  exact form_sq_le G f g

theorem IsUnitCurrent.reciprocity [Fintype E] {G : Graph V E} {a b c d : V} {f g : V → ℝ}
    (hf : IsUnitCurrent G a b f) (hg : IsUnitCurrent G c d g) :
    g a - g b = f c - f d := by
  have h₁ : form G f g = g a - g b := hf g
  have h₂ : form G g f = f c - f d := hg f
  rw [← h₁, ← h₂, form_symm]

theorem IsUnitCurrent.resistance_le_flow [Fintype E] {G : Graph V E} {a b : V}
    {f : V → ℝ} {coeff : E → ℝ} (hf : IsUnitCurrent G a b f) (hflow : IsUnitFlow G coeff a b) :
    variationEnergy G f ≤ ∑ e, (G e).weight * coeff e ^ 2 := by
  have h := drop_sq_le_flow G hflow f
  rw [← hf.energy_eq] at h
  have hn := variationEnergy_nonneg G f
  rcases eq_or_lt_of_le hn with hz | hp
  · rw [← hz]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (G e).weight_nonneg (sq_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hp

end Lorentz.Network
