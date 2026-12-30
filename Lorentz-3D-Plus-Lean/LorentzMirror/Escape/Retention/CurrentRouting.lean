import LorentzMirror.Escape.Retention.CurrentEnergy
import Mathlib.Analysis.Real.Sqrt

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] (tail head : E → V)

/-- A route in a graph with one orientation fixed for each edge. A route
may traverse an edge against that fixed orientation. -/
inductive CurrentRoute : V → V → Type _
  | nil (x : V) : CurrentRoute x x
  | forward (e : E) {z : V} : CurrentRoute (head e) z → CurrentRoute (tail e) z
  | backward (e : E) {z : V} : CurrentRoute (tail e) z → CurrentRoute (head e) z

namespace CurrentRoute

variable {tail head}
variable {x z : V}

def edges : {x z : V} → CurrentRoute tail head x z → List E
  | _,_,.nil _ => []
  | _,_,.forward e r => e :: edges r
  | _,_,.backward e r => e :: edges r

noncomputable def unit : {x z : V} → CurrentRoute tail head x z → E → ℝ
  | _,_,.nil _,_ => 0
  | _,_,.forward e r,a => (if a = e then 1 else 0) + unit r a
  | _,_,.backward e r,a => (if a = e then -1 else 0) + unit r a

def castStart {x' : V} (h : x = x') (r : CurrentRoute tail head x z) :
    CurrentRoute tail head x' z := h ▸ r

def castEnd {z' : V} (h : z = z') (r : CurrentRoute tail head x z) :
    CurrentRoute tail head x z' := h ▸ r

omit [Fintype E] in
@[simp] theorem edges_castStart {x' : V} (h : x = x') (r : CurrentRoute tail head x z) :
    (castStart h r).edges = r.edges := by cases h; rfl

omit [Fintype E] in
@[simp] theorem edges_castEnd {z' : V} (h : z = z') (r : CurrentRoute tail head x z) :
    (castEnd h r).edges = r.edges := by cases h; rfl

theorem unit_eq_zero_of_notMem (r : CurrentRoute tail head x z) {a : E}
    (ha : a ∉ r.edges) : r.unit a = 0 := by
  induction r with
  | nil _ => rfl
  | forward e r ih =>
    simp only [edges, List.mem_cons, not_or] at ha
    simp [unit, ha.1, ih ha.2]
  | backward e r ih =>
    simp only [edges, List.mem_cons, not_or] at ha
    simp [unit, ha.1, ih ha.2]

private theorem divergence_add (f g : E → ℝ) (v : V) :
    currentDivergence tail head (fun e => f e + g e) v =
      currentDivergence tail head f v + currentDivergence tail head g v := by
  unfold currentDivergence
  simp_rw [ite_add_zero]
  simp only [Finset.sum_add_distrib]
  ring

private theorem divergence_atom (a : E) (m : ℝ) (v : V) :
    currentDivergence tail head (fun e => if e = a then m else 0) v =
      (if tail a = v then m else 0) - (if head a = v then m else 0) := by
  have hs (f : E → V) :
      (∑ e, if f e = v then (if e = a then m else 0) else 0) =
        if f a = v then m else 0 := by
    calc
      _ = ∑ e, if e = a then (if f a = v then m else 0) else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : e = a
        · subst e
          simp
        · simp [h]
      _ = _ := by simp
  unfold currentDivergence
  rw [hs tail, hs head]

/-- The route transfers one unit from its first vertex to its last vertex. -/
theorem divergence_unit (r : CurrentRoute tail head x z) (v : V) :
    currentDivergence tail head r.unit v = (if x = v then 1 else 0) - (if z = v then 1 else 0) := by
  induction r with
  | nil _ => simp [unit, currentDivergence]
  | forward a _ ih =>
    simp only [unit, divergence_add, divergence_atom, ih]
    ring
  | backward a _ ih =>
    simp only [unit, divergence_add, divergence_atom, ih]
    split_ifs <;> ring

/-- For an edge-simple route its signed unit current has squared norm
equal to its length. -/
theorem unit_energy (r : CurrentRoute tail head x z) (hs : r.edges.Nodup) :
    ∑ e, (r.unit e)^2 = r.edges.length := by
  induction r with
  | nil _ => simp [unit, edges]
  | forward a r ih =>
    have hn := List.nodup_cons.mp (by simpa only [edges] using hs : (a :: r.edges).Nodup)
    have hz := r.unit_eq_zero_of_notMem hn.1
    have hcalc (e : E) : ((CurrentRoute.forward a r).unit e)^2 =
        (if e = a then 1 else 0) + (r.unit e)^2 := by
      by_cases he : e = a
      · subst e
        simp [unit, hz]
      · simp [unit, he]
    simp_rw [hcalc]
    rw [Finset.sum_add_distrib, ih hn.2]
    simp [edges, Nat.cast_add, add_comm]
  | backward a r ih =>
    have hn := List.nodup_cons.mp (by simpa only [edges] using hs : (a :: r.edges).Nodup)
    have hz := r.unit_eq_zero_of_notMem hn.1
    have hcalc (e : E) : ((CurrentRoute.backward a r).unit e)^2 =
        (if e = a then 1 else 0) + (r.unit e)^2 := by
      by_cases he : e = a
      · subst e
        simp [unit, hz]
      · simp [unit, he]
    simp_rw [hcalc]
    rw [Finset.sum_add_distrib, ih hn.2]
    simp [edges, Nat.cast_add, add_comm]


section Transport

variable {I : Type*} [Fintype I] {source target : I → V}
  (route : ∀ i, CurrentRoute tail head (source i) (target i)) (mass : I → ℝ)

/-- Send each signed mass along its own route. -/
noncomputable def routedCurrent (e : E) : ℝ :=
  ∑ i, mass i * (route i).unit e

/-- The divergence of a transported current has the original source and
target masses, independently of the selected routes. -/
theorem routedCurrent_divergence (v : V) :
    currentDivergence tail head (routedCurrent route mass) v =
      (∑ i, if source i = v then mass i else 0) -
        ∑ i, if target i = v then mass i else 0 := by
  unfold routedCurrent currentDivergence
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset E))]
  calc
    _ = ∑ i, mass i * currentDivergence tail head (route i).unit v := by
      simp only [currentDivergence, mul_sub, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_sub_distrib]
    _ = _ := by
      simp only [divergence_unit, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]

/-- Rerouting a finite collection of currents along edge-simple detours
costs the sum of the squared masses times their lengths and the maximum
number of routes sharing a nonzero edge. -/
theorem routedCurrent_energy (K : ℕ) (hSimple : ∀ i, (route i).edges.Nodup)
    (hOverlap : ∀ e, (Finset.univ.filter fun i => mass i * (route i).unit e ≠ 0).card ≤ K) :
    ∑ e, (routedCurrent route mass e)^2 ≤
      (K : ℝ) * ∑ i, (mass i)^2 * (route i).edges.length := by
  apply (current_superposition_energy (fun i e => mass i * (route i).unit e) K hOverlap).trans
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow, ← Finset.mul_sum, unit_energy (route i) (hSimple i)]


/-- Transferring total mass over routes of length at most `N` costs at
most `N` times the square of that total mass, even when all routes
share edges. This is the correction estimate for redistributed mass
at a deleted child. -/
theorem routedCurrent_energy_mass (N : ℕ) (hm : ∀ i, 0 ≤ mass i)
    (hSimple : ∀ i, (route i).edges.Nodup) (hLen : ∀ i, (route i).edges.length ≤ N) :
    ∑ e, (routedCurrent route mass e)^2 ≤ (N : ℝ) * (∑ i, mass i)^2 := by
  have he (e : E) : (routedCurrent route mass e)^2 ≤
      (∑ i, mass i) * ∑ i, mass i * ((route i).unit e)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun i => Real.sqrt (mass i)) (fun i => Real.sqrt (mass i) * (route i).unit e)
    have hs (i : I) : (Real.sqrt (mass i))^2 = mass i := Real.sq_sqrt (hm i)
    have hleft (i : I) :
        Real.sqrt (mass i) * (Real.sqrt (mass i) * (route i).unit e) =
          mass i * (route i).unit e := by rw [← mul_assoc, ← pow_two, hs]
    simpa only [routedCurrent,hleft,hs,mul_pow] using hc
  calc
    _ ≤ ∑ e, (∑ i, mass i) * ∑ i, mass i * ((route i).unit e)^2 :=
      Finset.sum_le_sum (fun e _ => he e)
    _ = (∑ i, mass i) * ∑ i, mass i * (route i).edges.length := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, (route i).unit_energy (hSimple i)]
    _ ≤ (∑ i, mass i) * ∑ i, mass i * (N : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
        (Finset.sum_nonneg fun i _ => hm i)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLen i) (hm i)
    _ = _ := by rw [← Finset.sum_mul]; ring


/-- Signed route masses satisfy the same squared total-variation bound.
This form is convenient when the orientation of each original edge
was fixed independently of the current. -/
theorem routedCurrent_energy_absMass (N : ℕ)
    (hSimple : ∀ i, (route i).edges.Nodup) (hLen : ∀ i, (route i).edges.length ≤ N) :
    ∑ e, (routedCurrent route mass e)^2 ≤ (N : ℝ) * (∑ i, |mass i|)^2 := by
  let g (i : I) := Real.sqrt |mass i|
  let f (i : I) := if 0 ≤ mass i then g i else -(g i)
  have hg (i : I) : (g i)^2 = |mass i| := Real.sq_sqrt (abs_nonneg _)
  have hf (i : I) : (f i)^2 = |mass i| := by
    by_cases h : 0 ≤ mass i <;> simp [f,h,hg]
  have hfg (i : I) : f i * g i = mass i := by
    by_cases h : 0 ≤ mass i
    · rw [show f i = g i by simp [f,h], ← pow_two,hg,abs_of_nonneg h]
    · rw [show f i = -(g i) by simp [f,h],neg_mul,← pow_two,hg,abs_of_neg (lt_of_not_ge h),neg_neg]
  have he (e : E) : (routedCurrent route mass e)^2 ≤
      (∑ i, |mass i|) * ∑ i, |mass i| * ((route i).unit e)^2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      g (fun i => f i * (route i).unit e)
    have hleft (i : I) : g i * (f i * (route i).unit e) = mass i * (route i).unit e := by
      rw [← mul_assoc,mul_comm (g i) (f i),hfg]
    simpa only [routedCurrent,hleft,hf,hg,mul_pow] using hc
  calc
    _ ≤ ∑ e, (∑ i, |mass i|) * ∑ i, |mass i| * ((route i).unit e)^2 :=
      Finset.sum_le_sum fun e _ => he e
    _ = (∑ i, |mass i|) * ∑ i, |mass i| * (route i).edges.length := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum,(route i).unit_energy (hSimple i)]
    _ ≤ (∑ i, |mass i|) * ∑ i, |mass i| * (N : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLen i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

end Transport

end CurrentRoute

end LorentzMirror.Retention
