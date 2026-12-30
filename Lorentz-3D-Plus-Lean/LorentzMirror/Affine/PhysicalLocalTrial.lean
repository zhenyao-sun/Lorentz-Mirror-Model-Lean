import LorentzMirror.Affine.DepthComparison
import LorentzMirror.Moments.PhysicalJumpDisplacement
import LorentzMirror.Affine.PhysicalBondScore

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork

private theorem abs_outMean_le {I T E : Type*} [Fintype E]
    (G : DirectedNetwork I T E) (a : E → ℝ) (x : I) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ e, G.tail e = .inl x → |a e| ≤ u) : |G.outMean a x| ≤ u := by
  have hcard : G.outDegree x = (Fintype.card (Outgoing G x) : ℝ) := by
    change G.outFlux (fun _ => 1) x = _
    rw [outFlux_eq_sum_outgoing]
    simp
  rw [outMean,outFlux_eq_sum_outgoing,hcard,abs_div]
  rw [abs_of_nonneg (a := (Fintype.card (Outgoing G x) : ℝ)) (by positivity)]
  by_cases hzero : Fintype.card (Outgoing G x) = 0
  · simp [hzero,hu]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hzero)).mpr
    calc
      _ ≤ ∑ e : Outgoing G x, |a e.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Outgoing G x, u := Finset.sum_le_sum fun e _ => h e.val e.property
      _ = _ := by simp [mul_comm]

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (O : V.Orientation ω core)

local notation "G" => V.directed ω core O
local notation "inc₀" => fun i p e => p * V.displacement ω core O i e

/-- Membership uses the actual coordinates of the core vertex. -/
def coreInBox (center : Site d) (R : ℝ) (x : V.Interior ω core) : Prop :=
  ∀ j, |(x.val.val j : ℝ) - center j| ≤ R

/-- A local diameter cap only concerns arrows that depart from the
indicated window. No restrictions are made on the rest of the box. -/
def localJumpCap (center : Site d) (R D : ℝ) : Prop :=
  ∀ (e : V.Arrow ω core O) (x : V.Interior ω core),
    (G).tail e = .inl x → coreInBox V ω core center R x →
      (V.jumpSiteDiameter ω core e.val : ℝ) + 2 ≤ D

theorem coreInBox_of_jump (center : Site d) {R D : ℝ}
    (e : V.Arrow ω core O) (x y : V.Interior ω core)
    (ht : (G).tail e = .inl x) (hh : (G).head e = .inl y)
    (hx : coreInBox V ω core center R x) (hD : (V.jumpSiteDiameter ω core e.val : ℝ) + 2 ≤ D) :
    coreInBox V ω core center (R+D) y := by
  intro j
  have h := (V.abs_displacement_le_jumpSiteDiameter ω core O j e).trans hD
  rw [Moments.CutVolume.displacement, gradient, ht, hh] at h
  change |(y.val.val j : ℝ) - x.val.val j| ≤ D at h
  calc
    _ = |((y.val.val j : ℝ) - x.val.val j) + ((x.val.val j : ℝ)-center j)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [h,hx j])

/-- Over the actual directed graph, the kth trial value needs only a
radius kD expansion of the starting window. Killed transitions at
terminals average zero and introduce no unobserved jumps. -/
theorem abs_trial_local (center : Site d) (axis : Fin d) {p D : ℝ} (hp : 0 ≤ p) (hD : 0 ≤ D) :
    ∀ (k : ℕ) (R : ℝ) (x : V.Interior ω core),
      coreInBox V ω core center R x →
      localJumpCap V ω core O center (R+k*D) D →
      |trial (G) (inc₀ axis p) k x| ≤ (k : ℝ)*(p*D) := by
  intro k
  induction k with
  | zero =>
    intro R x hx _
    simp [trial]
  | succ k ih =>
    intro R x hx hcap
    have hall (e) (he : (G).tail e = .inl x) :
        (V.jumpSiteDiameter ω core e.val : ℝ) + 2 ≤ D :=
      hcap e x he (fun j => (hx j).trans (le_add_of_nonneg_right (by positivity)))
    have hstep : |drift (G) (inc₀ axis p) x| ≤ p*D := by
      apply abs_outMean_le _ _ _ _ (mul_nonneg hp hD)
      intro e he
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left ((V.abs_displacement_le_jumpSiteDiameter ω core O axis e).trans
        (hall e he)) hp
    have hnext : |killed (G) (trial (G) (inc₀ axis p) k) x| ≤ (k : ℝ)*(p*D) := by
      apply abs_outMean_le _ _ _ _ (by positivity)
      intro e he
      change |zeroExtend (trial (G) (inc₀ axis p) k) ((G).head e)| ≤ _
      cases hh : (G).head e with
      | inr t => simp [zeroExtend]; positivity
      | inl y =>
        change |trial (G) (inc₀ axis p) k y| ≤ _
        apply ih (R+D) y (coreInBox_of_jump V ω core O center e x y he hh hx (hall e he))
        have hEq : R + D + (k : ℝ)*D = R + ((k+1 : ℕ) : ℝ)*D := by push_cast; ring
        rwa [hEq]
    change |drift (G) (inc₀ axis p) x+killed (G) (trial (G) (inc₀ axis p) k) x| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add hstep hnext).trans_eq (by push_cast; ring))

/-- The two sites of the specified crossing are within the jump
diameter, plus two elementary steps, of its actual head. -/
theorem crossing_head_in_localBox (z : Crossing V ω core O)
    (y : V.Interior ω core) (hy : (G).head z.1.val = .inl y) :
    coreInBox V ω core (positiveBond V ω core O z).1.val
      ((V.jumpSiteDiameter ω core z.1.val.val : ℝ)+2) y := by
  let e := z.1.val.val
  let A := V.alternating ω core
  let k : Fin (A.length e) := ⟨A.length e-1,by have := A.length_pos e; omega⟩
  let u := V.dartSite (V.route ω core e k)
  have hx : V.dartSite (V.reverseJump ω core e).val.val = y.val.val := by
    change V.activeTail ω core (V.reverseJump ω core e) = .inl y at hy
    unfold Moments.CutVolume.activeTail at hy
    split at hy
    · rename_i v hv
      have hm : v = y.val := congrArg Subtype.val (Sum.inl.inj hy)
      change V.endpoint (V.reverseJump ω core e).val.val = .inl v at hv
      cases hd : (V.reverseJump ω core e).val.val with
      | inl a =>
        have hEq : (Sum.inl a.1 : V.Vertex) = .inl v := by
          simpa [Moments.CutVolume.endpoint,hd] using hv
        exact congrArg Subtype.val ((Sum.inl.inj hEq).trans hm)
      | inr t => simp [Moments.CutVolume.endpoint,hd] at hv
    · contradiction
  intro j
  let v := (departure V ω core O z).1.val
  let w := (arrival V ω core O z).1.val
  have hd : V.dartSite (V.route ω core e z.2) = v := by
    rw [show V.route ω core e z.2 = .inl (departure V ω core O z) from route_eq_departure V ω core O z]
    rfl
  have hbd : |(u j : ℝ) - v j| ≤ (V.jumpSiteDiameter ω core e : ℝ) := by
    have hf : (u j - v j).toNat ≤ V.jumpSiteDiameter ω core e := by
      rw [← hd]
      exact Finset.le_sup (f := fun t : Fin (A.length e) × Fin (A.length e) × Fin d =>
        (V.dartSite (V.route ω core e t.2.1) t.2.2 - V.dartSite (V.route ω core e t.1) t.2.2).toNat)
        (Finset.mem_univ (z.2,k,j))
    have hb : (v j - u j).toNat ≤ V.jumpSiteDiameter ω core e := by
      rw [← hd]
      exact Finset.le_sup (f := fun t : Fin (A.length e) × Fin (A.length e) × Fin d =>
        (V.dartSite (V.route ω core e t.2.1) t.2.2 - V.dartSite (V.route ω core e t.1) t.2.2).toNat)
        (Finset.mem_univ (k,z.2,j))
    rw [abs_le]
    exact ⟨by exact_mod_cast (show -(V.jumpSiteDiameter ω core e : ℤ) ≤ u j-v j by omega),
      by exact_mod_cast (show u j-v j ≤ (V.jumpSiteDiameter ω core e : ℤ) by omega)⟩
  have hfinal : |(y.val.val j : ℝ) - u j| ≤ 1 := by
    have h := V.jumpSite_step_bounds ω core e j k
    change u j - 1 ≤ V.dartSite (A.step^[k.val+1] e.val).val j ∧ _ at h
    have hk : k.val+1 = A.length e := by dsimp [k]; have := A.length_pos e; omega
    rw [hk] at h
    change u j - 1 ≤ V.dartSite (V.reverseJump ω core e).val.val j ∧
      V.dartSite (V.reverseJump ω core e).val.val j ≤ u j+1 at h
    rw [hx] at h
    rw [abs_le]
    exact ⟨by exact_mod_cast (show (-1 : ℤ) ≤ y.val.val j-u j by omega),
      by exact_mod_cast (show y.val.val j-u j ≤ (1 : ℤ) by omega)⟩
  have hstep : |(v j : ℝ) - w j| ≤ 1 := by
    have h := route_cross_eq_arrival V ω core O z
    have hn : ¬ V.IsTerminated (departure V ω core O z) := by
      intro hn
      simp [Moments.CutVolume.cross,hn] at h
    rw [Moments.CutVolume.cross, dite_eq_right hn, Sum.inl.injEq] at h
    have he := congrArg (fun x : V.PortAt => x.1.val j) h
    change v j + (departure V ω core O z).2.displacement j = w j at he
    rw [← he]
    by_cases hj : j = (departure V ω core O z).2.1 <;>
      cases hb : (departure V ω core O z).2.2 <;>
      simp [Port.displacement,hj,hb]
  change |(y.val.val j : ℝ) - (positiveBond V ω core O z).1.val j| ≤ _
  unfold positiveBond
  split
  · change |(y.val.val j : ℝ) - v j| ≤ _
    have h := abs_add_le ((y.val.val j : ℝ)-u j) ((u j : ℝ)-v j)
    rw [sub_add_sub_cancel] at h
    linarith only [h,hfinal,hbd]
  · change |(y.val.val j : ℝ) - w j| ≤ _
    have h := abs_add_le ((y.val.val j : ℝ)-u j + ((u j : ℝ)-v j)) ((v j : ℝ)-w j)
    have h' := abs_add_le ((y.val.val j : ℝ)-u j) ((u j : ℝ)-v j)
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at h
    rw [sub_add_sub_cancel] at h'
    linarith only [h,h',hfinal,hbd,hstep]

/-- On every sample, a physical bond score only depends on a
controlled jump neighbourhood. A bond with no regular passage
contributes zero, even when the exploration coupling fails. -/
theorem abs_bondScore_local (axis : Fin d) (p D : ℝ) (hp : 0 ≤ p) (hD : 0 ≤ D)
    (K : ℕ) (x : V.PortAt)
    (hcross : ∀ z : Crossing V ω core O, positiveBond V ω core O z = x →
      (V.jumpSiteDiameter ω core z.1.val.val : ℝ) + 2 ≤ D)
    (hcap : localJumpCap V ω core O x.1.val (D+(K : ℝ)*D) D) :
    |bondScore V ω core O ((G).fluxWeight (inc₀ axis p) (trial (G) (inc₀ axis p) K)) x| ≤
      ((K : ℝ)+1/2)*(p*D) := by
  by_cases h : ∃ z : Crossing V ω core O, positiveBond V ω core O z = x
  · obtain ⟨z,rfl⟩ := h
    rw [bondScore_of_crossing,abs_mul]
    have hs : |crossingSign V ω core O z| = 1 := by unfold crossingSign; split <;> norm_num
    rw [hs,one_mul]
    have hreg : ¬ (G).HasTerminal z.1.val := by
      simpa only [regularEdges,Finset.mem_filter,Finset.mem_univ,true_and] using z.1.property
    have hy : ∃ y, (G).head z.1.val = .inl y := by
      cases ht : (G).head z.1.val with
      | inl y => exact ⟨y,rfl⟩
      | inr t => exact (hreg (Or.inr ⟨t,ht⟩)).elim
    obtain ⟨y,hy⟩ := hy
    have hd := hcross z rfl
    have hnear := crossing_head_in_localBox V ω core O z y hy
    have htrial := abs_trial_local V ω core O (positiveBond V ω core O z).1.val axis hp hD K D y
      (fun j => (hnear j).trans hd) hcap
    have hinc := (V.abs_displacement_le_jumpSiteDiameter ω core O axis z.1.val).trans hd
    have hinc' : |p * V.displacement ω core O axis z.1.val / 2| ≤ p*D/2 := by
      rw [abs_div,abs_mul,abs_of_nonneg hp]
      norm_num
      linarith [mul_le_mul_of_nonneg_left hinc hp]
    unfold fluxWeight
    rw [hy]
    change |p * V.displacement ω core O axis z.1.val / 2 + trial (G) (inc₀ axis p) K y| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add hinc' htrial).trans_eq (by ring))
  · have hz : bondScore V ω core O ((G).fluxWeight (inc₀ axis p) (trial (G) (inc₀ axis p) K)) x = 0 := by
      unfold bondScore
      exact Finset.sum_eq_zero fun z _ => if_neg (fun hz => h ⟨z,hz⟩)
    rw [hz,abs_zero]
    positivity

end CutVolume
end LorentzMirror.Affine
