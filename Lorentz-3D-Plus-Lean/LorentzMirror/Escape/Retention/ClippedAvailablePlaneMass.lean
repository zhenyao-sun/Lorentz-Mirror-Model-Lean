import LorentzMirror.Escape.Retention.ClippedSelectedFaultMass
import LorentzMirror.Escape.Retention.ClippedTurnSource
import LorentzMirror.Escape.Retention.ClippedPaidFlightEncoding
import LorentzMirror.Escape.Retention.ClippedSelectedSurvivors

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The next probe starts in an available box, while the actual
fresh exterior still contains every erased box. Each available
box keeps its own specified plane frame. -/
noncomputable def selectedAvailableMass {B k : ℕ} (p : ℝ)
    (available : Finset I) (axis : I → Fin k ⊕ Bool ≃ Fin d) (N R : ℕ)
    (start : I → Fin B × Fin B → FlightVelocity width) (y : FlightVelocity width) : ℝ :=
  ∑ j ∈ available, (1/(available.card : ℝ)) * ∑ u, (1/(B : ℝ)^2) *
    report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j u) y

private theorem wordPayoff_of_dead (p : ℝ) {x : FlightVelocity width}
    {w : List (Port d)} (hw : report.exteriorLinks.wordArrival w x = none)
    (reward : FlightVelocity width → ℝ) :
    report.exteriorLinks.wordPayoff p reward w x = 0 := by
  induction w generalizing x with
  | nil => cases hw
  | cons b w ih =>
      cases hm : report.exteriorLinks.move (x.1,b) with
      | none => simp [wordPayoff,hm]
      | some next =>
          simp only [wordArrival,hm,Option.bind_some] at hw
          simp [wordPayoff,hm,ih hw]

/-- A plane in a different box contributes exactly zero at the
early clock even when its specified coordinate frame differs. -/
theorem selectedArrivalMass_other_box_zero {k B : ℕ}
    (origin : I → Site d) (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (p : ℝ) (desired : Fin (k+1) ↪ Fin d) (N R : ℕ) (hR : R ≤ B)
    (j : I) (x y : FlightVelocity width) (hy : y.1.1 ≠ j)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0) :
    report.selectedArrivalMass p desired N R x y = 0 := by
  unfold selectedArrivalMass
  apply Finset.sum_eq_zero
  intro u _
  split
  · cases hu : report.exteriorLinks.wordArrival u.ports x with
    | none => exact report.wordPayoff_of_dead p hu _
    | some z =>
        have he := report.wordArrival_earlyEnvelope origin B hface j 0 u.ports x z
          (by simpa using hR) hx hu
        have hne : z ≠ y := fun h => hy (h ▸ he.1)
        rw [report.wordPayoff_factor_at_arrival _ _ _ _ _ hu]
        simp [hne]
  · rfl

/-- Starting from the available subset costs its own inverse
cardinality and does not restrict the erased geometry. The
specified planes may have different coordinate frames. -/
theorem selectedAvailableMass_atom_le {B k N R : ℕ}
    (origin : I → Site d) (available : Finset I) (hRB : R ≤ B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → FlightVelocity width)
    (hstart : ∀ j ∈ available, ∀ x,
      (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j ∈ available, ∀ x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame (axis j) ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j ∈ available, ∀ x, (start j x).2 = initial j) (y : FlightVelocity width) :
    report.selectedAvailableMass p available axis N R start y ≤
      ((1/(B : ℝ)^2)*(freshTransverseProb d p)^k)/(available.card : ℝ) := by
  classical
  have hzero (j : I) (hj : j ∈ available) (hn : j ≠ y.1.1) :
      (1/(available.card : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
        report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j x) y = 0 := by
    simp only [report.selectedArrivalMass_other_box_zero origin hface p _ N R hRB j _ _ hn.symm
      (hstart j hj _),mul_zero,Finset.sum_const_zero]
  unfold selectedAvailableMass
  by_cases hy : y.1.1 ∈ available
  · rw [Finset.sum_eq_single y.1.1 hzero (fun h => (h hy).elim)]
    have ha := report.selectedArrivalPlaneAtom_le (N := N) origin hRB hface hd hp (axis y.1.1)
      (initial y.1.1) y.1.1 (offset y.1.1) (start y.1.1) (hstart _ hy) (hsite _ hy) (hport _ hy) y
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring)
  · rw [Finset.sum_eq_zero (fun j hj => hzero j hj (fun he => hy (he ▸ hj)))]
    have ht := (transverseProb_mem hd ⟨hp.1.le,hp.2⟩).1
    positivity

theorem selectedAvailableMass_nonneg {B k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (available : Finset I) (axis : I → Fin k ⊕ Bool ≃ Fin d) (N R : ℕ)
    (start : I → Fin B × Fin B → FlightVelocity width) (y : FlightVelocity width) :
    0 ≤ report.selectedAvailableMass p available axis N R start y := by
  unfold selectedAvailableMass
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ => mul_nonneg (by positivity)
      (report.selectedArrivalMass_nonneg hp _ _ _ _ _))

theorem selectedAvailableMass_sum_le_one {B k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hB : 0 < B) (available : Finset I) (ha : available.Nonempty)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (N R : ℕ)
    (start : I → Fin B × Fin B → FlightVelocity width) :
    (∑ y, report.selectedAvailableMass p available axis N R start y) ≤ 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hI : 0 < (available.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  unfold selectedAvailableMass
  rw [Finset.sum_comm]
  have hswap (j : I) :
      (∑ y, (1/(available.card : ℝ)) * ∑ u : Fin B × Fin B, (1/(B : ℝ)^2) *
        report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j u) y) =
        (1/(available.card : ℝ)) * ∑ y, ∑ u : Fin B × Fin B, (1/(B : ℝ)^2) *
          report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j u) y :=
    (Finset.mul_sum ..).symm
  simp_rw [hswap]
  calc
    _ ≤ ∑ _ ∈ available, (1/(available.card : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_one _)
      rw [Finset.sum_comm]
      have hswap' (u : Fin B × Fin B) :
          (∑ y, (1/(B : ℝ)^2)*report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j u) y) =
            (1/(B : ℝ)^2)*∑ y, report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j u) y :=
        (Finset.mul_sum ..).symm
      simp_rw [hswap']
      calc
        _ ≤ ∑ _ : Fin B × Fin B, (1/(B : ℝ)^2) := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact (mul_le_mul_of_nonneg_left (report.selectedArrivalMass_sum_le_one hp
            (desiredAxes (axis j)) N R (start j u)) (by positivity)).trans_eq (mul_one _)
        _ = 1 := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
            nsmul_eq_mul,Nat.cast_mul]
          field_simp
    _ = 1 := by simp [nsmul_eq_mul,hI.ne']

/-- Late payoff with the actual available-box denominator and
the separate selection test for each plane specification. -/
noncomputable def selectedAvailableWeightedPayoff {B k : ℕ} (p : ℝ) (available : Finset I)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (N R s : ℕ) (start : I → Fin B × Fin B → FlightVelocity width)
    (reward : FlightVelocity width → ℝ) : ℝ :=
  ∑ j ∈ available, (1/(available.card : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
    ∑ u : ProbeWords d R, ∑ v : ProbeWords d s,
      if selectedProbeWord (start j x).2 u.ports N (desiredAxes (axis j)) then
        report.exteriorLinks.wordPayoff p reward (u.ports++v.ports) (start j x) else 0

theorem selectedAvailableWeightedPayoff_eq_propagate {B k : ℕ} (p : ℝ)
    (available : Finset I) (axis : I → Fin k ⊕ Bool ≃ Fin d)
    (N R s : ℕ) (start : I → Fin B × Fin B → FlightVelocity width)
    (reward : FlightVelocity width → ℝ) :
    report.selectedAvailableWeightedPayoff p available axis N R s start reward =
      ∑ y, (propagateMass (report.exteriorLinks.forwardMatrix p))^[s]
        (report.selectedAvailableMass p available axis N R start) y * reward y := by
  rw [← report.forward_mass_pairing]
  let f := (report.exteriorLinks.forwardApply p)^[s] reward
  unfold selectedAvailableWeightedPayoff selectedAvailableMass
  simp_rw [report.selectedArrivalMass_continue]
  change
    (∑ j ∈ available, (1/(available.card : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
      ∑ y, report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j x) y * f y) =
      ∑ y, (∑ j ∈ available, (1/(available.card : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
        report.selectedArrivalMass p (desiredAxes (axis j)) N R (start j x) y) * f y
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (FlightVelocity width)))
    (t := available)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


/-- The actual available-box atom bound applies through the
original fixed exterior. The single-plane atom and the actual
available denominator determine both late charges. -/
theorem selectedAvailableMass_late_charges_le {B k N R : ℕ}
    (origin : I → Site d) (available : Finset I) (hRB : R ≤ B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hBp : 1 ≤ (B : ℝ)*p)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → FlightVelocity width)
    (hstart : ∀ j ∈ available, ∀ x,
      (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j ∈ available, ∀ x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame (axis j) ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j ∈ available, ∀ x, (start j x).2 = initial j)
    (old : Finset (Σ j, ClippedGrid (width j))) (T W : ℕ) (hW : ∀ j i, width j i ≤ W) :
    let mass := report.selectedAvailableMass p available axis N R start
    let m := fun n => (propagateMass (report.exteriorLinks.forwardMatrix p))^[n] mass
    let cap := p^(k+2)/(available.card : ℝ)
    (∑ n ∈ Finset.range T, ∑ x ∈ old, ∑ v : Port d, m n (x,v)) +
      p*(∑ n ∈ Finset.range T, ∑ x ∈ Finset.univ.filter report.transversePivot,
        ∑ v : Port d, m n (x,v)) ≤
      (T : ℝ)*(old.card : ℝ)*(2*d : ℝ)*cap +
      p*((T : ℝ)*((Fintype.card I*(2*d)*W^(d-1) : ℕ) : ℝ)*(2*d : ℝ)*cap) := by
  intro mass m cap
  have ht := (transverseProb_mem hd ⟨hp.1.le,hp.2⟩).1
  have hscale := plane_atom_at_density_scale B k ht (freshTransverseProb_le_density hd hp.1.le) hBp
  have hcap (y : FlightVelocity width) : mass y ≤ cap :=
    (report.selectedAvailableMass_atom_le origin available hRB hface hd hp axis initial offset
      start hstart hsite hport y).trans (div_le_div_of_nonneg_right hscale (by positivity))
  have hc : 0 ≤ cap := div_nonneg (pow_nonneg hp.1.le _) (by positivity)
  exact add_le_add (report.exteriorLinks.fresh_previous_sites_visit_mass_le
    ⟨hp.1.le,hp.2⟩ old T mass cap hc hcap)
    (report.transversePivot_charge_le W hW ⟨hp.1.le,hp.2⟩ T mass cap hc hcap)


/-- The available plane mixture transfers stopped survivors to
the selected killed continuation, retaining the full exterior
and each box's actual plane specification. -/
theorem comparisonSelectedSurvivors_available_le {k B : ℕ}
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (available : Finset I) (axis : I → Fin k ⊕ Bool ≃ Fin d)
    (start : I → Fin B × Fin B → FlightVelocity width)
    (N R s : ℕ) (hs : 0 < s)
    (stop : I → Fin B × Fin B → List (Port d) → Prop)
    (hstop : ∀ j ∈ available, ∀ x (u : ProbeWords d R),
      ¬selectedProbeWord (start j x).2 u.ports N (desiredAxes (axis j)) →
      report.exteriorLinks.wordArrival u.ports (start j x) ≠ none →
      stop j x u.ports.reverse) :
    (∑ j ∈ available, (1/(available.card : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
      probePayoff (probeSafeKernel (physicalProbeFreshKernel report.exteriorLinks physical
        p (some ((start j x).1,(start j x).2.opposite))) (stop j x))
        (fun h => if (physicalProbeReplay report.exteriorLinks physical
          (some ((start j x).1,(start j x).2.opposite)) h).2 ≠ none then (1 : ℝ) else 0) (R+s) []) ≤
    report.selectedAvailableWeightedPayoff p available axis N R s start (fun _ => 1) := by
  unfold selectedAvailableWeightedPayoff
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact report.comparisonSelectedSurvivors_le physical hp (start j x) (desiredAxes (axis j)) N R s hs _
    (hstop j hj x)

/-- Having at least half of the boxes available changes the
actual mixed survival atom constant by a factor of two. -/
theorem selectedAvailableMass_survival_le [Nonempty I] {B k N R : ℕ}
    (origin : I → Site d) (available : Finset I) (ha : available.Nonempty)
    (hhalf : Fintype.card I ≤ 2*available.card) (hRB : R ≤ B)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p κ : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hκ : 0 < κ) (hBp : 1 ≤ (B : ℝ)*p)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → FlightVelocity width)
    (hstart : ∀ j ∈ available, ∀ x,
      (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j ∈ available, ∀ x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame (axis j) ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j ∈ available, ∀ x, (start j x).2 = initial j)
    (hwidth : ∀ j i, 0 < width j i) (hclip : ∀ j i, width j i ≤ 3*B)
    (arm : report.exteriorLinks.UnionArmedRows)
    (harms : ∀ j, κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ (arm.rows j).card) (m blocks : ℕ) :
    let α := (3 : ℝ)^(d-1)/κ
    let C := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*C*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, report.selectedAvailableMass p available axis N R start x *
      (report.exteriorLinks.forwardApply p)^[2*m*blocks] (fun _ => 1) x) ≤
      (1/2 : ℝ)^blocks * Real.sqrt (2*p^(k+2)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) := by
  have hB : 0 < B := by
    by_contra! he
    have he' : B = 0 := by omega
    rw [he',Nat.cast_zero,zero_mul] at hBp
    norm_num at hBp
  have ht := (transverseProb_mem hd ⟨hp.1.le,hp.2⟩).1
  have hscale := plane_atom_at_density_scale B k ht (freshTransverseProb_le_density hd hp.1.le) hBp
  refine report.exteriorLinks.clippedUnion_survival_of_atom_cap B hwidth hclip hd p κ
    ⟨hp.1.le,hp.2⟩ hκ hBp report.exteriorLinks_internal arm harms m blocks
    (report.selectedAvailableMass p available axis N R start) (2*p^(k+2)) (mul_nonneg (by norm_num) (pow_nonneg hp.1.le _))
    (report.selectedAvailableMass_nonneg ⟨hp.1.le,hp.2⟩ _ _ _ _ _)
    (report.selectedAvailableMass_sum_le_one ⟨hp.1.le,hp.2⟩ hB available ha _ _ _ _) ?_
  intro y
  refine ((report.selectedAvailableMass_atom_le origin available hRB hface hd hp axis initial
    offset start hstart hsite hport y).trans (div_le_div_of_nonneg_right hscale (by positivity))).trans ?_
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hav : (0 : ℝ) < available.card := by exact_mod_cast Finset.card_pos.mpr ha
  have hhalf' : (Fintype.card I : ℝ) ≤ 2*(available.card : ℝ) := by exact_mod_cast hhalf
  apply (div_le_div_iff₀ hav hI).mpr
  exact (mul_le_mul_of_nonneg_left hhalf' (pow_nonneg hp.1.le (k+2))).trans_eq (by ring)

theorem selectedAvailableWeighted_late_faults_le [Nonempty I] {B k N R : ℕ}
    (origin : I → Site d) (available : Finset I) (hRB : R ≤ B)
    (hface : ∀ {a y : UnionVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioc 0 1) (hBp : 1 ≤ (B : ℝ)*p)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (initial : I → Port d) (offset : I → Site d)
    (start : I → Fin B × Fin B → UnionVelocity width)
    (hstart : ∀ j ∈ available, ∀ x, (start j x).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (hsite : ∀ j ∈ available, ∀ x, unionPhysicalSite (lower := lower) (positive := positive) (start j x).1 =
      offset j + probePlaneFrame (axis j) ((x.1.val : ℤ),(x.2.val : ℤ),0))
    (hport : ∀ j ∈ available, ∀ x, (start j x).2 = initial j)
    (old : Finset (Σ j, ClippedGrid (width j))) (T W : ℕ) (hW : ∀ j i, width j i ≤ W) :
    let cap := p^(k+2)/(available.card : ℝ)
    (∑ n ∈ Finset.range T, report.selectedAvailableWeightedPayoff p available axis N R n start
      (selectedOldSiteReward old)) +
    (∑ n ∈ Finset.range T, report.selectedAvailableWeightedPayoff p available axis N R n start
      (report.selectedPivotDepartureReward p)) ≤
      (T : ℝ)*(old.card : ℝ)*(2*d : ℝ)*cap +
      p*((T : ℝ)*((Fintype.card I*(2*d)*W^(d-1) : ℕ) : ℝ)*(2*d : ℝ)*cap) := by
  intro cap
  let mass := report.selectedAvailableMass p available axis N R start
  let m (n : ℕ) := (propagateMass (report.exteriorLinks.forwardMatrix p))^[n] mass
  have hm (n : ℕ) (a : UnionVelocity width) : 0 ≤ m n a := by
    induction n generalizing a with
    | zero => exact report.selectedAvailableMass_nonneg ⟨hp.1.le,hp.2⟩ available axis N R start a
    | succ n ih =>
        unfold m
        rw [Function.iterate_succ_apply']
        exact Finset.sum_nonneg fun x _ =>
          mul_nonneg (ih x) (report.exteriorLinks.kernel_nonneg ⟨hp.1.le,hp.2⟩ _ _)
  have hold (n : ℕ) :
      report.selectedAvailableWeightedPayoff p available axis N R n start (selectedOldSiteReward old) =
        ∑ x ∈ old, ∑ v : Port d, m n (x,v) := by
    rw [report.selectedAvailableWeightedPayoff_eq_propagate,Fintype.sum_prod_type]
    change (∑ x, ∑ v : Port d, m n (x,v)*selectedOldSiteReward old (x,v)) = _
    have es : Finset.univ.filter (fun x => x ∈ old) = old := by ext; simp
    conv_rhs => rw [← es,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ old <;> simp [selectedOldSiteReward,hx]
  have hpivot (n : ℕ) :
      report.selectedAvailableWeightedPayoff p available axis N R n start (report.selectedPivotDepartureReward p) ≤
        p*(∑ x ∈ Finset.univ.filter report.transversePivot, ∑ v : Port d, m n (x,v)) := by
    rw [report.selectedAvailableWeightedPayoff_eq_propagate,Fintype.sum_prod_type]
    change (∑ x, ∑ v : Port d, m n (x,v)*report.selectedPivotDepartureReward p (x,v)) ≤ _
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    by_cases hx : report.transversePivot x
    · rw [ite_eq_left hx]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [mul_comm p]
      exact mul_le_mul_of_nonneg_left (by simpa [hx] using
        report.selectedPivotDepartureReward_le hd ⟨hp.1.le,hp.2⟩ (x,v)) (hm _ _)
    · rw [ite_eq_right hx]
      simp [selectedPivotDepartureReward,hx]
  simp_rw [hold]
  refine (add_le_add le_rfl (Finset.sum_le_sum fun n _ => hpivot n)).trans ?_
  rw [← Finset.mul_sum]
  exact report.selectedAvailableMass_late_charges_le (N := N) origin available hRB hface hd hp hBp axis initial
    offset start hstart hsite hport old T W hW


end LorentzMirror.Retention.ClippedUnionExterior
