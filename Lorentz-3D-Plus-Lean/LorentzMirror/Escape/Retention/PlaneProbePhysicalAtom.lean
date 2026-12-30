import LorentzMirror.Escape.Retention.PlaneProbeEarlyConfinement
import LorentzMirror.Escape.Retention.PlaneProbeClock
import LorentzMirror.Escape.Retention.PhysicalProbeVisits

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSeed
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Bound the actual killed submass of one classified flight family.
The coordinates can be embedded in any signed physical frame. The
coefficient is the mass of the directions and unselected lengths
that specify the family; the selected lengths keep their geometric
weights. No conditioning on the survival of a tuple is used. -/
theorem classified_plane_atom_le {k u N B M : ℕ}
    (P : ClockPlan k u N) (R : ℕ) (hR : R ≤ B)
    (origin : I → Site d)
    (hface : ∀ {a y : (Σ j, ClippedGrid (width j)) × Port d}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (offset : Site d) (frame : PlanePosition k →+ Site d) (hframe : Function.Injective frame)
    (start : Fin B × Fin B → (Σ j, ClippedGrid (width j)) × Port d)
    (hstart : ∀ a, unionPhysicalSite (lower := lower) (positive := positive) (start a).1 =
      offset + frame ((a.1.val : ℤ),(a.2.val : ℤ),0))
    (hcentral : ∀ a, (start a).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (word : PlaneProbeSeed k B M → List (Port d)) (eligible : Finset (PlaneProbeSeed k B M))
    (hlen : ∀ s ∈ eligible, (word s).length ≤ R)
    (hfinish : ∀ s ∈ eligible, P.fixedTime+s.extraLength ≤ R)
    (hword : ∀ s ∈ eligible,
      (word s).map (fun b => (clippedPort (positive j) b).displacement) =
        (((P.flightPrefix s ++ P.tail).take R).map frame))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (t c : ℝ) (ht : t ∈ Set.Ioc 0 1) (hc : 0 ≤ c)
    (hweight : ∀ s ∈ eligible, freeWordWeight p (word s) (start s.1).2 ≤
      c*t^(k+1)*(1-t)^s.extraLength)
    (target : Site d) :
    (∑ s ∈ eligible, (1/(B : ℝ)^2) *
      report.exteriorLinks.wordPayoff p
        (fun x => if unionPhysicalSite (lower := lower) (positive := positive) x.1 = target then 1 else 0)
        (word s) (start s.1)) ≤ c*((1/(B : ℝ)^2)*t^k) := by
  classical
  let targetSet := Set.range (fun x : PlanePosition k => offset+frame x)
  have hmul : 0 ≤ (1 : ℝ)/(B : ℝ)^2 := by positivity
  have hstep (s : PlaneProbeSeed k B M) (hs : s ∈ eligible) :
      report.exteriorLinks.wordPayoff p (fun x =>
        if unionPhysicalSite (lower := lower) (positive := positive) x.1 = target then 1 else 0)
        (word s) (start s.1) ≤
      if offset + frame (endpoint P.normalSign P.tangentSign (P.otherAt R) s) = target
      then c*t^(k+1)*(1-t)^s.extraLength else 0 := by
    have h := report.wordPayoff_early_le_free origin B hface hp j target (word s) (start s.1)
      0 (by simpa using (hlen s hs).trans hR) (hcentral s.1)
    rw [hstart s.1,hword s hs,← map_list_sum,add_assoc,← map_add,
      P.endpoint_at_clock R s (hfinish s hs)] at h
    exact h.trans (by split <;> first | exact hweight s hs | exact le_rfl)
  by_cases htgt : target ∈ targetSet
  · obtain ⟨z,hz⟩ := htgt
    have he (s : PlaneProbeSeed k B M) :
        offset + frame (endpoint P.normalSign P.tangentSign (P.otherAt R) s) = target ↔
        endpoint P.normalSign P.tangentSign (P.otherAt R) s = z := by
      rw [← hz,add_right_inj,hframe.eq_iff]
    have hsum (s : PlaneProbeSeed k B M) (hs : s ∈ eligible) :=
      mul_le_mul_of_nonneg_left (hstep s hs) hmul
    simp only [he,mul_ite,mul_zero] at hsum
    have hnorm := endpoint_mass_le P.normalSign P.tangentSign (P.otherAt R) z eligible t ht
    refine (Finset.sum_le_sum hsum).trans ?_
    rw [← Finset.sum_filter]
    calc
      _ = c*(∑ s ∈ eligible.filter (fun s => endpoint P.normalSign P.tangentSign (P.otherAt R) s = z),
        (1/(B : ℝ)^2)*t^(k+1)*(1-t)^s.extraLength) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hc
  · have hz (s : PlaneProbeSeed k B M) : offset + frame
        (endpoint P.normalSign P.tangentSign (P.otherAt R) s) ≠ target :=
      fun h => htgt ⟨_,h⟩
    have he (s : PlaneProbeSeed k B M) (hs : s ∈ eligible) :
        report.exteriorLinks.wordPayoff p (fun x =>
          if unionPhysicalSite (lower := lower) (positive := positive) x.1 = target then 1 else 0)
          (word s) (start s.1) ≤ 0 := by
      simpa only [ite_eq_right (hz s)] using hstep s hs
    calc
      _ ≤ ∑ _ ∈ eligible, (0 : ℝ) := Finset.sum_le_sum fun s hs => by
        simpa using mul_le_mul_of_nonneg_left (he s hs) hmul
      _ ≤ _ := by simpa using mul_nonneg hc (mul_nonneg hmul (pow_nonneg ht.1.le k))

/-- Averaging the classified masses from uniformly chosen boxes.
If the supported mass stays in its starting box, the atom bound
gains the inverse number of available boxes. The coefficients of
all classes for a single box may have total mass at most one. -/
theorem uniform_boxes_classified_atom_le {X F : Type*} [Fintype F] [Nonempty I]
    (label : X → I) (M : I → F → X → ℝ) (w : I → F → ℝ)
    (cap : ℝ) (hcap : 0 ≤ cap)
    (hweight : ∀ i, ∑ f, w i f ≤ 1)
    (hlocal : ∀ i f x, label x ≠ i → M i f x = 0)
    (hpoint : ∀ i f x, M i f x ≤ w i f*cap) (x : X) :
    (∑ i, (1/(Fintype.card I : ℝ)) * ∑ f, M i f x) ≤ cap/(Fintype.card I : ℝ) := by
  classical
  rw [Finset.sum_eq_single (label x)]
  · have h := (Finset.sum_le_sum (s := Finset.univ) (fun f _ => hpoint (label x) f x))
    rw [← Finset.sum_mul] at h
    have hm := h.trans (by simpa using mul_le_mul_of_nonneg_right (hweight (label x)) hcap)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  · intro i _ hi
    have hn (f : F) : M i f x = 0 := hlocal i f x (Ne.symm hi)
    simp [hn]
  · simp

/-- A classified plane law contributes at most `B⁻²*t^k/card I`
per incoming state. The subsequent charge for old-site queries
keeps this inverse box count and accounts for all incoming ports. -/
theorem uniform_boxes_previous_site_charge_le {ι : Type*} [Fintype ι] {F : Type*}
    [Fintype F] [Nonempty I] (L : ExteriorLinks ι d)
    (label : ι × Port d → I) (M : I → F → ι × Port d → ℝ) (w : I → F → ℝ)
    (B k : ℕ) {t p : ℝ} (ht : t ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (hweight : ∀ i, ∑ f, w i f ≤ 1)
    (hlocal : ∀ i f x, label x ≠ i → M i f x = 0)
    (hpoint : ∀ i f x, M i f x ≤ w i f*((1/(B : ℝ)^2)*t^k))
    (old : Finset ι) (T : ℕ) :
    let mass (x : ι × Port d) := ∑ i, (1/(Fintype.card I : ℝ)) * ∑ f, M i f x
    (∑ n ∈ Finset.range T, ∑ x ∈ old, ∑ v : Port d,
      (propagateMass (L.forwardMatrix p))^[n] mass (x,v)) ≤
        (T : ℝ)*(old.card : ℝ)*(2*d : ℝ)*(((1/(B : ℝ)^2)*t^k)/(Fintype.card I : ℝ)) := by
  intro mass
  have ht0 := ht.1
  have hc : 0 ≤ (1/(B : ℝ)^2)*t^k := by positivity
  exact L.fresh_previous_sites_visit_mass_le hp old T mass _ (by positivity)
    (uniform_boxes_classified_atom_le label M w _ hc hweight hlocal hpoint)

/-- With `B*p ≥ 1`, the two uniformly chosen plane coordinates
supply the two remaining powers of density. -/
theorem plane_atom_at_density_scale (B k : ℕ) {p t : ℝ}
    (ht : 0 ≤ t) (htp : t ≤ p) (hBp : 1 ≤ (B : ℝ)*p) :
    (1/(B : ℝ)^2)*t^k ≤ p^(k+2) := by
  have hB : (0 : ℝ) < B := by
    by_contra! hh
    have hz : B = 0 := by exact_mod_cast (le_antisymm hh (Nat.cast_nonneg B))
    simp [hz] at hBp
    linarith only [hBp]
  have hi : 1/(B : ℝ) ≤ p := (div_le_iff₀ hB).mpr (by linarith only [hBp])
  have hi2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(B : ℝ)) hi 2
  rw [div_pow,one_pow] at hi2
  rw [pow_add]
  have hk := pow_le_pow_left₀ ht htp k
  calc
    _ ≤ p^2*p^k := mul_le_mul hi2 hk (pow_nonneg ht _) (sq_nonneg p)
    _ = _ := mul_comm _ _

end LorentzMirror.Retention.ClippedUnionExterior
