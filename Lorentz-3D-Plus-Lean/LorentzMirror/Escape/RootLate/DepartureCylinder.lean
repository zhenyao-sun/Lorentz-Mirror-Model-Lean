import LorentzMirror.Escape.RootLate.TrialWeight
import LorentzMirror.Escape.RootLate.PrefixComparison
import LorentzMirror.Escape.Retention.ExteriorKernel

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

/-- A finite observation record. The report at a site may retain its
entire latent state, or only the prescribed departures read there. -/
structure DepartureCylinder (d : ℕ) where
  sites : Finset (Site d)
  report : Site d → Set (MarkedSite d)

namespace DepartureCylinder

variable {d : ℕ}

def event (C : DepartureCylinder d) : Set (MarkedEnvironment d) :=
  Set.pi (C.sites : Set (Site d)) C.report

theorem measurableSet_event (C : DepartureCylinder d) : MeasurableSet C.event :=
  MeasurableSet.pi C.sites.countable_toSet (fun _ _ => MeasurableSet.of_discrete)

def localReport (C : DepartureCylinder d) (z : Site d) : Set (MarkedSite d) :=
  if z ∈ C.sites then C.report z else Set.univ

def observe (C : DepartureCylinder d) (z : Site d) (A : Set (MarkedSite d)) :
    DepartureCylinder d :=
  ⟨insert z C.sites,Function.update C.report z (C.localReport z ∩ A)⟩

/-- The whole old report stays present in a repeated query. -/
theorem observe_event (C : DepartureCylinder d) (z : Site d) (A : Set (MarkedSite d)) :
    (C.observe z A).event = C.event ∩ {η | η z ∈ A} := by
  ext η
  constructor
  · intro h
    have ht := h z (Finset.mem_insert_self z C.sites)
    change η z ∈ Function.update C.report z (C.localReport z ∩ A) z at ht
    rw [Function.update_self] at ht
    refine ⟨?_,ht.2⟩
    intro x hx
    by_cases hzx : x = z
    · subst x
      simpa [localReport,show z ∈ C.sites from hx] using ht.1
    · have he := h x (Finset.mem_insert_of_mem hx)
      change η x ∈ Function.update C.report z (C.localReport z ∩ A) x at he
      rwa [Function.update_of_ne hzx] at he
  · rintro ⟨hc,ha⟩ x hx
    have hx' : x ∈ insert z C.sites := hx
    change η x ∈ Function.update C.report z (C.localReport z ∩ A) x
    by_cases he : x = z
    · subst x
      rw [Function.update_self]
      refine ⟨?_,ha⟩
      by_cases hz : z ∈ C.sites
      · simpa [localReport,hz] using hc z hz
      · simp [localReport,hz]
    · rw [Function.update_of_ne he]
      exact hc x ((Finset.mem_insert.mp hx').resolve_left he)

noncomputable def mass (C : DepartureCylinder d) (p : ℝ) : ℝ :=
  (Coefficient.markedEnvironmentLaw d p C.event).toReal

noncomputable def localMass (C : DepartureCylinder d) (p : ℝ) (z : Site d) : ℝ :=
  (Coefficient.markedSiteLaw d p (C.localReport z)).toReal

theorem mass_eq_product (C : DepartureCylinder d) (p : ℝ) :
    C.mass p = ∏ x ∈ C.sites, (Coefficient.markedSiteLaw d p (C.report x)).toReal :=
  markedCylinder_real p _ _ (fun _ => MeasurableSet.of_discrete)

private theorem mass_observe_product (C : DepartureCylinder d) (p : ℝ) (z : Site d)
    (A : Set (MarkedSite d)) :
    (C.observe z A).mass p =
      (Coefficient.markedSiteLaw d p (C.localReport z ∩ A)).toReal *
        ∏ x ∈ C.sites.erase z, (Coefficient.markedSiteLaw d p (C.report x)).toReal := by
  rw [mass_eq_product]
  change (∏ x ∈ insert z C.sites, (Coefficient.markedSiteLaw d p
    (Function.update C.report z (C.localReport z ∩ A) x)).toReal) = _
  have hz : z ∈ insert z C.sites := Finset.mem_insert_self _ _
  have herase : (insert z C.sites).erase z = C.sites.erase z := by simp
  conv_lhs => rw [← Finset.insert_erase hz,
    Finset.prod_insert (by simp : z ∉ (insert z C.sites).erase z), herase,
    Function.update_self]

  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

private theorem mass_local_product (C : DepartureCylinder d) (p : ℝ) (z : Site d) :
    C.mass p = C.localMass p z *
        ∏ x ∈ C.sites.erase z, (Coefficient.markedSiteLaw d p (C.report x)).toReal := by
  rw [mass_eq_product]
  by_cases hz : z ∈ C.sites
  · conv_lhs => rw [← Finset.insert_erase hz,Finset.prod_insert (by simp : z ∉ C.sites.erase z)]
    simp [localMass,localReport,hz]
  · simp [localMass,localReport,hz]

/-- Exact factorization even when a contradictory record has zero mass.
Transitions at those histories can be set to zero. -/
theorem mass_observe (C : DepartureCylinder d) (p : ℝ) (z : Site d)
    (A : Set (MarkedSite d)) :
    (C.observe z A).mass p = C.mass p *
      ((Coefficient.markedSiteLaw d p (C.localReport z ∩ A)).toReal / C.localMass p z) := by
  rw [mass_observe_product,mass_local_product]
  by_cases h : C.localMass p z = 0
  · have h' : (Coefficient.markedSiteLaw d p (C.localReport z ∩ A)).toReal = 0 := by
      apply le_antisymm _ ENNReal.toReal_nonneg
      rw [← h]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    simp [h,h']
  · field_simp [h]

end DepartureCylinder

/-- Each departure is a constraint on the original fixed matching,
with no extra information about its mark flag. -/
def departureReport {d : ℕ} (a b : Port d) : Set (MarkedSite d) := {m | m.2 a = b}

noncomputable def departureInRecord {d : ℕ} (C : DepartureCylinder d) (p : ℝ)
    (z : Site d) (a b : Port d) : ℝ :=
  (Coefficient.markedSiteLaw d p (C.localReport z ∩ departureReport a b)).toReal /
    C.localMass p z

theorem departureInRecord_nonneg {d : ℕ} (C : DepartureCylinder d) (p : ℝ)
    (z : Site d) (a b : Port d) : 0 ≤ departureInRecord C p z a b :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem departureInRecord_row_le {d : ℕ} (C : DepartureCylinder d) (p : ℝ)
    (z : Site d) (a : Port d) : ∑ b, departureInRecord C p z a b ≤ 1 := by
  let A := fun b => C.localReport z ∩ departureReport a b
  have he : (⋃ b, A b) = C.localReport z := by ext m; simp [A,departureReport]
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro b c hbc
    change Disjoint (A b) (A c)
    rw [Set.disjoint_left]
    intro m hb hc
    exact hbc (hb.2.symm.trans hc.2)
  have ht := measure_iUnion (μ := Coefficient.markedSiteLaw d p) hd
    (fun b => show MeasurableSet (A b) from MeasurableSet.of_discrete)
  rw [he,tsum_fintype] at ht
  unfold departureInRecord
  rw [← Finset.sum_div,← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  change (∑ b, Coefficient.markedSiteLaw d p (A b)).toReal / C.localMass p z ≤ _
  rw [← ht]
  change C.localMass p z / C.localMass p z ≤ 1
  by_cases h : C.localMass p z = 0 <;> simp [h]

end LorentzMirror.Escape.RootLate
