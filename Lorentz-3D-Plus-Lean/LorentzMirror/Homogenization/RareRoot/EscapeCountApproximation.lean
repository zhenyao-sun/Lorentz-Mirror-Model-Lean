import LorentzMirror.Homogenization.RootedEnergy
import LorentzMirror.Escape.Retention.ClippedTripleGeometry
import LorentzMirror.Foundation.Stationary
import Mathlib.Probability.Independence.InfinitePi

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments CutVolume

variable {d : ℕ}

/-- The finite matching test for the infinite-bond indicator used in
the terminal empirical density. -/
def escapeThrough (a : State d) (m : ℕ) : Set (Environment d) :=
  {ω | ∀ n, 0 < n → n ≤ m → stateAt ω a n ≠ a}

theorem measurableSet_escapeThrough (a : State d) (m : ℕ) :
    MeasurableSet (escapeThrough a m) := by
  have h : escapeThrough a m = ⋂ n : ℕ, ⋂ (_ : 0 < n), ⋂ (_ : n ≤ m),
      {ω | stateAt ω a n = a}ᶜ := by ext ω; simp [escapeThrough]
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => ((measurable_stateAt a n) (measurableSet_singleton a)).compl

theorem escapeThrough_mass_tendsto (p : ℝ) (a : State d) :
    Tendsto (fun m => environmentLaw d p (escapeThrough a m)) atTop
      (𝓝 (environmentLaw d p {ω | Nonreturning ω a})) := by
  have he : (⋂ m, escapeThrough a m) = {ω | Nonreturning ω a} := by
    ext ω
    simp only [mem_iInter,escapeThrough,mem_ofPred_eq,Nonreturning]
    exact ⟨fun h n hn => h n n hn le_rfl,fun h _ n hn _ => h n hn⟩
  rw [← he]
  exact tendsto_measure_iInter_atTop (fun n => (measurableSet_escapeThrough a n).nullMeasurableSet)
    (fun m n hm ω hω j hj hjm => hω j hj (hjm.trans hm)) ⟨0,measure_ne_top _ _⟩

theorem escapeThrough_translate (p : ℝ) (a : State d) (x : Site d) (m : ℕ) :
    environmentLaw d p (escapeThrough (shiftState x a) m) =
      environmentLaw d p (escapeThrough a m) := by
  have hs : escapeThrough (shiftState x a) m = translate x ⁻¹' escapeThrough a m := by
    ext ω
    simp only [escapeThrough,mem_ofPred_eq,mem_preimage]
    constructor <;> intro h n hn hnm
    · intro he
      apply h n hn hnm
      rw [← stateAt_shiftState,he]
    · intro he
      apply h n hn hnm
      exact shiftState_injective x ((stateAt_shiftState ω x a n).trans he)
  rw [hs,(translate_preserves p x).measure_preimage
    (measurableSet_escapeThrough a m).nullMeasurableSet]

/-- All matching coordinates queried in the finite test are in its
radius-m physical cube. -/
def escapeThroughSites (a : State d) (m : ℕ) : Finset (Site d) :=
  cellSites (fun j => a.1 j - m) (2*m+1)

private theorem stateAt_site_mem_escapeThroughSites (ω : Environment d) (a : State d)
    {n m : ℕ} (hn : n ≤ m) : (stateAt ω a n).1 ∈ escapeThroughSites a m := by
  apply mem_cellSites_iff_coordinates.mpr
  intro j
  have h := (PiLp.norm_apply_le (realSite (stateAt ω a n).1 - realSite a.1) j).trans
    (norm_stateAt_sub_root_le ω a n)
  have hz : |(stateAt ω a n).1 j - a.1 j| ≤ (m : ℤ) := by
    have he : |(((stateAt ω a n).1 j - a.1 j : ℤ) : ℝ)| ≤ (m : ℝ) := by
      rw [Int.cast_sub]
      exact (show |(((stateAt ω a n).1 j : ℤ) : ℝ) - ((a.1 j : ℤ) : ℝ)| ≤ (n : ℝ) from h).trans
        (by exact_mod_cast hn)
    exact_mod_cast he
  rcases abs_le.mp hz with ⟨h₁,h₂⟩
  change a.1 j - (m : ℤ) ≤ (stateAt ω a n).1 j ∧
    (stateAt ω a n).1 j < a.1 j - (m : ℤ) + ((2*m+1 : ℕ) : ℤ)
  push_cast
  omega

theorem stateAt_escapeThroughSites_congr (a : State d) (m : ℕ) {ω τ : Environment d}
    (h : ∀ x ∈ escapeThroughSites a m, ω x = τ x) {n : ℕ} (hn : n ≤ m) :
    stateAt ω a n = stateAt τ a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt_succ,stateAt_succ,← ih (Nat.le_of_succ_le hn)]
    let x := (stateAt ω a n).1 + (stateAt ω a n).2.displacement
    have hx : x ∈ escapeThroughSites a m := by
      have he := stateAt_site_mem_escapeThroughSites ω a hn
      rwa [stateAt_succ] at he
    change (x,ω x (stateAt ω a n).2.opposite) = (x,τ x (stateAt ω a n).2.opposite)
    rw [h x hx]

/-- Two finite escape indicators on disjoint physical test cubes
are independent under the original iid matching. -/
theorem escapeThrough_indepFun (p : ℝ) (a b : State d) (n m : ℕ)
    (h : Disjoint (escapeThroughSites a n) (escapeThroughSites b m)) :
    IndepFun (fun ω => decide (ω ∈ escapeThrough a n))
      (fun ω => decide (ω ∈ escapeThrough b m)) (environmentLaw d p) := by
  let A := escapeThroughSites a n
  let B := escapeThroughSites b m
  let F (η : FrozenSample A) := decide (extendSample A η ∈ escapeThrough a n)
  let G (η : FrozenSample B) := decide (extendSample B η ∈ escapeThrough b m)
  have hInd : iIndepFun (fun x (ω : Environment d) => ω x) (environmentLaw d p) :=
    iIndepFun_infinitePi (X := fun _ (w : Matching d) => w) (fun _ => measurable_id)
  have hI := hInd.indepFun_finset A B h (fun _ => measurable_pi_apply _)
  have hF : F ∘ A.restrict = (fun ω => decide (ω ∈ escapeThrough a n)) := by
    funext ω
    change decide (_ ∈ escapeThrough a n) = decide (_ ∈ escapeThrough a n)
    congr 1
    apply propext
    have he (k : ℕ) (hk : k ≤ n) : stateAt (extendSample A (A.restrict ω)) a k = stateAt ω a k :=
      stateAt_escapeThroughSites_congr a n (fun x hx => by simp [extendSample,A,hx]) hk
    change (∀ k, 0 < k → k ≤ n → stateAt (extendSample A (A.restrict ω)) a k ≠ a) ↔ _
    constructor <;> intro h k h₀ hk <;> simpa [he k hk] using h k h₀ hk
  have hG : G ∘ B.restrict = (fun ω => decide (ω ∈ escapeThrough b m)) := by
    funext ω
    change decide (_ ∈ escapeThrough b m) = decide (_ ∈ escapeThrough b m)
    congr 1
    apply propext
    have he (k : ℕ) (hk : k ≤ m) : stateAt (extendSample B (B.restrict ω)) b k = stateAt ω b k :=
      stateAt_escapeThroughSites_congr b m (fun x hx => by simp [extendSample,B,hx]) hk
    change (∀ k, 0 < k → k ≤ m → stateAt (extendSample B (B.restrict ω)) b k ≠ b) ↔ _
    constructor <;> intro h k h₀ hk <;> simpa [he k hk] using h k h₀ hk
  rw [← hF,← hG]
  exact hI.comp (measurable_of_countable F) (measurable_of_countable G)

end LorentzMirror.Homogenization
