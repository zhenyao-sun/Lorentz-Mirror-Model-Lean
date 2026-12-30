import LorentzMirror.Escape.Retention.ProbeOracleAbort

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal

variable {d : ℕ} {R T : Type*}

/-- A finite oracle computation built from actual disclosed site
answers. Its outcome is decided after the last requested answer. -/
inductive ProbeQueryPlan (d : ℕ) (R : Type*)
  | done (outcome : R)
  | read (site : Site d) (next : MarkedSite d → ProbeQueryPlan d R)

namespace ProbeQueryPlan

def eval (η : MarkedEnvironment d) : ProbeQueryPlan d R → R
  | .done r => r
  | .read x next => eval η (next (η x))

def bind (plan : ProbeQueryPlan d R) (next : R → ProbeQueryPlan d T) : ProbeQueryPlan d T :=
  match plan with
  | .done r => next r
  | .read x rest => .read x fun a => bind (rest a) next

theorem eval_bind (η : MarkedEnvironment d) (plan : ProbeQueryPlan d R) (next : R → ProbeQueryPlan d T) :
    (plan.bind next).eval η = (next (plan.eval η)).eval η := by
  induction plan with
  | done => rfl
  | read x _ ih => exact ih (η x)

noncomputable def recordMark (seen : Finset (Site d)) (x : Site d) (answer : MarkedSite d) :
    Finset (Site d) := if answer.1 then insert x seen else seen

inductive Safe (marks : R → Finset (Site d)) :
    Finset (Site d) → ℕ → ProbeQueryPlan d R → Prop
  | done {seen n r} (h : marks r ⊆ seen) : Safe marks seen n (.done r)
  | read {seen n x next} (h : ∀ a, Safe marks (recordMark seen x a) n (next a)) :
      Safe marks seen (n+1) (.read x next)

theorem Safe.mono {marks : R → Finset (Site d)} {seen more : Finset (Site d)} {n m : ℕ}
    {plan : ProbeQueryPlan d R} (h : Safe marks seen n plan) (hs : seen ⊆ more) (hn : n ≤ m) :
    Safe marks more m plan := by
  induction h generalizing more m with
  | done h => exact Safe.done (h.trans hs)
  | @read seen n x next h ih =>
      obtain ⟨m,hm⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
      subst hm
      apply Safe.read
      intro a
      apply ih a ?_ (by omega)
      unfold recordMark
      split
      · exact Finset.insert_subset_insert _ hs
      · exact hs

theorem Safe.bind {marks : R → Finset (Site d)} {final : T → Finset (Site d)} {seen : Finset (Site d)}
    {n m : ℕ} {plan : ProbeQueryPlan d R} (hp : Safe marks seen n plan)
    (next : R → ProbeQueryPlan d T) (hn : ∀ r, Safe final (marks r) m (next r)) :
    Safe final seen (n+m) (plan.bind next) := by
  induction hp with
  | done hs => exact (hn _).mono hs (by omega)
  | @read seen n x rest h ih =>
      rw [show n+1+m = (n+m)+1 by omega]
      exact Safe.read ih

abbrev OracleState (d : ℕ) (R : Type*) := ProbeQueryPlan d R × Finset (Site d)

noncomputable def oracle (padding : Site d) : ProbeOracle d (OracleState d R) where
  read state := match state.1 with
    | .done _ => padding
    | .read x _ => x
  update state a := match state.1 with
    | .done _ => state
    | .read x next => (next a,recordMark state.2 x a)

theorem Safe.eval_oracle {marks : R → Finset (Site d)} {seen : Finset (Site d)}
    {n : ℕ} {plan : ProbeQueryPlan d R} (hp : Safe marks seen n plan)
    (η : MarkedEnvironment d) (padding : Site d) :
    let state := ((oracle (R := R) padding).step η)^[n] (plan,seen)
    state.1 = .done (plan.eval η) ∧ marks (plan.eval η) ⊆ state.2 := by
  induction hp with
  | @done seen n r h =>
      have hs (m : ℕ) : ((oracle (R := R) padding).step η)^[m] (.done r,seen) = (.done r,seen) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply',ih]; rfl
      simp [hs,eval,h]
  | @read seen n x next _ ih =>
      rw [Function.iterate_succ_apply]
      exact ih (η x)

theorem Safe.markAbort_le {marks : R → Finset (Site d)} {n : ℕ}
    {plan : ProbeQueryPlan d R} (hp : Safe marks ∅ n plan) (padding : Site d)
    {p : ℝ} (hprob : p ∈ Set.Icc 0 1) (K : ℕ) (hK : 6*p*n ≤ K) :
    markedEnvironmentLaw d p {η | K ≤ (marks (plan.eval η)).card} ≤
      ENNReal.ofReal (Real.exp (-p*n)) := by
  let o := oracle (R := R) padding
  refine (measure_mono (t := {η | K ≤ (((o.step η)^[n] (plan,∅)).2).card}) ?_).trans ?_
  · intro η hη
    exact hη.trans (Finset.card_le_card (hp.eval_oracle η padding).2)
  · refine o.markAbort_le (plan,∅) Prod.snd rfl ?_ hprob n K hK
    rintro ⟨q,seen⟩ a
    cases q with
    | done r =>
        change seen ⊆ (if a.1 then insert padding seen else seen)
        split
        · exact Finset.subset_insert _ _
        · rfl
    | read x next => exact Finset.Subset.rfl

end ProbeQueryPlan
end LorentzMirror.Retention
