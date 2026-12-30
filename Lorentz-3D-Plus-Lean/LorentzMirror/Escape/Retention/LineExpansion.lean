import LorentzMirror.Escape.Retention.CurrentEnergy
import Mathlib.Analysis.Real.Sqrt

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] (tail head : E → V)

private noncomputable def positiveSites (f : V → ℝ) : Finset V := Finset.univ.filter (fun v => 0 < f v)

private def crossing (S : Finset V) (e : E) : Prop :=
  (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S)

/-- Finite coarea inequality, by successively removing the smallest
positive height. Cut edges are counted once, with any fixed orientation. -/
theorem line_coarea (h : ℝ) (hexp : ∀ S : Finset V, 2*S.card ≤ Fintype.card V →
    h * (S.card : ℝ) ≤ ((Finset.univ.filter (crossing tail head S)).card : ℝ))
    (f : V → ℝ) (h0 : ∀ v, 0 ≤ f v) (hS : 2*(positiveSites f).card ≤ Fintype.card V) :
    h * (∑ v, f v) ≤ ∑ e, |f (tail e)-f (head e)| := by
  classical
  let n := (positiveSites f).card
  suffices aux : ∀ (n : ℕ) (f : V → ℝ), (positiveSites f).card = n →
      (∀ v, 0 ≤ f v) → 2*(positiveSites f).card ≤ Fintype.card V →
      h * (∑ v, f v) ≤ ∑ e, |f (tail e)-f (head e)| by
    exact aux n f rfl h0 hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hn hf hs
    let S := positiveSites f
    by_cases hSn : S.Nonempty
    · obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S f hSn
      let a := f v
      have ha : 0 < a := (Finset.mem_filter.mp hv).2
      let g (x : V) := if x ∈ S then f x - a else 0
      have hg0 (x : V) : 0 ≤ g x := by
        by_cases hx : x ∈ S
        · simpa only [g, ite_eq_left hx] using sub_nonneg.mpr (hmin x hx)
        · simp [g,hx]
      have hsub : positiveSites g ⊆ S := by
        intro x hx
        by_contra h
        exact (lt_irrefl (0 : ℝ)) (by simpa [g,h] using (Finset.mem_filter.mp hx).2)
      have hv' : v ∉ positiveSites g := by
        simp [positiveSites,g,hv,a]
      have hlt : (positiveSites g).card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub,fun he => hv' (he.symm ▸ hv)⟩)
      have hg := ih (positiveSites g).card (hlt.trans_eq hn) g rfl hg0 (by
        have hcard := Finset.card_le_card hsub
        change 2 * S.card ≤ Fintype.card V at hs
        omega)
      have hfc (x : V) : f x = g x + if x ∈ S then a else 0 := by
        by_cases hx : x ∈ S
        · simp [g,hx]
        · have hx' : ¬0 < f x := fun hh => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
          simp [g,hx,le_antisymm (le_of_not_gt hx') (hf x)]
      have hsum : (∑ x, f x) = (∑ x, g x) + (S.card : ℝ)*a := by
        conv_lhs => enter [2,x]; rw [hfc x]
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        simp
      have hEdge (e : E) : |f (tail e)-f (head e)| =
          |g (tail e)-g (head e)| + if crossing tail head S e then a else 0 := by
        have hz (x : V) (hx : x ∉ S) : f x = 0 :=
          le_antisymm (le_of_not_gt fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (hf x)
        by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S
        · simp [g,ht,hh,crossing]
        · simp [g,ht,hh,crossing,hz _ hh,abs_of_nonneg (hf _),
            abs_of_nonneg (show 0 ≤ f (tail e) - a from sub_nonneg.mpr (hmin _ ht))]
        · simp [g,ht,hh,crossing,hz _ ht,abs_neg,abs_of_nonneg (hf _),
            abs_of_nonpos (show a - f (head e) ≤ 0 from sub_nonpos.mpr (hmin _ hh))]
        · simp [g,ht,hh,crossing,hz _ ht,hz _ hh]
      rw [hsum,mul_add]
      simp_rw [hEdge]
      rw [Finset.sum_add_distrib]
      have hcut : (∑ e, if crossing tail head S e then a else 0) =
          ((Finset.univ.filter (crossing tail head S)).card : ℝ) * a := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rw [hcut]
      exact add_le_add hg (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hexp S hs) ha.le)
    · have hz (v : V) : f v = 0 := by
        apply le_antisymm _ (hf v)
        by_contra! h
        exact hSn ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      simp [hz]

/-- The counting-measure Cheeger estimate for the nonnegative part
supported on at most half of the line graph. A summation degree bound
counts both ends of every labelled graph edge. -/
theorem line_cheeger_nonneg (h D : ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (hexp : ∀ S : Finset V, 2*S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ ((Finset.univ.filter (crossing tail head S)).card : ℝ))
    (hdegree : ∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
      (∑ e, (g (tail e)+g (head e))) ≤ D * ∑ v, g v)
    (f : V → ℝ) (h0 : ∀ v, 0 ≤ f v) (hS : 2*(positiveSites f).card ≤ Fintype.card V) :
    (∑ v, (f v)^2) ≤ (2*D/h^2) * ∑ e, (f (tail e)-f (head e))^2 := by
  have hSame : positiveSites (fun v => (f v)^2) = positiveSites f := by
    ext v
    simp only [positiveSites,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact lt_of_le_of_ne (h0 v) (fun he => by simp [← he] at h)
    · intro h
      positivity
  have hco := line_coarea tail head h hexp (fun v => (f v)^2) (fun _ => sq_nonneg _)
    (by rwa [hSame])
  have hf (e : E) :
      |(f (tail e))^2-(f (head e))^2| =
        |f (tail e)-f (head e)| * (f (tail e)+f (head e)) := by
    rw [show (f (tail e))^2-(f (head e))^2 =
      (f (tail e)-f (head e))*(f (tail e)+f (head e)) by ring,
      abs_mul,abs_of_nonneg (add_nonneg (h0 _) (h0 _))]
  simp_rw [hf] at hco
  have ht := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
    (fun e => |f (tail e)-f (head e)|) (fun e => f (tail e)+f (head e))
  simp only [sq_abs] at ht
  have hs : (∑ e, (f (tail e)+f (head e))^2) ≤ 2*D*∑ v, (f v)^2 := by
    calc
      _ ≤ ∑ e, 2 * ((f (tail e))^2 + (f (head e))^2) := by
        refine Finset.sum_le_sum fun e _ => ?_
        nlinarith [sq_nonneg (f (tail e)-f (head e))]
      _ = 2 * (∑ e, ((f (tail e))^2 + (f (head e))^2)) := by exact (Finset.mul_sum (Finset.univ : Finset E) (fun a => (f (tail a))^2 + (f (head a))^2) (2 : ℝ)).symm
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (hdegree (fun v => (f v)^2) (fun _ => sq_nonneg _)) (show (0:ℝ) ≤ 2 by norm_num)
  let A := ∑ v, (f v)^2
  let E' := ∑ e, (f (tail e)-f (head e))^2
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : 0 ≤ E' := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow := pow_le_pow_left₀ (show 0 ≤ h*A from mul_nonneg hh.le ha) hco 2
  have hquad : (h*A)^2 ≤ E' * (2*D*A) :=
    hpow.trans (ht.trans (mul_le_mul_of_nonneg_left hs he))
  change A ≤ (2*D/h^2)*E'
  by_cases hz : A = 0
  · rw [hz]
    positivity
  · have hap : 0 < A := lt_of_le_of_ne ha (Ne.symm hz)
    have hb : A*h^2 ≤ 2*D*E' := by
      apply le_of_mul_le_mul_right _ hap
      nlinarith only [hquad]
    have hc : 0 < h^2 := by positivity
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hc).mpr hb

/-- Every finite function has a median with at most half of its values
strictly on either side, counting repeated values with multiplicity. -/
theorem exists_line_median (f : V → ℝ) :
    ∃ m : ℝ, 2*(positiveSites (fun v => max (f v-m) 0)).card ≤ Fintype.card V ∧
      2*(positiveSites (fun v => max (m-f v) 0)).card ≤ Fintype.card V := by
  classical
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · let below (v : V) := Finset.univ.filter (fun u => f u ≤ f v)
    let candidates := Finset.univ.filter (fun v => Fintype.card V ≤ 2*(below v).card)
    obtain ⟨top,_,htop⟩ := Finset.exists_max_image Finset.univ f hV
    have htop' : below top = Finset.univ := by
      ext u
      simp [below,htop u]
    have hc : candidates.Nonempty := ⟨top,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [htop',Finset.card_univ]; omega⟩⟩
    obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image candidates f hc
    have hm := (Finset.mem_filter.mp hv).2
    let plus := positiveSites (fun u => max (f u-f v) 0)
    let minus := positiveSites (fun u => max (f v-f u) 0)
    have hplus : plus = Finset.univ.filter (fun u => ¬ f u ≤ f v) := by
      ext u
      simp [plus,positiveSites,lt_max_iff,sub_pos,not_le]
    have hminus : minus = Finset.univ.filter (fun u => f u < f v) := by
      ext u
      simp [minus,positiveSites,lt_max_iff,sub_pos]
    have hcount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun u => f u ≤ f v)
    change (below v).card + _ = _ at hcount
    rw [← hplus,Finset.card_univ] at hcount
    refine ⟨f v,?_,?_⟩
    · change 2*plus.card ≤ _
      omega
    · change 2*minus.card ≤ _
      by_contra! hlarge
      have hn : minus.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image minus f hn
      have hsub : minus ⊆ below u := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax j hj⟩
      have hcard := Finset.card_le_card hsub
      have hcan : u ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      have hu' : u ∈ Finset.univ.filter (fun j => f j < f v) := hminus ▸ hu
      have hcontra : f u < f v := (Finset.mem_filter.mp hu').2
      exact (not_lt_of_ge (hmin u hcan)) hcontra
  · have hempty : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    exact ⟨0,by simp [positiveSites,hempty],by simp [positiveSites,hempty]⟩

/-- Counting-measure variance about a median with the sharp factor
obtained from the nonnegative Cheeger estimate. -/
theorem line_cheeger_median (h D : ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (hexp : ∀ S : Finset V, 2*S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ ((Finset.univ.filter (crossing tail head S)).card : ℝ))
    (hdegree : ∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
      (∑ e, (g (tail e)+g (head e))) ≤ D * ∑ v, g v)
    (f : V → ℝ) :
    ∃ m : ℝ, (∑ v, (f v-m)^2) ≤ (2*D/h^2) * ∑ e, (f (tail e)-f (head e))^2 := by
  obtain ⟨m,hplus,hminus⟩ := exists_line_median f
  let u (x : V) := max (f x-m) 0
  let v (x : V) := max (m-f x) 0
  have u0 (x : V) : 0 ≤ u x := le_max_right _ _
  have v0 (x : V) : 0 ≤ v x := le_max_right _ _
  have hu := line_cheeger_nonneg tail head h D hh hD hexp hdegree u u0 hplus
  have hv := line_cheeger_nonneg tail head h D hh hD hexp hdegree v v0 hminus
  have hpoint (x : V) : (f x-m)^2 = (u x)^2 + (v x)^2 := by
    by_cases hx : m ≤ f x
    · simp [u,v,max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hx)]
    · simp [u,v,max_eq_left (sub_nonneg.mpr (le_of_not_ge hx)),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
      ring
  have hedge (e : E) : (u (tail e)-u (head e))^2 + (v (tail e)-v (head e))^2 ≤
      (f (tail e)-f (head e))^2 := by
    by_cases ht : m ≤ f (tail e) <;> by_cases hh' : m ≤ f (head e)
    · simp [u,v,max_eq_left (sub_nonneg.mpr ht),max_eq_left (sub_nonneg.mpr hh'),
        max_eq_right (sub_nonpos.mpr ht),max_eq_right (sub_nonpos.mpr hh')]
    · simp [u,v,max_eq_left (sub_nonneg.mpr ht),max_eq_left (sub_nonneg.mpr (le_of_not_ge hh')),
        max_eq_right (sub_nonpos.mpr ht),max_eq_right (sub_nonpos.mpr (le_of_not_ge hh'))]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge hh'))]
    · simp [u,v,max_eq_left (sub_nonneg.mpr (le_of_not_ge ht)),max_eq_left (sub_nonneg.mpr hh'),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),max_eq_right (sub_nonpos.mpr hh')]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (sub_nonneg.mpr hh')]
    · simp [u,v,max_eq_left (sub_nonneg.mpr (le_of_not_ge ht)),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge hh')),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge hh'))]
      ring_nf
      rfl
  refine ⟨m,?_⟩
  simp_rw [hpoint, Finset.sum_add_distrib]
  calc
    _ ≤ _ := add_le_add hu hv
    _ ≤ _ := by
      rw [← mul_add,← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hedge e) (by positivity)

/-- The counting mean minimizes squared error among constants. -/
theorem line_mean_minimizes_sq (f : V → ℝ) (m : ℝ) :
    let a := (∑ x, f x) / (Fintype.card V : ℝ)
    (∑ x, (f x-a)^2) ≤ ∑ x, (f x-m)^2 := by
  intro a
  by_cases hzero : Fintype.card V = 0
  · have h : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp hzero
    simp [h]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hzero
  have hcenter : (∑ x, (f x-a)) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    dsimp [a]
    field_simp
    ring
  have hsplit : (∑ x, (f x-m)^2) =
      (∑ x, (f x-a)^2) + (Fintype.card V : ℝ) * (a-m)^2 := by
    calc
      _ = ∑ x, ((f x-a)^2 + (2*(a-m)*(f x-a) + (a-m)^2)) := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hcenter,
          mul_zero,zero_add,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  rw [hsplit]
  exact le_add_of_nonneg_right (by positivity)

/-- Counting Cheeger bound around the actual line mean. -/
theorem line_cheeger_mean (h D : ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (hexp : ∀ S : Finset V, 2*S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ ((Finset.univ.filter (crossing tail head S)).card : ℝ))
    (hdegree : ∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
      (∑ e, (g (tail e)+g (head e))) ≤ D * ∑ v, g v)
    (f : V → ℝ) :
    let a := (∑ x, f x) / (Fintype.card V : ℝ)
    (∑ x, (f x-a)^2) ≤ (2*D/h^2) * ∑ e, (f (tail e)-f (head e))^2 := by
  obtain ⟨m,hm⟩ := line_cheeger_median tail head h D hh hD hexp hdegree f
  exact (line_mean_minimizes_sq f m).trans hm

/-- Compare arbitrary sample points on the complete lines with the
cell mean. At each line-graph edge the two lines share the same mark
value. For finite line point sets one can use maximizing sample
points, giving the sum of the pointwise maxima. -/
theorem complete_line_comparison (h D K : ℝ) (hh : 0 < h) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hexp : ∀ S : Finset V, 2*S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ ((Finset.univ.filter (crossing tail head S)).card : ℝ))
    (hdegree : ∀ g : V → ℝ, (∀ v, 0 ≤ g v) →
      (∑ e, (g (tail e)+g (head e))) ≤ D * ∑ v, g v)
    (mean sample energy : V → ℝ) (atMark : E → ℝ)
    (henergy : ∀ v, 0 ≤ energy v)
    (hsample : ∀ v, (sample v-mean v)^2 ≤ K*energy v)
    (htail : ∀ e, (atMark e-mean (tail e))^2 ≤ K * energy (tail e))
    (hhead : ∀ e, (atMark e-mean (head e))^2 ≤ K * energy (head e)) :
    let a := (∑ x, mean x) / (Fintype.card V : ℝ)
    (∑ x, (sample x-a)^2) ≤ (2*K + 8*K*D^2/h^2) * ∑ x, energy x := by
  intro a
  have hedge (e : E) : (mean (tail e)-mean (head e))^2 ≤
      (2*K)*(energy (tail e)+energy (head e)) := by
    nlinarith only [htail e,hhead e,sq_nonneg (2*atMark e-mean (tail e)-mean (head e))]
  have hgraph : (∑ e, (mean (tail e)-mean (head e))^2) ≤
      (2*K)*(D*(∑ x, energy x)) := by
    refine (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hedge e).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hdegree energy henergy) (by positivity)
  have hmeans := line_cheeger_mean tail head h D hh hD hexp hdegree mean
  change (∑ x, (mean x-a)^2) ≤ _ at hmeans
  have hpoint (x : V) : (sample x-a)^2 ≤ 2*K*energy x + 2*(mean x-a)^2 := by
    nlinarith only [hsample x,sq_nonneg (sample x-2*mean x+a)]
  refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hb := hmeans.trans (mul_le_mul_of_nonneg_left hgraph
    (show 0 ≤ 2*D/h^2 by positivity))
  calc
    _ ≤ 2*K*(∑ x, energy x) + 2*((2*D/h^2)*((2*K)*(D*(∑ x, energy x)))) := by
      gcongr
    _ = _ := by ring

end LorentzMirror.Retention
