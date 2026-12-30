import LorentzMirror.Escape.Retention.FreshKillingDecay
import LorentzMirror.Escape.Retention.PlaneProbeFlights

namespace LorentzMirror.Retention

open scoped Classical BigOperators
open Matrix

/-- A word of prescribed departure ports at a fixed decision horizon. -/
def ProbeWords (d : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Port d × ProbeWords d n

instance (d n : ℕ) : Fintype (ProbeWords d n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Port d × ProbeWords d n))

def ProbeWords.ports {d : ℕ} : {n : ℕ} → ProbeWords d n → List (Port d)
  | 0, _ => []
  | _+1, (a,w) => a :: w.ports

@[simp] theorem ProbeWords.ports_length {d n : ℕ} (w : ProbeWords d n) : w.ports.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    simp [ports,ih]

/-- A fixed-horizon decision word is equivalent to a physical list
of the same length. -/
def ProbeWords.ofPorts {d : ℕ} (w : List (Port d)) : ProbeWords d w.length :=
  match w with
  | [] => ()
  | b :: w => (b,ofPorts w)

@[simp] theorem ProbeWords.ports_ofPorts {d : ℕ} (w : List (Port d)) :
    (ProbeWords.ofPorts w).ports = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ofPorts,ports,ih]

theorem ProbeWords.ports_injective {d n : ℕ} :
    Function.Injective (ProbeWords.ports (d := d) (n := n)) := by
  induction n with
  | zero => intro x y _; cases x; cases y; rfl
  | succ n ih =>
    intro x y h
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    obtain ⟨he,hxy⟩ := List.cons.injEq .. |>.mp h
    exact Prod.ext he (ih hxy)

@[simp] theorem ProbeWords.ports_cast {d n m : ℕ} (h : n = m) (w : ProbeWords d n) :
    (cast (congrArg (ProbeWords d) h) w).ports = w.ports := by
  cases h
  rfl

namespace ExteriorLinks

variable {ι : Type*} [Fintype ι] {d : ℕ} (L : ExteriorLinks ι d)

/-- Executing prescribed fresh departures counts one decision per
transition. A killed word has zero weight in every endpoint payoff. -/
noncomputable def wordPayoff (p : ℝ) (reward : ι × Port d → ℝ) :
    List (Port d) → (ι × Port d) → ℝ
  | [], x => reward x
  | b :: w, x => freshScatter p x.2.opposite b *
    (L.move (x.1,b)).elim 0 (fun y => wordPayoff p reward w (y.1,y.2.opposite))

/-- Sum over the actual killed paths at the deterministic clock.
The word expansion includes repeated sites and exterior transitions. -/
theorem forwardApply_iterate_eq_word_sum (p : ℝ) (reward : ι × Port d → ℝ)
    (n : ℕ) (x : ι × Port d) :
    (L.forwardApply p)^[n] reward x =
      ∑ w : ProbeWords d n, L.wordPayoff p reward w.ports x := by
  induction n generalizing x with
  | zero =>
    change reward x = ∑ _ : Unit, reward x
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change _ = ∑ z : Port d × ProbeWords d n, L.wordPayoff p reward (z.1 :: z.2.ports) x
    rw [Fintype.sum_prod_type]
    nth_rw 1 [forwardApply]
    unfold scatterForward scatterApply
    refine Finset.sum_congr rfl fun b _ => ?_
    change freshScatter p x.2.opposite b * L.forwardPull ((L.forwardApply p)^[n] reward) (x.1,b) = _
    rw [forwardPull_eq_move]
    cases h : L.move (x.1,b) with
    | none => simp [wordPayoff,h]
    | some y =>
      simp only [wordPayoff,h,Option.elim_some,← Finset.mul_sum]
      rw [ih]

theorem wordPayoff_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (reward : ι × Port d → ℝ)
    (hr : ∀ x, 0 ≤ reward x) (w : List (Port d)) (x : ι × Port d) :
    0 ≤ L.wordPayoff p reward w x := by
  induction w generalizing x with
  | nil => exact hr x
  | cons b w ih =>
    simp only [wordPayoff]
    apply mul_nonneg (freshScatter_nonneg hp _ _)
    cases L.move (x.1,b)
    · exact le_rfl
    · exact ih _

/-- The exact killed trace of a word, in velocity coordinates. -/
def wordArrival : List (Port d) → (ι × Port d) → Option (ι × Port d)
  | [], x => some x
  | b :: w, x => (L.move (x.1,b)).bind fun y => wordArrival w (y.1,y.2.opposite)

/-- The unrestricted fresh word probability, when each step transports
the chosen outgoing direction to the next incoming velocity. -/
noncomputable def freeWordWeight (p : ℝ) : List (Port d) → Port d → ℝ
  | [], _ => 1
  | b :: w, a => freshScatter p a.opposite b * freeWordWeight p w b

theorem freeWordWeight_sum (p : ℝ) (N : ℕ) (a : Port d) :
    (∑ w : ProbeWords d N, freeWordWeight p w.ports a) = 1 := by
  induction N generalizing a with
  | zero =>
    change (∑ _ : Unit, (1 : ℝ)) = 1
    simp
  | succ N ih =>
    change (∑ z : Port d × ProbeWords d N,
      freshScatter p a.opposite z.1 * freeWordWeight p z.2.ports z.1) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ih,mul_one]
    exact freshScatter_row_sum p a.opposite

theorem freeWordWeight_append (p : ℝ) (u v : List (Port d)) (a : Port d) :
    freeWordWeight p (u++v) a =
      freeWordWeight p u a * freeWordWeight p v (u.getLast?.getD a) := by
  induction u generalizing a with
  | nil => simp [freeWordWeight]
  | cons b u ih =>
    have h : (b::u).getLast?.getD a = u.getLast?.getD b := by cases u <;> rfl
    rw [List.cons_append,freeWordWeight,ih,freeWordWeight,h,mul_assoc]

/-- Padding the unused portion of an unrestricted suffix to a
fixed longer horizon keeps its exact prefix probability. -/
theorem freeWordWeight_sum_padded_suffix (p : ℝ) (u : List (Port d)) (N : ℕ) (a : Port d) :
    (∑ w : ProbeWords d N, freeWordWeight p (u++w.ports) a) = freeWordWeight p u a := by
  simp only [freeWordWeight_append,← Finset.mul_sum,freeWordWeight_sum,mul_one]

/-- Summing all length-`R` padded words with the prescribed initial
suffix `u` gives exactly the unpadded suffix mass. The full padding
space is common to every selected-length tuple. -/
theorem freeWordWeight_sum_fixed_prefix {d : ℕ} (p : ℝ) (a : Port d)
    (u : List (Port d)) (R : ℕ) (hR : u.length ≤ R) :
    (∑ w ∈ Finset.univ.filter (fun w : ProbeWords d R => w.ports.take u.length = u),
      freeWordWeight p w.ports a) = freeWordWeight p u a := by
  classical
  let S := Finset.univ.filter (fun w : ProbeWords d R => w.ports.take u.length = u)
  let append (v : ProbeWords d (R-u.length)) : ProbeWords d R :=
    cast (congrArg (ProbeWords d) (show (u++v.ports).length = R by
      simp only [List.length_append,ProbeWords.ports_length]; omega)) (ProbeWords.ofPorts (u++v.ports))
  have happ (v : ProbeWords d (R-u.length)) : (append v).ports = u++v.ports := by
    have he : (u++v.ports).length = R := by
      simp only [List.length_append,ProbeWords.ports_length]
      omega
    exact (ProbeWords.ports_cast he (ProbeWords.ofPorts (u++v.ports))).trans (ProbeWords.ports_ofPorts _)
  have hinj : Function.Injective append := by
    intro v z h
    apply ProbeWords.ports_injective
    have hp := congrArg ProbeWords.ports h
    rw [happ,happ] at hp
    exact List.append_cancel_left hp
  have himg : (Finset.univ : Finset (ProbeWords d (R-u.length))).image append = S := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [happ]⟩
    · intro hw
      have hw' := (Finset.mem_filter.mp hw).2
      let suffix := w.ports.drop u.length
      have hlen : suffix.length = R-u.length := by simp [suffix,List.length_drop]
      let v : ProbeWords d (R-u.length) := cast (congrArg (ProbeWords d) hlen)
        (ProbeWords.ofPorts suffix)
      have hv : v.ports = suffix := by
        exact (ProbeWords.ports_cast hlen (ProbeWords.ofPorts suffix)).trans (ProbeWords.ports_ofPorts _)
      refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,ProbeWords.ports_injective ?_⟩
      rw [happ,hv,← hw']
      exact List.take_append_drop _ _
  change (∑ w ∈ S, freeWordWeight p w.ports a) = _
  rw [← himg,Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [happ]
  exact freeWordWeight_sum_padded_suffix p u _ a

/-- For an arbitrary physical region, if every live transition from a
site in the region is a physical unit step within it, surviving words
are exactly weighted by their unrestricted prefix probabilities.
The inequality keeps the full unrestricted probability at each target. -/
theorem wordPayoff_le_free {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (location : ι → Site d) (region : Set ι)
    (localStep : ∀ {x b y}, x ∈ region → L.move (x,b) = some y →
      y.1 ∈ region ∧ location y.1 = location x+b.displacement ∧ y.2.opposite = b)
    (z : Site d) (w : List (Port d)) (x : ι × Port d) (hx : x.1 ∈ region) :
    L.wordPayoff p (fun y => if location y.1 = z then 1 else 0) w x ≤
      if location x.1 + (w.map Port.displacement).sum = z then freeWordWeight p w x.2 else 0 := by
  induction w generalizing x with
  | nil => simp [wordPayoff,freeWordWeight]
  | cons b w ih =>
    cases hm : L.move (x.1,b) with
    | none =>
      have hw : ∀ (w : List (Port d)) (a : Port d), 0 ≤ freeWordWeight p w a := by
        intro v
        induction v with
        | nil => intro a; norm_num [freeWordWeight]
        | cons c v ih' =>
          intro a
          exact mul_nonneg (freshScatter_nonneg hp _ _) (ih' _)
      simp only [wordPayoff,hm,Option.elim_none,mul_zero]
      split
      · exact hw _ _
      · exact le_rfl
    | some y =>
      obtain ⟨hy,hs,hv⟩ := localStep hx hm
      have h := ih (y.1,y.2.opposite) hy
      simp only [wordPayoff,hm,Option.elim_some,List.map_cons,List.sum_cons,freeWordWeight]
      rw [← add_assoc,← hs]
      simpa only [hv,mul_ite,mul_zero] using mul_le_mul_of_nonneg_left h (freshScatter_nonneg hp x.2.opposite b)

end ExteriorLinks

end LorentzMirror.Retention
