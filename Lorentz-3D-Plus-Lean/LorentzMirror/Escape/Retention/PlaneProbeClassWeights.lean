import LorentzMirror.Escape.Retention.PlaneProbeAxisTail
import LorentzMirror.Escape.Retention.PlaneProbeFlightWeights
import LorentzMirror.Escape.Retention.PlaneProbeSelectionTail
import LorentzMirror.Escape.Retention.PlaneProbeParse

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators

noncomputable def transverseWordWeight {d : ℕ} (a : Port d) : List (Port d) → ℝ
  | [] => 1
  | b :: w => transverseDirection a b * transverseWordWeight b w

theorem transverseWordWeight_nonneg {d : ℕ} (hd : 2 ≤ d) (a : Port d) (w : List (Port d)) :
    0 ≤ transverseWordWeight a w := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 ≤ 2*((d : ℝ)-1) := by linarith
  induction w generalizing a with
  | nil => exact zero_le_one
  | cons b w ih =>
    simp only [transverseWordWeight]
    apply mul_nonneg _ (ih b)
    unfold transverseDirection
    split <;> positivity

theorem transverseWordWeight_sum {d : ℕ} (hd : 2 ≤ d) (a : Port d) (N : ℕ) :
    (∑ w : ProbeWords d N, transverseWordWeight a w.ports) = 1 := by
  induction N generalizing a with
  | zero =>
    change (∑ _ : Unit, (1 : ℝ)) = 1
    simp
  | succ N ih =>
    change (∑ w : Port d × ProbeWords d N, transverseDirection a w.1 *
      transverseWordWeight w.1 w.2.ports) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ih,mul_one]
    exact transverseDirection_sum hd a

private theorem geomLength_weight_sum (u M : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    (∑ lens : Fin u → Fin M, ∏ i, t*(1-t)^(lens i).val) ≤ 1 := by
  have ht0 := ht.1.le
  have hq := sub_nonneg.mpr ht.2
  have hgeom : (∑ j : Fin M, t*(1-t)^j.val) ≤ 1 := by
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range,mul_comm]
    have he := geom_sum_mul_of_le_one (show 1-t ≤ (1 : ℝ) by linarith) M
    rw [show 1-(1-t)=t by ring] at he
    exact he.le.trans (sub_le_self _ (pow_nonneg hq _))
  rw [← Fintype.prod_sum (fun (_ : Fin u) (j : Fin M) => t*(1-t)^j.val)]
  exact (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    (fun _ _ => hgeom)).trans_eq (by simp)

/-- The weights of the classes used by the plane atom proof sum
to at most one. Each class fixes directions, all unselected run
lengths and a *padded* future word, independent of the selected run
lengths. In particular truncating at the clock creates no factor
from the number of residual suffixes. -/
theorem planeProbe_class_weights_le_one {d : ℕ} (hd : 2 ≤ d) (a : Port d)
    (N u M R : ℕ) (p t : ℝ) (ht : t ∈ Set.Ioc 0 1) :
    (∑ dirs : ProbeWords d N,
      ∑ lens : Fin u → Fin M,
      ∑ tail : ProbeWords d R,
        transverseWordWeight a dirs.ports * (∏ i, t*(1-t)^(lens i).val) *
          freeWordWeight p tail.ports (dirs.ports.getLast?.getD a)) ≤ 1 := by
  simp only [← Finset.mul_sum,freeWordWeight_sum,mul_one]
  calc
    _ ≤ ∑ dirs : ProbeWords d N, transverseWordWeight a dirs.ports * 1 := by
      refine Finset.sum_le_sum fun dirs _ => ?_
      exact mul_le_mul_of_nonneg_left (geomLength_weight_sum u M ht)
        (transverseWordWeight_nonneg hd _ _)
    _ = 1 := by simp [transverseWordWeight_sum hd]

/-- The avoid recursion is exactly the direction-word mass of
missing the prescribed axis. -/
theorem transverseAvoid_eq_word_sum {d : ℕ} (a : Port d) (z : Fin d) (N : ℕ) :
    transverseAvoid z N a =
      ∑ w : ProbeWords d N,
        if ∀ b ∈ w.ports, b.1 ≠ z then transverseWordWeight a w.ports else 0 := by
  induction N generalizing a with
  | zero =>
    have hc : Fintype.card (ProbeWords d 0) = 1 := by change Fintype.card Unit = 1; simp
    simp [transverseAvoid,ProbeWords.ports,transverseWordWeight,hc]
  | succ N ih =>
    rw [transverseAvoid]
    change _ = ∑ w : Port d × ProbeWords d N,
      if ∀ b ∈ w.1 :: w.2.ports, b.1 ≠ z then
        transverseDirection a w.1 * transverseWordWeight w.1 w.2.ports else 0
    nth_rw 2 [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.1 = z
    · simp [hb]
    · simp only [List.forall_mem_cons,hb]
      rw [ih b,Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        split <;> simp_all

/-- Quantitative axis-selection failure for all specified normal
and tangential axes at once. The first anonymous direction choice
is paid even if it begins on the target axis. -/
theorem planeProbe_direction_selection_failure_le {d : ℕ} (hd : 2 ≤ d)
    (desired : Finset (Fin d)) (a : Port d) (N : ℕ) :
    (∑ w : ProbeWords d (N+1),
      if ∃ z ∈ desired, ∀ b ∈ w.ports, b.1 ≠ z then transverseWordWeight a w.ports else 0)
      ≤ (desired.card : ℝ)*(1-1/((d : ℝ)-1))^N := by
  classical
  have hu (w : ProbeWords d (N+1)) :
      (if ∃ z ∈ desired, ∀ b ∈ w.ports, b.1 ≠ z then transverseWordWeight a w.ports else 0) ≤
        ∑ z ∈ desired, if ∀ b ∈ w.ports, b.1 ≠ z then transverseWordWeight a w.ports else 0 := by
    by_cases h : ∃ z ∈ desired, ∀ b ∈ w.ports, b.1 ≠ z
    · obtain ⟨z,hz,hmiss⟩ := h
      rw [ite_eq_left ⟨z,hz,hmiss⟩]
      have hs := Finset.single_le_sum (s := desired)
        (f := fun z => if ∀ b ∈ w.ports, b.1 ≠ z then transverseWordWeight a w.ports else 0)
        (fun _ _ => by split <;> first | exact transverseWordWeight_nonneg hd _ _ | exact le_rfl)
        hz
      simpa only [ite_eq_left hmiss] using hs
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by split <;> first | exact transverseWordWeight_nonneg hd _ _ | exact le_rfl
  refine (Finset.sum_le_sum fun w _ => hu w).trans ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ desired, transverseAvoid z (N+1) a := by
      exact Finset.sum_congr rfl fun z _ => (transverseAvoid_eq_word_sum a z (N+1)).symm
    _ ≤ ∑ _ ∈ desired, (1-1/((d : ℝ)-1))^N :=
      Finset.sum_le_sum fun z _ => transverseAvoid_succ_le hd z a N
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

private theorem ProbeFlight.transverseFrom_append {d : ℕ}
    (a : Port d) (u v : List (ProbeFlight d)) :
    ProbeFlight.transverseFrom a (u++v) ↔
      ProbeFlight.transverseFrom a u ∧ ProbeFlight.transverseFrom (u.getLast?.elim a Prod.fst) v := by
  induction u generalizing a with
  | nil => simp [ProbeFlight.transverseFrom]
  | cons f u ih =>
    have he : (f::u).getLast?.elim a Prod.fst = u.getLast?.elim f.1 Prod.fst := by
      cases u <;> rfl
    rw [he,List.cons_append,ProbeFlight.transverseFrom,ProbeFlight.transverseFrom,ih]
    exact and_assoc.symm

private theorem freeWordWeight_complete_prefix {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (a : Port d) (fs : List (ProbeFlight d)) (tail : List (Port d))
    (h : ProbeFlight.transverseFrom a fs) :
    freeWordWeight p (fs.flatMap ProbeFlight.word ++ tail) a =
      (freshTransverseProb d p)^fs.length *
        (1-freshTransverseProb d p)^(fs.map Prod.snd).sum *
        transverseWordWeight a (fs.map Prod.fst) *
        freeWordWeight p tail (fs.getLast?.elim a Prod.fst) := by
  induction fs generalizing a with
  | nil => simp [transverseWordWeight]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := h
    have hlast : (f::fs).getLast?.elim a Prod.fst = fs.getLast?.elim f.1 Prod.fst := by cases fs <;> rfl
    rw [List.flatMap_cons,ProbeFlight.word,List.cons_append,List.cons_append,
      freeWordWeight,List.append_assoc,freeWordWeight_replicate_append,
      ih f.1 hs,freshScatter_transverseDirection hd p a f.1 hf,hlast]
    simp only [List.length_cons,List.map_cons,List.sum_cons,transverseWordWeight,pow_succ,pow_add]
    ring

/-- Exact factorization of a positive-mass word parsed at the
deterministic horizon, including the following turn that certifies
completion. The resulting suffix is weighted under its actual
incoming direction. This supplies the class weight used in the
physical atom bound. -/
theorem decodeCompleteTurnPrefix_exact_weight {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {a : Port d} {w : List (Port d)} {N : ℕ} {history : ProbeTurnPrefix d N}
    (h : decodeCompleteTurnPrefix a w N = some history) (hpos : 0 < freeWordWeight p w a) :
    ∃ next suffix, w = List.replicate history.firstStraight a ++
        ((List.ofFn fun i : Fin N => (history.departure i, history.extraStraight i)).flatMap ProbeFlight.word) ++
        next::suffix ∧
      suffix.length = w.length-history.timeThroughFollowingTurn ∧
      freeWordWeight p w a =
        (freshTransverseProb d p)^(N+1) *
        (1-freshTransverseProb d p)^(history.firstStraight + ∑ i, history.extraStraight i) *
        transverseWordWeight a ((List.ofFn history.departure) ++ [next]) *
        freeWordWeight p suffix next := by
  let result := parseProbeFlights a w
  have htr := parseProbeFlights_transverse hp a w hpos
  unfold decodeCompleteTurnPrefix at h
  change (if ht : N < result.2.length then some _ else none) = some history at h
  split at h
  · rename_i hN
    have hh := Option.some.inj h
    subst history
    obtain ⟨f,fs,hfs⟩ : ∃ f fs, result.2.drop N = f::fs := by
      cases he : result.2.drop N with
      | nil =>
        have hz := congrArg List.length he
        rw [List.length_drop,List.length_nil] at hz
        omega
      | cons f fs => exact ⟨f,fs,rfl⟩
    let slice := result.2.take N
    let suffix := List.replicate f.2 f.1 ++ fs.flatMap ProbeFlight.word
    have hlen : slice.length = N := by simp [slice,List.length_take,min_eq_left hN.le]
    have htake : (List.ofFn fun i : Fin N =>
        ((result.2.get ⟨i.val,i.isLt.trans hN⟩).1,(result.2.get ⟨i.val,i.isLt.trans hN⟩).2)) = slice := by
      apply List.ext_getElem
      · simp [hlen]
      · intro l hl hr
        simp [slice]
    have hport : (List.ofFn fun i : Fin N => (result.2.get ⟨i.val,i.isLt.trans hN⟩).1) =
        slice.map Prod.fst := by
      rw [← htake,List.map_ofFn]
      rfl
    have hextra : (slice.map Prod.snd).sum = ∑ i : Fin N, (result.2.get ⟨i.val,i.isLt.trans hN⟩).2 := by
      rw [← htake,List.map_ofFn,List.sum_ofFn]
      rfl
    have hsplit : slice ++ f :: fs = result.2 := by
      rw [← hfs]
      exact List.take_append_drop _ _
    have htrans : ProbeFlight.transverseFrom a (slice++[(f.1,(0 : ℕ))]) := by
      change ProbeFlight.transverseFrom a result.2 at htr
      rw [← hsplit,ProbeFlight.transverseFrom_append] at htr
      exact (ProbeFlight.transverseFrom_append _ _ _).mpr ⟨htr.1,htr.2.1,trivial⟩
    have hre : w = List.replicate result.1 a ++
        (slice++[(f.1,(0 : ℕ))]).flatMap ProbeFlight.word ++ suffix := by
      rw [← parseProbeFlights_reconstruct a w]
      change List.replicate result.1 a ++ result.2.flatMap ProbeFlight.word = _
      rw [← hsplit,List.flatMap_append,List.flatMap_append]
      simp [suffix,ProbeFlight.word,List.append_assoc]
    have hword : w = List.replicate result.1 a ++ slice.flatMap ProbeFlight.word ++ f.1::suffix := by
      simpa [ProbeFlight.word,List.append_assoc] using hre
    refine ⟨f.1,suffix,?_,?_,?_⟩
    · change w = List.replicate result.1 a ++ (List.ofFn fun i : Fin N =>
        ((result.2.get ⟨i.val,i.isLt.trans hN⟩).1,(result.2.get ⟨i.val,i.isLt.trans hN⟩).2)).flatMap
          ProbeFlight.word ++ f.1::suffix
      rw [htake]
      exact hword
    · have hx := congrArg List.length hword
      simp only [List.length_append,List.length_replicate,List.length_cons] at hx
      have hs : (slice.flatMap ProbeFlight.word).length = ∑ i : Fin N,
          ((result.2.get ⟨i.val,i.isLt.trans hN⟩).2+1) := by
        rw [← htake]
        induction N with
        | zero => simp
        | succ n _ =>
          -- Sum the lengths of the serialized completed flights.
          rw [List.length_flatMap,List.map_ofFn,List.sum_ofFn]
          simp [ProbeFlight.word,Nat.add_comm]
      rw [hs] at hx
      change suffix.length = w.length - (result.1 +
        (∑ i : Fin N, ((result.2.get ⟨i.val,i.isLt.trans hN⟩).2+1)) + 1)
      omega
    · change freeWordWeight p w a = _ * _ *
        transverseWordWeight a
          ((List.ofFn fun i : Fin N => (result.2.get ⟨i.val,i.isLt.trans hN⟩).1) ++ [f.1]) *
            freeWordWeight p suffix f.1
      rw [hport]
      nth_rw 1 [hre]
      rw [List.append_assoc,freeWordWeight_replicate_append,
        freeWordWeight_complete_prefix hd p a _ _ htrans]
      simp [List.length_append,hlen,List.map_append,hextra,pow_add]
      ring
  · contradiction

private theorem geom_flight_split {N k : ℕ} (e : Fin (k+1) ↪ Fin N)
    (lengths : Fin N → ℕ) (q t : ℝ) :
    (∏ i ∈ Finset.univ \ (Finset.univ.image e), t*q^(lengths i)) *
      (t^(k+1)*q^(∑ i, lengths (e i))) =
        t^N*q^(∑ i, lengths i) := by
  classical
  have himage :
      (∏ i ∈ Finset.univ.image e, t*q^(lengths i)) =
        t^(k+1)*q^(∑ i, lengths (e i)) := by
    rw [Finset.prod_image (fun _ _ _ _ h => e.injective h),Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
  rw [← himage,Finset.prod_sdiff (Finset.subset_univ _), Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]

/-- On the actual selected fresh word, the first-selected flights
carry exactly the original independent geometric tuple weight.
The remaining coefficient uses the first straight segment,
unselected lengths, transverse directions, and the residual suffix.
Padding that suffix keeps this coefficient's exact marginal mass. -/
theorem decodeSelectedFlight_exact_weight {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {a : Port d} {w : List (Port d)} {N k : ℕ} {history : ProbeTurnPrefix d N}
    (h : decodeCompleteTurnPrefix a w N = some history) (hpos : 0 < freeWordWeight p w a)
    (desired : Fin (k+1) ↪ Fin d) (cover : history.hasAllAxes desired) :
    let t := freshTransverseProb d p
    let chosen := history.selectedFlight desired cover
    let extra := history.extraStraight
    ∃ next suffix,
      w = List.replicate history.firstStraight a ++
        ((List.ofFn fun i : Fin N => (history.departure i,extra i)).flatMap ProbeFlight.word) ++
        next::suffix ∧ suffix.length = w.length-history.timeThroughFollowingTurn ∧
      freeWordWeight p w a =
        (t*(1-t)^history.firstStraight *
          (∏ i ∈ Finset.univ \ (Finset.univ.image chosen), t*(1-t)^(extra i)) *
          transverseWordWeight a ((List.ofFn history.departure) ++ [next]) *
          freeWordWeight p suffix next) *
        (t^(k+1)*(1-t)^(∑ i, extra (chosen i))) := by
  intro t chosen extra
  obtain ⟨next,suffix,hword,hlen,hw⟩ := decodeCompleteTurnPrefix_exact_weight hd hp h hpos
  refine ⟨next,suffix,hword,hlen,?_⟩
  rw [hw]
  change t^(N+1)*(1-t)^(history.firstStraight+∑ i, extra i) * _ * _ = _
  rw [pow_succ,pow_add]
  have hs := geom_flight_split chosen extra (1-t) t
  linear_combination - (t*(1-t)^history.firstStraight *
      transverseWordWeight a ((List.ofFn history.departure) ++ [next]) *
      freeWordWeight p suffix next) * hs

/-- A selected physical word's mass is recovered by summing the
normalized padded continuation over the exact prefix that was
observed. The padding horizon can be chosen uniformly for all
selected tuples. -/
theorem decodeSelectedFlight_exact_padded_weight {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) {a : Port d} {w : List (Port d)} {N k : ℕ}
    {history : ProbeTurnPrefix d N} (h : decodeCompleteTurnPrefix a w N = some history)
    (hpos : 0 < freeWordWeight p w a)
    (desired : Fin (k+1) ↪ Fin d) (cover : history.hasAllAxes desired)
    (R : ℕ) (hR : w.length ≤ R) :
    let t := freshTransverseProb d p
    let chosen := history.selectedFlight desired cover
    let extra := history.extraStraight
    ∃ next suffix,
      w = List.replicate history.firstStraight a ++
        ((List.ofFn fun i : Fin N => (history.departure i,extra i)).flatMap ProbeFlight.word) ++
        next::suffix ∧ suffix.length = w.length-history.timeThroughFollowingTurn ∧
      freeWordWeight p w a =
        ∑ v ∈ Finset.univ.filter (fun v : ProbeWords d R => v.ports.take suffix.length = suffix),
          (t*(1-t)^history.firstStraight *
            (∏ i ∈ Finset.univ \ (Finset.univ.image chosen), t*(1-t)^(extra i)) *
            transverseWordWeight a ((List.ofFn history.departure) ++ [next]) *
            freeWordWeight p v.ports next) *
          (t^(k+1)*(1-t)^(∑ i, extra (chosen i))) := by
  intro t chosen extra
  obtain ⟨next,suffix,hword,hlen,hw⟩ := decodeSelectedFlight_exact_weight hd hp h hpos desired cover
  refine ⟨next,suffix,hword,hlen,?_⟩
  have hs : suffix.length ≤ R := by rw [hlen]; omega
  have hpad := freeWordWeight_sum_fixed_prefix p next suffix R hs
  rw [hw,← hpad]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rfl

end LorentzMirror.Retention
