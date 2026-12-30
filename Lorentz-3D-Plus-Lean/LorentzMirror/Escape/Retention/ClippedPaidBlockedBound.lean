import LorentzMirror.Escape.Retention.ClippedPaidFlightEncoding
import LorentzMirror.Escape.Retention.ClippedBlockedFlight

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- No mass is lost or renormalized when deterministic-time
departures are expanded into completed flight choices. -/
theorem adaptiveFlightKernel_payoff_expand {C : ℕ} (p : ℝ) (x : FlightVelocity width)
    (reward : List (FlightChoice d C) → ℝ) (n : ℕ) (h : List (FlightChoice d C)) :
    report.paidFlightWordWeight p h.reverse x *
      probePayoff (report.adaptiveFlightKernel p x) reward n h =
    ∑ t : Fin n → FlightChoice d C, report.paidFlightWordWeight p (h.reverse++List.ofFn t) x *
      reward ((List.ofFn t).reverse++h) := by
  induction n generalizing h with
  | zero => simp [probePayoff]
  | succ n ih =>
      rw [probePayoff,Finset.mul_sum,← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => FlightChoice d C))
        (fun t => report.paidFlightWordWeight p (h.reverse++List.ofFn (Fin.cons t.1 t.2)) x *
          reward ((List.ofFn (Fin.cons t.1 t.2)).reverse++h)) _ (by intro t; rfl),
        Fintype.sum_prod_type (α₁ := FlightChoice d C) (α₂ := Fin n → FlightChoice d C)]
      apply Finset.sum_congr rfl
      intro a _
      have he := report.paidFlightWordWeight_snoc p x h.reverse a
      rw [List.reverse_reverse] at he
      rw [← mul_assoc,← he]
      have hrec := ih (a::h)
      simp only [List.reverse_cons] at hrec
      rw [hrec]
      apply Finset.sum_congr rfl
      intro t _
      simp [List.ofFn_succ,List.append_assoc]

/-- The original weight of a paid chronological word is
nonnegative even if its final choice kills. -/
theorem paidFlightWordWeight_nonneg {C : ℕ} {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (w : List (FlightChoice d C)) (x : FlightVelocity width) :
    0 ≤ report.paidFlightWordWeight p w x := by
  induction w generalizing x with
  | nil => simp [paidFlightWordWeight]
  | cons a w ih =>
      rw [paidFlightWordWeight]
      refine mul_nonneg (report.flightChoiceWeight_nonneg hd hp _ _) ?_
      cases report.flightChoiceNext x a with
      | none => simp; split <;> positivity
      | some y => exact ih y


/-- Charge distinct physical prefixes ending at their blocked
turn to the adaptive blocked-choice mass at their actual flight
index. The encoding is injective because its expansion recovers
the original physical departures. -/
theorem paidPhysicalBlockedWords_le_prefix {C : ℕ} {p : ℝ}
    (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) (cap n : ℕ)
    (retired : List (FlightChoice d C) → Finset (ClippedProbeRow (d := d) width))
    (words : Finset (List (Port d)))
    (hencoded : ∀ w ∈ words, ∃ t : Fin n → FlightChoice d C, ∃ a : FlightChoice d C,
      ∃ y z u : FlightVelocity width,
        report.expandPaidFlights (List.ofFn t++[a]) x = (some w,some z) ∧
        report.flightChoiceReplay x (List.ofFn t).reverse = some y ∧
        report.flightTrace y a.1.val = some u ∧
        ((report.flightRowStock cap (u.1,a.2)) ∩ retired (List.ofFn t).reverse).Nonempty ∧
        report.paidFlightWordWeight p (List.ofFn t++[a]) x =
          report.exteriorLinks.wordPayoff p (fun _ => 1) w x) :
    (∑ w ∈ words, report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      probePayoff (report.adaptiveFlightKernel p x)
        (fun h => (report.flightChoiceReplay x h).elim 0 fun y =>
          ∑ a : FlightChoice d C, report.blockedFlightChoiceCost p cap (retired h) y a) n [] := by
  let Q := (Fin n → FlightChoice d C) × FlightChoice d C
  let cost (q : Q) :=
    let h := (List.ofFn q.1).reverse
    report.paidFlightWordWeight p (List.ofFn q.1) x *
      ((report.flightChoiceReplay x h).elim 0 fun y =>
        report.blockedFlightChoiceCost p cap (retired h) y q.2)
  have hex (w : ↥words) : ∃ q : Q, ∃ y z u : FlightVelocity width,
      report.expandPaidFlights (List.ofFn q.1++[q.2]) x = (some w.val,some z) ∧
      report.flightChoiceReplay x (List.ofFn q.1).reverse = some y ∧
      report.flightTrace y q.2.1.val = some u ∧
      ((report.flightRowStock cap (u.1,q.2.2)) ∩ retired (List.ofFn q.1).reverse).Nonempty ∧
      report.paidFlightWordWeight p (List.ofFn q.1++[q.2]) x =
        report.exteriorLinks.wordPayoff p (fun _ => 1) w.val x := by
    obtain ⟨t,a,y,z,u,h⟩ := hencoded w.val w.property
    exact ⟨(t,a),y,z,u,h⟩
  let enc (w : ↥words) : Q := (hex w).choose
  have hdata (w : ↥words) := (hex w).choose_spec
  have hinj : Function.Injective enc := by
    intro w v he
    obtain ⟨_,zw,_,hw,_,_,_,_⟩ := hdata w
    obtain ⟨_,zv,_,hv,_,_,_,_⟩ := hdata v
    change report.expandPaidFlights (List.ofFn (enc w).1++[(enc w).2]) x = _ at hw
    change report.expandPaidFlights (List.ofFn (enc v).1++[(enc v).2]) x = _ at hv
    rw [he] at hw
    exact Subtype.ext (Option.some.inj (congrArg Prod.fst (hw.symm.trans hv)))
  have hcost (w : ↥words) : cost (enc w) = report.exteriorLinks.wordPayoff p (fun _ => 1) w.val x := by
    obtain ⟨y,_,u,_,hy,hu,hblocked,hm⟩ := hdata w
    change report.flightChoiceReplay x (List.ofFn (enc w).1).reverse = some y at hy
    change report.flightTrace y (enc w).2.1.val = some u at hu
    change ((report.flightRowStock cap (u.1,(enc w).2.2)) ∩ retired (List.ofFn (enc w).1).reverse).Nonempty at hblocked
    change report.paidFlightWordWeight p (List.ofFn (enc w).1++[(enc w).2]) x = _ at hm
    simpa only [cost,report.paidFlightWordWeight_snoc,adaptiveFlightKernel,hy,Option.elim_some,
      blockedFlightChoiceCost,hu,if_pos hblocked] using hm
  have hnonneg (q : Q) : 0 ≤ cost q := by
    unfold cost
    refine mul_nonneg (report.paidFlightWordWeight_nonneg hd hp _ _) ?_
    cases report.flightChoiceReplay x (List.ofFn q.1).reverse with
    | none => exact le_rfl
    | some y =>
        simp only [Option.elim_some,blockedFlightChoiceCost]
        cases report.flightTrace y q.2.1.val with
        | none => exact le_rfl
        | some u =>
            simp only [Option.elim_some]
            split
            · exact report.flightChoiceWeight_nonneg hd hp _ _
            · exact le_rfl
  calc
    _ = ∑ w : ↥words, cost (enc w) := by
      rw [← Finset.sum_attach words]
      exact Finset.sum_congr rfl fun w _ => (hcost w).symm
    _ = ∑ q ∈ Finset.univ.image enc, cost q := by
      symm
      exact Finset.sum_image (fun a _ b _ he => hinj he)
    _ ≤ ∑ q : Q, cost q := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun q _ _ => hnonneg q)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have h := report.adaptiveFlightKernel_payoff_expand p x
        (fun h => (report.flightChoiceReplay x h).elim 0 fun y =>
          ∑ a : FlightChoice d C, report.blockedFlightChoiceCost p cap (retired h) y a) n []
      simp only [List.reverse_nil,List.nil_append,List.append_nil,paidFlightWordWeight,one_mul] at h
      rw [h]
      refine Finset.sum_congr rfl fun t _ => ?_
      cases ht : report.flightChoiceReplay x (List.ofFn t).reverse with
      | none => simp [cost,ht]
      | some y => simp [cost,ht,Finset.mul_sum]


/-- The retired list for an adaptive flight history is read from
the reconstructed physical prefix. A dead history is irrelevant. -/
noncomputable def physicalRetiredChoiceRows {C : ℕ} (x : FlightVelocity width)
    (rows : List (Port d) → Finset (ClippedProbeRow (d := d) width))
    (h : List (FlightChoice d C)) : Finset (ClippedProbeRow (d := d) width) :=
  (report.expandPaidFlights h.reverse x).1.elim ∅ rows

/-- A physical prefix ending at a blocked, still-live transverse
turn. The earlier portion is an actual completed capped tape. -/
structure PhysicalBlockedWord (C cap n : ℕ) (x : FlightVelocity width)
    (rows : List (Port d) → Finset (ClippedProbeRow (d := d) width))
    (w : List (Port d)) where
  prefixWord : List (Port d)
  completed : List (FirstFlightReport width)
  start : FlightVelocity width
  arrival : FlightVelocity width
  next : FlightVelocity width
  straightPart : List (Port d)
  straightLength : Fin C
  departure : Port d
  count : completed.length = n
  tape : report.LiveFlightTape x prefixWord completed 0 start
  short : ∀ r ∈ completed, r.straightLength < C
  transverse : ∀ r ∈ completed, r.departure.1 ≠ r.arrival.2.1
  straightReplay : report.straightWord start straightLength.val = some (straightPart,arrival)
  departureTurn : departure.1 ≠ arrival.2.1
  move : report.exteriorLinks.move (arrival.1,departure) = some next
  blocked : ((report.flightRowStock cap (arrival.1,departure)) ∩ rows prefixWord).Nonempty
  reconstruct : w = prefixWord++straightPart++[departure]

theorem PhysicalBlockedWord.encoding {C cap n : ℕ} {p : ℝ} {x : FlightVelocity width}
    {rows : List (Port d) → Finset (ClippedProbeRow (d := d) width)} {w : List (Port d)}
    (h : report.PhysicalBlockedWord C cap n x rows w) :
    ∃ t : Fin n → FlightChoice d C, ∃ a : FlightChoice d C, ∃ y z u : FlightVelocity width,
      report.expandPaidFlights (List.ofFn t++[a]) x = (some w,some z) ∧
      report.flightChoiceReplay x (List.ofFn t).reverse = some y ∧
      report.flightTrace y a.1.val = some u ∧
      ((report.flightRowStock cap (u.1,a.2)) ∩
        report.physicalRetiredChoiceRows x rows (List.ofFn t).reverse).Nonempty ∧
      report.paidFlightWordWeight p (List.ofFn t++[a]) x =
        report.exteriorLinks.wordPayoff p (fun _ => 1) w x := by
  obtain ⟨cs,hclen,hce,hcp⟩ := LiveFlightTape.complete_paid_encoding report C h.tape rfl h.short h.transverse p
  let t (j : Fin n) := cs.get (j.cast (hclen.trans h.count).symm)
  have ht : List.ofFn t = cs := by
    simpa [t,List.ofFn_congr (hclen.trans h.count).symm] using (List.ofFn_get cs)
  let a : FlightChoice d C := (h.straightLength,h.departure)
  let z : FlightVelocity width := (h.next.1,h.next.2.opposite)
  have htrace : report.flightTrace h.start h.straightLength.val = some h.arrival := by
    rw [← report.straightWord_trace,h.straightReplay]
    rfl
  have hlast : report.expandPaidFlights [a] h.start = (some (h.straightPart++[h.departure]),some z) := by
    simp [a,z,expandPaidFlights,h.straightReplay,h.move]
  have hnext : report.flightChoiceReplay x cs.reverse = some h.start := by
    rw [← report.expandPaidFlights_arrival_eq_replay,hce]
  have hw : report.flightChoiceWeight p h.start a =
      (1-freshTransverseProb d p)^h.straightLength.val *
        freshScatter p h.arrival.2.opposite h.departure := by
    simp [flightChoiceWeight,a,htrace,h.departureTurn]
  refine ⟨t,a,h.start,z,h.arrival,?_,?_,htrace,?_,?_⟩
  · rw [ht,h.reconstruct,List.append_assoc]
    exact report.expandPaidFlights_append _ _ _ _ _ _ _ hce hlast
  · simpa only [ht] using hnext
  · simpa [ht,a,physicalRetiredChoiceRows,hce] using h.blocked
  · rw [ht,report.paidFlightWordWeight_snoc,adaptiveFlightKernel,hnext,Option.elim_some,hcp,hw]
    conv_rhs => rw [h.reconstruct,List.append_assoc,ExteriorLinks.wordPayoff_append]
    conv_rhs =>
      rw [report.wordPayoff_factor_at_arrival _ _ _ _ _ (LiveFlightTape.wordArrival report h.tape),
        ExteriorLinks.wordPayoff_append,report.straightWord_payoff _ _ _ _ h.straightReplay]
    simp [wordPayoff,h.move,mul_assoc]


/-- Sum the original mass of actual physical blocked prefixes,
indexed by their completed turn count. Prefix lengths may vary
and distribution on surviving prefixes is never renormalized. -/
theorem physicalBlockedWords_total_le {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (C cap F L : ℕ) (hC : ∀ j i, C ≤ width j i) (hcap : ∀ j i, cap ≤ width j i)
    (hrev : ∀ a b, report.link a = some b → report.link b = some a)
    (x : FlightVelocity width)
    (rows : List (Port d) → Finset (ClippedProbeRow (d := d) width))
    (hrows : ∀ h, (rows h).card ≤ L)
    (words : ℕ → Finset (List (Port d)))
    (hwords : ∀ n ∈ Finset.range F, ∀ w ∈ words n,
      Nonempty (report.PhysicalBlockedWord C cap n x rows w)) :
    (∑ n ∈ Finset.range F, ∑ w ∈ words n,
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      (F : ℝ)*(6*(L : ℝ)*freshTransverseProb d p) := by
  let retired := report.physicalRetiredChoiceRows (C := C) x rows
  have hretired (h : List (FlightChoice d C)) : (retired h).card ≤ L := by
    unfold retired physicalRetiredChoiceRows
    cases (report.expandPaidFlights h.reverse x).1 with
    | none => simp
    | some w => exact hrows w
  refine (Finset.sum_le_sum fun n hn => report.paidPhysicalBlockedWords_le_prefix hd hp x cap n
    retired (words n) (fun w hw => PhysicalBlockedWord.encoding report (hwords n hn w hw).some)).trans ?_
  exact report.adaptiveBlockedFlightCost_prefix_sum_le hd hp C cap F L hC hcap hrev x retired hretired

end LorentzMirror.Retention.ClippedUnionExterior
