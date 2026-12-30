import LorentzMirror.Escape.Retention.ClippedFlightTape

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Expand a capped actual flight-choice word into its physical
departures. Dying rather than making the selected turn's live hop
does not produce a completed tape. -/
noncomputable def expandPaidFlights {C : ℕ} :
    List (FlightChoice d C) → FlightVelocity width → Option (List (Port d)) × Option (FlightVelocity width)
  | [], x => (some [],some x)
  | a::tail, x =>
      (report.straightWord x a.1.val).elim (none,none) fun u =>
        (report.exteriorLinks.move (u.2.1,a.2)).elim (none,none) fun next =>
          let suffix := expandPaidFlights tail (next.1,next.2.opposite)
          (suffix.1.map (fun w => u.1++a.2::w),suffix.2)

/-- The exact mass of a prescribed completed-flight word under the
actual adaptive kernel. -/
noncomputable def paidFlightWordWeight {C : ℕ} (p : ℝ) :
    List (FlightChoice d C) → FlightVelocity width → ℝ
  | [], _ => 1
  | a::tail, x => report.flightChoiceWeight p x a *
      (report.flightChoiceNext x a).elim (if tail = [] then 1 else 0) (paidFlightWordWeight p tail)

/-- Each live word ending at a completed turn has an actual capped
choice encoding. The expansion recovers the whole decision word
and the paid flight kernel gives precisely its original mass. -/
theorem LiveFlightTape.complete_paid_encoding
    (C : ℕ) {x w complete trailing y} (h : report.LiveFlightTape x w complete trailing y)
    (htrail : trailing = 0)
    (hcap : ∀ r ∈ complete, r.straightLength < C)
    (htrans : ∀ r ∈ complete, r.departure.1 ≠ r.arrival.2.1)
    (p : ℝ) :
    ∃ choices : List (FlightChoice d C),
      choices.length = complete.length ∧
      report.expandPaidFlights choices x = (some w,some y) ∧
      report.paidFlightWordWeight p choices x = report.exteriorLinks.wordPayoff p (fun _ => 1) w x := by
  induction h with
  | @straight x w y hw =>
      have hnil : w = [] := List.length_eq_zero_iff.mp htrail
      subst w
      have he : x = y := congrArg Prod.snd (Option.some.inj hw)
      subst y
      exact ⟨[],rfl,rfl,rfl⟩
  | @turn x w r next complete trailing y hr hm ht ih =>
      let a : FlightChoice d C := (⟨r.straightLength,hcap r (List.mem_cons_self ..)⟩,r.departure)
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hr
      obtain ⟨choices,hsize,hencode,hpay⟩ := ih htrail
        (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
        (fun q hq => htrans q (List.mem_cons_of_mem _ hq))
      have htrace : report.flightTrace x r.straightLength = some r.arrival := by
        rw [← report.straightWord_trace,hu]
        rfl
      have hn : report.flightChoiceNext x a = some (next.1,next.2.opposite) := by
        simp [flightChoiceNext,a,htrace,hm]
      have hw : report.flightChoiceWeight p x a = (1-freshTransverseProb d p)^r.straightLength *
          freshScatter p r.arrival.2.opposite r.departure := by
        simp [flightChoiceWeight,a,htrace,htrans r (List.mem_cons_self ..)]
      refine ⟨a::choices,by simp [hsize],?_,?_⟩
      · simp [expandPaidFlights,a,hu,hm,hencode,he]
      · rw [paidFlightWordWeight,hn,Option.elim_some,hw,hpay,he,ExteriorLinks.wordPayoff_append,
          report.straightWord_payoff _ _ _ _ hu]
        simp [wordPayoff,hm,mul_assoc]


/-- Appending the next paid turn uses the replay of the complete
earlier flight history, in the storage order of the adaptive kernel. -/
theorem paidFlightWordWeight_snoc {C : ℕ} (p : ℝ) (x : FlightVelocity width)
    (history : List (FlightChoice d C)) (a : FlightChoice d C) :
    report.paidFlightWordWeight p (history++[a]) x =
      report.paidFlightWordWeight p history x * report.adaptiveFlightKernel p x history.reverse a := by
  have hreplay (b : FlightChoice d C) (tail : List (FlightChoice d C)) (start : FlightVelocity width) :
      report.flightChoiceReplay start (tail.reverse++[b]) =
        (report.flightChoiceNext start b).bind (fun y => report.flightChoiceReplay y tail.reverse) := by
    induction tail using List.reverseRecOn with
    | nil => simp [flightChoiceReplay]
    | append_singleton tail t ih =>
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons_append,flightChoiceReplay,ih]
        cases report.flightChoiceNext start b <;> rfl
  induction history generalizing x with
  | nil =>
      simp only [List.nil_append,List.reverse_nil,paidFlightWordWeight,adaptiveFlightKernel,
        flightChoiceReplay,Option.elim_some,one_mul]
      cases report.flightChoiceNext x a <;> simp
  | cons b tail ih =>
      simp only [List.cons_append,List.reverse_cons,paidFlightWordWeight,adaptiveFlightKernel,hreplay]
      cases h : report.flightChoiceNext x b with
      | none => simp
      | some y =>
          simp only [Option.bind_some,Option.elim_some,ih,adaptiveFlightKernel,mul_assoc]


/-- Concatenating live physical choice transcriptions concatenates
their actual departure words and keeps the latter live arrival. -/
theorem expandPaidFlights_append {C : ℕ} (hs ts : List (FlightChoice d C))
    (x y z : FlightVelocity width) (u v : List (Port d))
    (h : report.expandPaidFlights hs x = (some u,some y))
    (t : report.expandPaidFlights ts y = (some v,some z)) :
    report.expandPaidFlights (hs++ts) x = (some (u++v),some z) := by
  induction hs generalizing x u with
  | nil =>
      have he := Prod.mk.inj h
      have hu : u = [] := (Option.some.inj he.1).symm
      have hx : x = y := Option.some.inj he.2
      simpa [hu,hx] using t
  | cons a tail ih =>
      simp only [expandPaidFlights] at h
      cases ha : report.straightWord x a.1.val with
      | none => simp [ha] at h
      | some r =>
          cases hm : report.exteriorLinks.move (r.2.1,a.2) with
          | none => simp [ha,hm] at h
          | some next =>
              let x' : FlightVelocity width := (next.1,next.2.opposite)
              cases ht : report.expandPaidFlights tail x' with
              | mk w arrival =>
                  change report.expandPaidFlights tail (next.1,next.2.opposite) = (w,arrival) at ht
                  simp only [ha,hm,Option.elim_some,ht,Prod.mk.injEq] at h
                  cases hw : w with
                  | none => simp [hw] at h
                  | some w =>
                      have hu : r.1++a.2::w = u := Option.some.inj (by simpa only [hw,Option.map_some] using h.1)
                      have htail : report.expandPaidFlights tail x' = (some w,some y) := by
                        rw [ht,hw,h.2]
                      have he := ih x' w htail
                      change report.expandPaidFlights (tail++ts) (next.1,next.2.opposite) = _ at he
                      simp [expandPaidFlights,ha,hm,he,← hu,List.append_assoc]

/-- The endpoint of a successfully expanded chronological choice
word is exactly the endpoint of the adaptive newest-first replay. -/
theorem expandPaidFlights_arrival_eq_replay {C : ℕ} (hs : List (FlightChoice d C))
    (x : FlightVelocity width) :
    (report.expandPaidFlights hs x).2 = report.flightChoiceReplay x hs.reverse := by
  have hfirst (a : FlightChoice d C) (tail : List (FlightChoice d C)) (start : FlightVelocity width) :
      report.flightChoiceReplay start (tail.reverse++[a]) =
        (report.flightChoiceNext start a).bind (fun y => report.flightChoiceReplay y tail.reverse) := by
    induction tail using List.reverseRecOn with
    | nil => simp [flightChoiceReplay]
    | append_singleton tail q ih =>
        rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons_append,flightChoiceReplay,ih]
        cases report.flightChoiceNext start a <;> rfl
  induction hs generalizing x with
  | nil => rfl
  | cons a tail ih =>
      rw [List.reverse_cons,hfirst]
      unfold expandPaidFlights flightChoiceNext
      rw [← report.straightWord_trace]
      cases hs : report.straightWord x a.1.val with
      | none => rfl
      | some r =>
          cases hm : report.exteriorLinks.move (r.2.1,a.2) with
          | none => simp [hm]
          | some y => simpa [hm] using ih (y.1,y.2.opposite)


/-- The parsed live tape reaches the exact endpoint of the
underlying decision word. -/
theorem LiveFlightTape.wordArrival {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y) :
    report.exteriorLinks.wordArrival w x = some y := by
  induction h with
  | straight hx => exact report.straightWord_wordArrival _ _ _ _ hx
  | @turn x w r next complete trailing y hr hm ht ih =>
      obtain ⟨u,hu,he,_⟩ := report.parseFirstFlight_reconstruct x w r hr
      rw [he,report.wordArrival_append_tape,report.straightWord_wordArrival _ _ _ _ hu]
      simpa only [ExteriorLinks.wordArrival,Option.bind_some,hm] using ih

/-- A live physical prefix factors its payoff at the actual
arrival, so the earlier completed words carry their original mass. -/
theorem wordPayoff_factor_at_arrival (p : ℝ) (reward : FlightVelocity width → ℝ)
    (x y : FlightVelocity width) (w : List (Port d))
    (h : report.exteriorLinks.wordArrival w x = some y) :
    report.exteriorLinks.wordPayoff p reward w x =
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x * reward y := by
  induction w generalizing x with
  | nil =>
      have he : x = y := Option.some.inj h
      simp [wordPayoff,he]
  | cons a w ih =>
      cases hm : report.exteriorLinks.move (x.1,a) with
      | none => simp [wordArrival,hm] at h
      | some next =>
          simp only [wordArrival,hm,Option.bind_some] at h
          simp only [wordPayoff,hm,Option.elim_some,ih _ h,mul_assoc]

end LorentzMirror.Retention.ClippedUnionExterior
