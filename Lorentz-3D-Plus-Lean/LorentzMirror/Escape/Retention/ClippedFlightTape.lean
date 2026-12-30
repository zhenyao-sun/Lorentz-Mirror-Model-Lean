import LorentzMirror.Escape.Retention.ClippedFlightWordParse

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- The chronological flight record of a live clipped word. Each
completed flight retains the parsed answer, including its actual
turn site. A final straight prefix is counted separately. -/
inductive LiveFlightTape : FlightVelocity width → List (Port d) →
    List (FirstFlightReport width) → ℕ → FlightVelocity width → Prop
  | straight {x w y} :
      report.straightWord x w.length = some (w,y) →
      LiveFlightTape x w [] w.length y
  | turn {x w r next tail n y} :
      report.parseFirstFlight x w = some r →
      report.exteriorLinks.move (r.arrival.1,r.departure) = some next →
      LiveFlightTape (next.1,next.2.opposite) r.suffix tail n y →
      LiveFlightTape x w (r::tail) n y

theorem wordArrival_append_tape (pfx suffix : List (Port d)) (x : FlightVelocity width) :
    report.exteriorLinks.wordArrival (pfx++suffix) x =
      (report.exteriorLinks.wordArrival pfx x).bind (report.exteriorLinks.wordArrival suffix) := by
  induction pfx generalizing x with
  | nil => rfl
  | cons b pfx ih =>
      simp only [List.cons_append,wordArrival]
      cases report.exteriorLinks.move (x.1,b) <;> simp [ih]

theorem straightWord_wordArrival (x : FlightVelocity width) (n : ℕ) (w : List (Port d))
    (y : FlightVelocity width) (h : report.straightWord x n = some (w,y)) :
    report.exteriorLinks.wordArrival w x = some y := by
  induction n generalizing x w y with
  | zero =>
      change some ([],x) = some (w,y) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      rfl
  | succ n ih =>
      simp only [straightWord,straightNext] at h
      cases hm : report.exteriorLinks.move x with
      | none => simp [hm] at h
      | some next =>
          cases hw : report.straightWord (next.1,next.2.opposite) n with
          | none => simp [hm,hw] at h
          | some out =>
              rcases out with ⟨u,z⟩
              simp only [hm,hw,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              simpa only [wordArrival,hm,Option.bind_some] using ih _ _ _ hw

private theorem noParse_live_straight (x : FlightVelocity width) (w : List (Port d))
    (y : FlightVelocity width) (h : report.parseFirstFlight x w = none)
    (hy : report.exteriorLinks.wordArrival w x = some y) :
    report.straightWord x w.length = some (w,y) := by
  induction w generalizing x with
  | nil =>
      change some x = some y at hy
      cases hy
      rfl
  | cons b w ih =>
      have hb : b = x.2 := by
        by_contra hn
        simp [parseFirstFlight,hn] at h
      subst b
      simp only [wordArrival,parseFirstFlight,ite_true,straightNext] at hy h
      cases hm : report.exteriorLinks.move x with
      | none => simp [hm] at hy
      | some next =>
          simp only [hm,Option.bind_some,Option.map_some,Option.map_eq_none_iff] at h hy
          simp only [List.length_cons,straightWord,straightNext,hm,Option.map_some,Option.bind_some,
            ih _ h hy]

/-- Every actual live stopped-word prefix admits a chronological
decomposition into its completed flights and final straight part. -/
theorem liveFlightTape_of_wordArrival (x : FlightVelocity width) (w : List (Port d))
    (y : FlightVelocity width) (h : report.exteriorLinks.wordArrival w x = some y) :
    ∃ complete trailing, report.LiveFlightTape x w complete trailing y := by
  induction hlen : w.length using Nat.strongRecOn generalizing w x y with
  | ind size ih =>
      cases he : report.parseFirstFlight x w with
      | none => exact ⟨[],w.length,.straight (report.noParse_live_straight x w y he h)⟩
      | some r =>
          obtain ⟨u,hu,hw,_⟩ := report.parseFirstFlight_reconstruct x w r he
          have hs : r.suffix.length < size := by rw [← hlen,hw]; simp; omega
          rw [hw,report.wordArrival_append_tape,report.straightWord_wordArrival _ _ _ _ hu] at h
          simp only [wordArrival,Option.bind_some] at h
          cases hm : report.exteriorLinks.move (r.arrival.1,r.departure) with
          | none => simp [hm] at h
          | some next =>
              simp only [hm,Option.bind_some] at h
              obtain ⟨tail,n,ht⟩ := ih r.suffix.length hs _ _ _ h rfl
              exact ⟨r::tail,n,.turn he hm ht⟩

/-- The word length counts each straight tick and each turning
decision exactly once. The trailing straight piece is separate. -/
theorem LiveFlightTape.length {x w complete trailing y}
    (hs : report.LiveFlightTape x w complete trailing y) :
    w.length = (complete.map fun r => r.straightLength+1).sum + trailing := by
  induction hs with
  | straight => simp
  | @turn x w r next tail n y hr hm ht ih =>
      obtain ⟨u,hu,hw,_⟩ := report.parseFirstFlight_reconstruct x w r hr
      have hlen := report.straightWord_length _ _ _ _ hu
      rw [hw,List.length_append,List.length_cons,hlen,ih]
      simp
      omega

/-- The full live decision word carries the original product of its
completed flight factors followed by the trailing straight weight. -/
theorem LiveFlightTape.payoff_eq {x w complete trailing y}
    (hs : report.LiveFlightTape x w complete trailing y) (p : ℝ)
    (reward : FlightVelocity width → ℝ) :
    report.exteriorLinks.wordPayoff p reward w x =
      ((complete.map fun r => (1-freshTransverseProb d p)^r.straightLength *
        freshScatter p r.arrival.2.opposite r.departure).prod) *
      ((1-freshTransverseProb d p)^trailing * reward y) := by
  induction hs with
  | straight hx =>
      rw [report.straightWord_payoff _ _ _ _ hx]
      simp
  | @turn x w r next tail n y hr hm ht ih =>
      obtain ⟨u,hu,hw,_⟩ := report.parseFirstFlight_reconstruct x w r hr
      rw [hw,ExteriorLinks.wordPayoff_append,report.straightWord_payoff _ _ _ _ hu]
      simp only [wordPayoff,hm,Option.elim_some,ih,List.map_cons,List.prod_cons,mul_assoc]

/-- A tape with positive surviving mass contains only transverse
completed flights. A same-axis nonstraight departure has zero
mass in the original paid record. -/
theorem LiveFlightTape.transverse {x w complete trailing y}
    (hs : report.LiveFlightTape x w complete trailing y) {p : ℝ}
    (hw : 0 < report.exteriorLinks.wordPayoff p (fun _ => 1) w x) :
    ∀ r ∈ complete, r.departure.1 ≠ r.arrival.2.1 := by
  rw [hs.payoff_eq] at hw
  intro r hr he
  have hne : r.departure ≠ r.arrival.2 := by
    clear hw he
    induction hs with
    | straight hx => simp at hr
    | @turn x w q next tail n y hp hmove ht ih =>
        rcases List.mem_cons.mp hr with rfl | hm
        · obtain ⟨_,_,_,hd⟩ := report.parseFirstFlight_reconstruct x w r hp
          exact hd
        · exact ih hm
  have hz : freshScatter p r.arrival.2.opposite r.departure = 0 := by
    simp [freshScatter_forward_eq_flight,hne,he]
  have hm : (1-freshTransverseProb d p)^r.straightLength *
        freshScatter p r.arrival.2.opposite r.departure ∈
        complete.map (fun q => (1-freshTransverseProb d p)^q.straightLength *
        freshScatter p q.arrival.2.opposite q.departure) :=
    List.mem_map.mpr ⟨r,hr,rfl⟩
  rw [hz,mul_zero] at hm
  rw [List.prod_eq_zero hm,zero_mul] at hw
  exact (lt_irrefl _ hw)

end LorentzMirror.Retention.ClippedUnionExterior
