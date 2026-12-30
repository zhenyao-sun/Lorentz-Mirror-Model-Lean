import LorentzMirror.Escape.Retention.ClippedPaidFlightEncoding

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Extending a word leaves its first completed flight fixed and
appends exactly the new decisions to its suffix. -/
theorem parseFirstFlight_append_of_some (x : FlightVelocity width)
    (w v : List (Port d)) (r : FirstFlightReport width)
    (h : report.parseFirstFlight x w = some r) :
    report.parseFirstFlight x (w++v) = some {r with suffix := r.suffix++v} := by
  induction w generalizing x r with
  | nil => simp [parseFirstFlight] at h
  | cons a w ih =>
      by_cases ha : a = x.2
      · simp only [parseFirstFlight,ha,ite_true] at h
        cases hs : report.straightNext x with
        | none => simp [hs] at h
        | some y =>
            cases hr : report.parseFirstFlight y w with
            | none => simp [hs,hr] at h
            | some s =>
                simp only [hs,hr,Option.bind_some,Option.map_some,Option.some.injEq] at h
                subst r
                simp [parseFirstFlight,ha,hs,ih _ _ hr]
      · simp only [parseFirstFlight,ha,ite_false,Option.some.injEq] at h
        subst r
        simp [parseFirstFlight,ha]

/-- A live straight word followed by a change of direction
parses at exactly the appended departure. -/
theorem parseFirstFlight_of_straight_append_turn (x y : FlightVelocity width) (n : ℕ)
    (u v : List (Port d)) (a : Port d)
    (h : report.straightWord x n = some (u,y)) (ha : a ≠ y.2) :
    report.parseFirstFlight x (u++a::v) = some ⟨n,y,a,v⟩ := by
  induction n generalizing x y u with
  | zero =>
      have he : ([],x) = (u,y) := Option.some.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [parseFirstFlight,ha]
  | succ n ih =>
      simp only [straightWord] at h
      cases hx : report.straightNext x with
      | none => simp [hx] at h
      | some next =>
          cases hu : report.straightWord next n with
          | none => simp [hx,hu] at h
          | some tail =>
              rcases tail with ⟨u,z⟩
              simp only [hx,hu,Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              have he := ih next z u hu ha
              simp only [List.cons_append,parseFirstFlight,ite_true,hx,Option.bind_some,he,Option.map_some]

/-- Extending a live straight word by a straight decision keeps
the exact straight replay and counts the new live tick. -/
theorem straightWord_append_straight (x y z : FlightVelocity width) (n : ℕ)
    (u : List (Port d)) (h : report.straightWord x n = some (u,y))
    (hz : report.straightNext y = some z) :
    report.straightWord x (n+1) = some (u++[y.2],z) := by
  induction n generalizing x u with
  | zero =>
      have he : ([],x) = (u,y) := Option.some.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [straightWord,hz]
  | succ n ih =>
      simp only [straightWord] at h
      cases hx : report.straightNext x with
      | none => simp [hx] at h
      | some next =>
          cases hu : report.straightWord next n with
          | none => simp [hx,hu] at h
          | some tail =>
              rcases tail with ⟨w,v⟩
              simp only [hx,hu,Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              change (report.straightNext x).bind (fun a =>
                (report.straightWord a (n+1)).map (fun b => (x.2::b.1,b.2))) = _
              rw [hx,Option.bind_some,ih next w hu]
              rfl

/-- Remove the final straight suffix from a live tape. Its preceding
completed decisions retain an exact completed-flight encoding. -/
theorem LiveFlightTape.split_trailing {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y) :
    ∃ pfx suffix z done, w = pfx++suffix ∧ done.length = complete.length ∧
      report.LiveFlightTape x pfx done 0 z ∧
      report.straightWord z trailing = some (suffix,y) ∧
      (∀ r ∈ done, ∃ s ∈ complete, r.straightLength = s.straightLength ∧
        r.departure = s.departure ∧ r.arrival = s.arrival) := by
  induction h with
  | @straight x w y hw =>
      exact ⟨[],w,x,[],rfl,rfl,.straight rfl,hw,by simp⟩
  | @turn x w r next complete trailing y hr hm ht ih =>
      obtain ⟨u,hu,he,hd⟩ := report.parseFirstFlight_reconstruct x w r hr
      obtain ⟨pfx,suffix,z,done,hword,hlen,htape,hsuf,hlift⟩ := ih
      let r' : FirstFlightReport width := {r with suffix := pfx}
      have hparse : report.parseFirstFlight x (u++r.departure::pfx) = some r' := by
        exact report.parseFirstFlight_of_straight_append_turn x r.arrival r.straightLength
          u pfx r.departure hu hd
      refine ⟨u++r.departure::pfx,suffix,z,r'::done,?_,by simp [hlen],
        .turn hparse hm htape,hsuf,?_⟩
      · simp only [he,hword,List.append_assoc,List.cons_append]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨r,List.mem_cons_self ..,rfl,rfl,rfl⟩
        · obtain ⟨s,hs,he,hd,ha⟩ := hlift q hq
          exact ⟨s,List.mem_cons_of_mem _ hs,he,hd,ha⟩

end LorentzMirror.Retention.ClippedUnionExterior
