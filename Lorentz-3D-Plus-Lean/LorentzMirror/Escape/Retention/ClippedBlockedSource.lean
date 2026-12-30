import LorentzMirror.Escape.Retention.ClippedPhysicalBlockedFamily
import LorentzMirror.Escape.Retention.ClippedRecordClock
import LorentzMirror.Escape.Retention.ClippedTapeExtension

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem markedCanonicalRows_insert (s : Finset (Σ j, ClippedGrid (width j)))
    (x : Σ j, ClippedGrid (width j)) :
    markedCanonicalRows (insert x s) = markedCanonicalRows s ∪ markedCanonicalRows ({x} : Finset _) := by
  have he : insert x s = s ∪ {x} := by ext a; simp [or_comm]
  have hp : (s ∪ {x}).product (Finset.univ : Finset (Fin d)) =
      s.product Finset.univ ∪ ({x} : Finset (Σ j, ClippedGrid (width j))).product Finset.univ := by
    exact Finset.union_product (s := s) (s' := {x}) (t := (Finset.univ : Finset (Fin d)))
  simp only [he,markedCanonicalRows,rowsThroughSites,hp,Finset.image_union]

private theorem pending_rows_eq (sites : Finset (Σ j, ClippedGrid (width j)))
    (pending : Option (FlightVelocity width)) :
    markedCanonicalRows (pending.elim sites (fun dep => insert dep.1 sites)) =
      markedCanonicalRows sites ∪ pendingCanonicalRows pending := by
  cases pending with
  | none => simp [pendingCanonicalRows]
  | some dep => exact markedCanonicalRows_insert sites dep.1

private theorem straightWord_not_parsed (x y : FlightVelocity width) (n : ℕ) (u : List (Port d))
    (h : report.straightWord x n = some (u,y)) : report.parseFirstFlight x u = none := by
  induction n generalizing x u with
  | zero =>
      have h' : ([],x) = (u,y) := Option.some.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      rfl
  | succ n ih =>
      simp only [straightWord] at h
      cases hx : report.straightNext x with
      | none => simp [hx] at h
      | some next =>
          cases hu : report.straightWord next n with
          | none => simp [hx,hu] at h
          | some tail =>
              rcases tail with ⟨v,z⟩
              simp only [hx,hu,Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl⟩ := h
              simp [parseFirstFlight,hx,ih _ _ hu]

private theorem blocked_departure_of_blocked_arrival (C : ℕ)
    (dep next : FlightVelocity width) (rows : Finset (ClippedProbeRow (d := d) width))
    (hstep : report.straightNext dep = some next)
    (h : ((report.flightRowStock C next) ∩ rows).Nonempty) :
    ((report.flightRowStock (C+1) dep) ∩ rows).Nonempty := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_inter.mp hr
  exact ⟨r,Finset.mem_inter.mpr
    ⟨report.flightRowStock_of_departure_subset C dep next hstep hr₁,hr₂⟩⟩

/-- Move a protected row fault back to its actual paid departure.
The produced physical prefix ends at that departure, and contains
no later decisions of the rejected word. -/
theorem LiveFlightTape.blocked_source
    (C : ℕ) {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y)
    (hcap : ∀ r ∈ complete, r.straightLength < C)
    (htrans : ∀ r ∈ complete, r.departure.1 ≠ r.arrival.2.1)
    (F : ℕ) (hf : complete.length ≤ F)
    (rows : Finset (ClippedProbeRow (d := d) width))
    (sites : Finset (Σ j, ClippedGrid (width j))) (pending : Option (FlightVelocity width))
    (hbad : report.ProtectedRowFault C rows sites pending x w) :
    ((report.flightRowStock C x) ∩ (rows ∪ markedCanonicalRows sites)).Nonempty ∨
      ∃ b v n, w = b++v ∧ n < F ∧ Nonempty (report.PhysicalBlockedWord C (C+1) n x
        (fun h => (rows ∪ markedCanonicalRows sites) ∪ report.wordRetiredRows C F x h pending) b) := by
  induction h generalizing F rows sites pending with
  | @straight x w y hw =>
      cases hbad with
      | row hr => exact Or.inl hr
      | later hp _ _ =>
          rw [report.straightWord_not_parsed x y w.length w hw] at hp
          contradiction
  | @turn x w r next complete trailing y hp hm ht ih =>
      cases hbad with
      | row hr => exact Or.inl hr
      | later hq hmove hbad =>
          cases Option.some.inj (hp.symm.trans hq)
          cases Option.some.inj (hm.symm.trans hmove)
          obtain ⟨u,hu,he,hd⟩ := report.parseFirstFlight_reconstruct x w r hp
          have hcount : complete.length ≤ F-1 := by simp only [List.length_cons] at hf; omega
          have hF : F-1+1 = F := by simp only [List.length_cons] at hf; omega
          let y' : FlightVelocity width := (next.1,next.2.opposite)
          let childSite := pending.elim sites (fun dep => insert dep.1 sites)
          let childRows := rows ∪ report.flightRowStock C x
          let nextPending : Option (FlightVelocity width) := some (r.arrival.1,r.departure)
          let prefixRow (pfx : List (Port d)) :=
            (rows ∪ markedCanonicalRows sites) ∪ report.wordRetiredRows C F x pfx pending
          let childRow (pfx : List (Port d)) :=
            (childRows ∪ markedCanonicalRows childSite) ∪
              report.wordRetiredRows C (F-1) y' pfx nextPending
          have hpref (pfx : List (Port d)) :
              prefixRow (u++r.departure::pfx) = childRow pfx := by
            have hparse := report.parseFirstFlight_of_straight_append_turn x r.arrival r.straightLength
              u pfx r.departure hu hd
            change report.parseFirstFlight x (u++r.departure::pfx) = some {r with suffix := pfx} at hparse
            unfold prefixRow childRow childRows childSite
            have hrec := report.wordRetiredRows_first_flight C (F-1) x _ pending _ next hparse hm
            rw [hF] at hrec
            rw [hrec,pending_rows_eq]
            ext row
            simp only [Finset.mem_union,y',nextPending,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
            tauto
          have hcover := ih (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
            (fun q hq => htrans q (List.mem_cons_of_mem _ hq)) (F-1) hcount childRows childSite nextPending hbad
          right
          rcases hcover with hroot | ⟨b,v,n,hb,hn,⟨child⟩⟩
          · have hs : report.straightNext (r.arrival.1,r.departure) = some y' := by
              simp [straightNext,hm,y']
            have hblock := report.blocked_departure_of_blocked_arrival C (r.arrival.1,r.departure)
              y' (childRows ∪ markedCanonicalRows childSite) hs hroot
            have hrows : prefixRow [] = childRows ∪ markedCanonicalRows childSite := by
              unfold prefixRow childRows childSite
              rw [report.wordRetiredRows_empty,pending_rows_eq]
              ext row
              simp only [Finset.mem_union]
              tauto
            refine ⟨u++[r.departure],r.suffix,0,by simp [he,List.append_assoc],by omega,?_⟩
            refine ⟨⟨[],[],x,r.arrival,next,u,⟨r.straightLength,hcap r (List.mem_cons_self ..)⟩,
              r.departure,rfl,.straight rfl,by simp,by simp,hu,htrans r (List.mem_cons_self ..),
              hm,?_,rfl⟩⟩
            change ((report.flightRowStock (C+1) (r.arrival.1,r.departure)) ∩ prefixRow []).Nonempty
            rw [hrows]
            exact hblock
          · refine ⟨u++r.departure::b,v,n+1,by simp [he,hb,List.append_assoc],by omega,?_⟩
            let q : FirstFlightReport width := {r with suffix := child.prefixWord}
            have ht' : report.parseFirstFlight x (u++r.departure::child.prefixWord) = some q :=
              report.parseFirstFlight_of_straight_append_turn _ _ _ _ _ _ hu hd
            refine ⟨⟨u++r.departure::child.prefixWord,q::child.completed,child.start,child.arrival,
              child.next,child.straightPart,child.straightLength,child.departure,by simp [child.count],
              .turn ht' hm child.tape,?_,?_,child.straightReplay,child.departureTurn,child.move,?_,?_⟩⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact hcap r (List.mem_cons_self ..)
              · exact child.short _ hs
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact htrans r (List.mem_cons_self ..)
              · exact child.transverse _ hs
            · change ((report.flightRowStock (C+1) (child.arrival.1,child.departure)) ∩
                prefixRow (u++r.departure::child.prefixWord)).Nonempty
              rw [hpref]
              exact child.blocked
            · simpa only [List.append_assoc,List.cons_append] using
                congrArg (fun b => u++r.departure::b) child.reconstruct


/-- A noninitial protected row failure supplies a prefix in the
single finite paid family, with its original chronological clock. -/
theorem LiveFlightTape.blocked_prefix_mem
    (C F M : ℕ) {x w complete trailing y}
    (h : report.LiveFlightTape x w complete trailing y) (hw : w.length ≤ M)
    (hcap : ∀ r ∈ complete, r.straightLength < C)
    (htrans : ∀ r ∈ complete, r.departure.1 ≠ r.arrival.2.1)
    (hf : complete.length ≤ F)
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j)))
    (hinit : Disjoint (report.flightRowStock C x) (rows ∪ markedCanonicalRows sites))
    (hbad : report.ProtectedRowFault C rows sites none x w) :
    ∃ b ∈ (Finset.range F).biUnion (report.physicalBlockedFamily C (C+1) F M x
      (rows ∪ markedCanonicalRows sites)), b <+: w := by
  rcases LiveFlightTape.blocked_source report C h hcap htrans F hf rows sites none hbad with
    hprefix | ⟨b,v,n,he,hn,⟨hb⟩⟩
  · exact (Finset.not_disjoint_iff_nonempty_inter.mpr hprefix hinit).elim
  · have hlen : b.length ≤ M := by rw [he,List.length_append] at hw; omega
    exact ⟨b,Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr hn,
      report.physicalBlockedFamily_mem_of_witness hlen hb⟩,⟨v,he.symm⟩⟩

end LorentzMirror.Retention.ClippedUnionExterior
