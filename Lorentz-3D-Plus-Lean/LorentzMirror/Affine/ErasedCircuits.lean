import LorentzMirror.Moments.CutGraph

namespace LorentzMirror.Affine

open Moments

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d)

/-- Before testing activity, erase pairings at the selected sites. Both
sides of an exterior link remain visible as individual stopping darts. -/
noncomputable def erasedAlternating (ω : Environment d) (erased : Finset (Site d)) :
    Alternating V.Dart where
  cross := V.cross
  turn := V.exposedTurn ω erased
  cross_involutive := V.cross_involutive
  turn_involutive := V.exposedTurn_involutive ω erased

abbrev ErasedLink (ω : Environment d) (erased : Finset (Site d)) :=
  (erasedAlternating V ω erased).Stop

private theorem scatter_ne_terminal {ω : Environment d} {a : V.Dart} {t : V.Terminal}
    (h : V.scatter ω a = .inr t) : a = .inr t := by
  have h' := congrArg (V.scatter ω) h
  rwa [V.scatter_involutive] at h'

private theorem joined_closed_inactive (ω : Environment d) (S : Set V.Dart)
    (ht : ∀ t : V.Terminal, Sum.inr t ∉ S)
    (hc : ∀ a ∈ S, V.cross a ∈ S) (hs : ∀ a ∈ S, V.scatter ω a ∈ S)
    {a : V.Dart} (ha : a ∈ S) : ¬ V.Active ω a := by
  rintro ⟨t, ht'⟩
  have hclose {b : V.Dart} (hb : Relation.ReflTransGen (V.Joined ω) a b) : b ∈ S := by
    induction hb with
    | refl => exact ha
    | tail h hstep ih =>
      rcases hstep with hc' | hs'
      · rw [← hc']
        exact hc _ ih
      · rw [← hs']
        exact hs _ ih
  exact ht t (hclose ht')


/-- In the fully paired graph, a finite family closed under crossing then
scattering and containing no terminal consists of inactive darts. This
also applies to a periodic trajectory that is not presented as a simple cycle. -/
theorem inactive_of_closed_step (ω : Environment d) (S : Finset V.Dart)
    (ht : ∀ t : V.Terminal, Sum.inr t ∉ S)
    (hstep : ∀ a ∈ S, V.scatter ω (V.cross a) ∈ S)
    {a : V.Dart} (ha : a ∈ S) : ¬ V.Active ω a := by
  let f (a : V.Dart) := V.scatter ω (V.cross a)
  have hsurj : Function.Surjective (fun a : S => (⟨f a.val, hstep a.val a.property⟩ : S)) :=
    Finite.surjective_of_injective fun a b h => Subtype.ext <|
      V.cross_involutive.injective ((V.scatter_involutive ω).injective
        (congrArg Subtype.val h))
  let U : Set V.Dart := (↑S : Set V.Dart) ∪ V.cross '' (↑S : Set V.Dart)
  refine joined_closed_inactive V ω U ?_ ?_ ?_ (Or.inl ha)
  · intro t hmem
    rcases hmem with hs | ⟨b, hb, hc⟩
    · exact ht t hs
    · have hb' := hstep b hb
      rw [hc] at hb'
      exact ht t hb'
  · intro b hb
    rcases hb with hb | ⟨c, hc, he⟩
    · exact Or.inr ⟨b, hb, rfl⟩
    · exact Or.inl (by rw [← he, V.cross_involutive]; exact hc)
  · intro b hb
    rcases hb with hb | ⟨c, hc, he⟩
    · obtain ⟨c, hc⟩ := hsurj ⟨b, hb⟩
      have hp : V.scatter ω (V.cross c.val) = b := congrArg Subtype.val hc
      exact Or.inr ⟨c.val, c.property, by rw [← hp, V.scatter_involutive]⟩
    · exact Or.inl (by rw [← he]; exact hstep c hc)

/-- Glue a finite family of actual erased routes by forcing the selected
terminal scatters at its ends. All departures in the closed family are
inactive in the re-paired physical graph. The un-erased matchings are exactly
the original ones, and the certificate includes the one-erased-site case. -/
theorem erased_links_inactive (ω restored : Environment d) (erased : Finset (Site d))
    (hout : ∀ x ∈ V.sites, x ∉ erased → restored x = ω x)
    (links : Finset (ErasedLink V ω erased))
    (hsite : ∀ e ∈ links, ∀ t : V.Terminal, e.val ≠ .inr t)
    (hglue : ∀ e ∈ links, ∃ e' ∈ links,
      V.scatter restored ((erasedAlternating V ω erased).opposite e).val = e'.val)
    {e : ErasedLink V ω erased} (he : e ∈ links) : ¬ V.Active restored e.val := by
  classical
  let A := erasedAlternating V ω erased
  let trace (e : A.Stop) (i : ℕ) := A.step^[i] e.val
  let S := links.biUnion fun e => (Finset.range (A.length e)).image (trace e)
  have hmem (a : V.Dart) : a ∈ S ↔ ∃ e ∈ links, ∃ i < A.length e, trace e i = a := by
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  have hop (e : A.Stop) : trace e (A.length e) = (A.opposite e).val := by
    have h := A.iterate_opposite (A.opposite e)
    rwa [A.length_opposite, A.opposite_opposite] at h
  have hnonstop (e : A.Stop) {i : ℕ} (hi : 0 < i) (hj : i < A.length e) :
      A.turn (trace e i) ≠ trace e i := A.not_stop_of_lt_length e hi hj
  have hterminal (t : V.Terminal) : .inr t ∉ S := by
    intro ht
    obtain ⟨q, hq, i, hi, hie⟩ := (hmem _).1 ht
    cases i with
    | zero => exact hsite q hq t hie
    | succ i => exact hnonstop q (Nat.succ_pos _) hi (by rw [hie]; rfl)
  have hreplay (q : A.Stop) {i : ℕ} (hi : i + 1 < A.length q) :
      V.scatter restored (V.cross (trace q i)) = trace q (i + 1) := by
    have hstep : trace q (i + 1) = A.turn (V.cross (trace q i)) := by
      unfold trace
      rw [Function.iterate_succ_apply']
      rfl
    rw [hstep]
    have hn : A.turn (V.cross (trace q i)) ≠ V.cross (trace q i) := by
      intro hf
      exact hnonstop q (Nat.succ_pos _) hi (by rw [hstep, hf]; exact hf)
    cases hc : V.cross (trace q i) with
    | inr t => exact (hn (by rw [hc]; rfl)).elim
    | inl x =>
      have hx : x.1.val ∉ erased := by
        intro h
        apply hn
        rw [hc]
        change V.exposedTurn ω erased (.inl x) = .inl x
        simp [Moments.CutVolume.exposedTurn, h]
      change V.scatter restored (.inl x) = V.exposedTurn ω erased (.inl x)
      rw [Moments.CutVolume.exposedTurn, ite_eq_right hx]
      exact congrArg (fun m : Matching d => Sum.inl (x.1, m x.2)) (hout _ x.1.property hx)
  have hclosed (a : V.Dart) (ha : a ∈ S) : V.scatter restored (V.cross a) ∈ S := by
    obtain ⟨q, hq, i, hi, rfl⟩ := (hmem a).1 ha
    by_cases hlt : i + 1 < A.length q
    · exact (hmem _).2 ⟨q, hq, i + 1, hlt, (hreplay q hlt).symm⟩
    · have heq : i + 1 = A.length q := by omega
      have hlast : V.cross (trace q i) = (A.opposite q).val := by
        have h := hop q
        rw [← heq] at h
        unfold trace at h
        rw [Function.iterate_succ_apply'] at h
        change A.turn (V.cross (trace q i)) = (A.opposite q).val at h
        have hc := congrArg A.turn h
        rw [A.turn_involutive, (A.opposite q).property] at hc
        exact hc
      obtain ⟨q', hq', hh⟩ := hglue q hq
      rw [hlast, hh]
      exact (hmem _).2 ⟨q', hq', 0, A.length_pos _, rfl⟩
  exact inactive_of_closed_step V restored S hterminal hclosed
    ((hmem _).2 ⟨e, he, 0, A.length_pos _, rfl⟩)

/-- Each erased link is an actual physical connection once the matchings
outside the erased sites are restored. The matching at the arrival port
does not enter this statement. -/
theorem erased_link_connected (ω restored : Environment d) (erased : Finset (Site d))
    (hout : ∀ x ∈ V.sites, x ∉ erased → restored x = ω x)
    (e : ErasedLink V ω erased) :
    Relation.ReflTransGen (V.Joined restored) e.val
      ((erasedAlternating V ω erased).opposite e).val := by
  classical
  let A := erasedAlternating V ω erased
  let trace (n : ℕ) := A.step^[n] e.val
  have hstep (i : ℕ) : trace (i + 1) = A.turn (V.cross (trace i)) := by
    unfold trace
    rw [Function.iterate_succ_apply']
    rfl
  have hreach (i : ℕ) (hi : i < A.length e) :
      Relation.ReflTransGen (V.Joined restored) e.val (trace i) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have hn : A.turn (V.cross (trace i)) ≠ V.cross (trace i) := by
        intro hf
        exact A.not_stop_of_lt_length e (Nat.succ_pos _) hi (by change A.turn (trace (i + 1)) = trace (i + 1); rw [hstep i, hf]; exact hf)
      have hreplay : V.scatter restored (V.cross (trace i)) = trace (i + 1) := by
        rw [hstep]
        cases hc : V.cross (trace i) with
        | inr t => exact (hn (by rw [hc]; rfl)).elim
        | inl x =>
          have hx : x.1.val ∉ erased := by
            intro h
            apply hn
            rw [hc]
            change V.exposedTurn ω erased (.inl x) = .inl x
            simp [Moments.CutVolume.exposedTurn, h]
          change V.scatter restored (.inl x) = V.exposedTurn ω erased (.inl x)
          rw [Moments.CutVolume.exposedTurn, ite_eq_right hx]
          exact congrArg (fun m : Matching d => Sum.inl (x.1, m x.2)) (hout _ x.1.property hx)
      rw [← hreplay]
      exact ((ih (by omega)).tail (Or.inl rfl)).tail (Or.inr rfl)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (A.length_pos e).ne'
  have hlast : V.cross (trace i) = (A.opposite e).val := by
    have h := A.iterate_opposite (A.opposite e)
    rw [A.length_opposite, A.opposite_opposite, hi] at h
    change trace (i + 1) = _ at h
    rw [hstep] at h
    have hh := congrArg A.turn h
    rwa [A.turn_involutive, (A.opposite e).property] at hh
  rw [← hlast]
  exact (hreach i (by omega)).tail (Or.inl rfl)

/-- An erased arm ending at a physical terminal is active in every
completion, independently of pairings at other erased vertices. -/
theorem erased_arm_active (ω restored : Environment d) (erased : Finset (Site d))
    (hout : ∀ x ∈ V.sites, x ∉ erased → restored x = ω x)
    (e : ErasedLink V ω erased) (t : V.Terminal)
    (ht : ((erasedAlternating V ω erased).opposite e).val = .inr t) :
    V.Active restored e.val := by
  refine ⟨t, ?_⟩
  rw [← ht]
  exact erased_link_connected V ω restored erased hout e

/-- Two consecutive erased marks along a straight uncut segment are joined
by the corresponding erased link, with the opposite port at the far end.
The intermediate sites are the actual sites traversed by the segment. -/
theorem straight_erased_link_trace (ω : Environment d) (erased : Finset (Site d))
    (a : ℕ → V.PortAt) {n : ℕ} (hn : 0 < n)
    (hfirst : (a 0).1.val ∈ erased) (hlast : (a n).1.val ∈ erased)
    (hnext : ∀ i < n, (a (i + 1)).1.val = (a i).neighbor)
    (hdir : ∀ i < n, (a (i + 1)).2 = (a i).2)
    (huncut : ∀ i < n, ¬ V.IsTerminated (a i))
    (hblank : ∀ i, 0 < i → i < n →
      (a i).1.val ∉ erased ∧ ω (a i).1.val = Matching.straight d) :
    ∃ e : ErasedLink V ω erased, e.val = .inl (a 0) ∧
      ((erasedAlternating V ω erased).opposite e).val =
        .inl ((a n).1, (a n).2.opposite) ∧
      (erasedAlternating V ω erased).length e = n ∧
      ∀ i < n, (erasedAlternating V ω erased).step^[i] e.val = .inl (a i) := by
  classical
  let A := erasedAlternating V ω erased
  let e : A.Stop := ⟨.inl (a 0), by
    change V.exposedTurn ω erased (.inl (a 0)) = _
    simp [Moments.CutVolume.exposedTurn, hfirst]⟩
  have hcross (i : ℕ) (hi : i < n) :
      V.cross (.inl (a i)) = .inl ((a (i + 1)).1, (a (i + 1)).2.opposite) := by
    rw [Moments.CutVolume.cross, dite_eq_right (huncut i hi)]
    congr 1
    exact Prod.ext (Subtype.ext (hnext i hi).symm) (by rw [hdir i hi])
  have hiter (i : ℕ) (hi : i < n) : A.step^[i] e.val = .inl (a i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Alternating.step]
      change V.exposedTurn ω erased (V.cross (.inl (a i))) = _
      rw [hcross i (by omega)]
      obtain ⟨hnmem, hm⟩ := hblank (i + 1) (by omega) hi
      simp [Moments.CutVolume.exposedTurn, Moments.CutVolume.scatter, hnmem, hm, Matching.straight]
  have hiterLast : A.step^[n] e.val = .inl ((a n).1, (a n).2.opposite) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply', hiter k (Nat.lt_succ_self _), Alternating.step]
    change V.exposedTurn ω erased (V.cross (.inl (a k))) = _
    rw [hcross k (Nat.lt_succ_self _)]
    simp [Moments.CutVolume.exposedTurn, hlast]
  have hstopLast : A.turn (A.step^[n] e.val) = A.step^[n] e.val := by
    rw [hiterLast]
    change V.exposedTurn ω erased (.inl ((a n).1, (a n).2.opposite)) = _
    simp [Moments.CutVolume.exposedTurn, hlast]
  have hle : A.length e ≤ n := A.length_le_of_hit e hn hstopLast
  have hge : n ≤ A.length e := by
    by_contra! ht
    have hlen : A.step^[A.length e] e.val = (A.opposite e).val := by
      have h := A.iterate_opposite (A.opposite e)
      rwa [A.length_opposite, A.opposite_opposite] at h
    have hh := (A.opposite e).property
    change A.turn (A.opposite e).val = _ at hh
    rw [← hlen, hiter _ ht] at hh
    obtain ⟨hnmem, hm⟩ := hblank _ (A.length_pos e) ht
    change V.exposedTurn ω erased (.inl (a (A.length e))) = _ at hh
    have heq : ((a (A.length e)).1, (a (A.length e)).2.opposite) = a (A.length e) := by
      simpa [Moments.CutVolume.exposedTurn, Moments.CutVolume.scatter, hnmem, hm,
        Matching.straight] using hh
    exact Port.opposite_ne _ (congrArg Prod.snd heq)
  have hlen : A.length e = n := le_antisymm hle hge
  have h := A.iterate_opposite (A.opposite e)
  rw [A.length_opposite, A.opposite_opposite, hlen, hiterLast] at h
  exact ⟨e, rfl, h.symm, hlen, hiter⟩

theorem straight_erased_link (ω : Environment d) (erased : Finset (Site d))
    (a : ℕ → V.PortAt) {n : ℕ} (hn : 0 < n)
    (hfirst : (a 0).1.val ∈ erased) (hlast : (a n).1.val ∈ erased)
    (hnext : ∀ i < n, (a (i + 1)).1.val = (a i).neighbor)
    (hdir : ∀ i < n, (a (i + 1)).2 = (a i).2)
    (huncut : ∀ i < n, ¬ V.IsTerminated (a i))
    (hblank : ∀ i, 0 < i → i < n →
      (a i).1.val ∉ erased ∧ ω (a i).1.val = Matching.straight d) :
    ∃ e : ErasedLink V ω erased, e.val = .inl (a 0) ∧
      ((erasedAlternating V ω erased).opposite e).val =
        .inl ((a n).1, (a n).2.opposite) := by
  obtain ⟨e, he, he', _, _⟩ :=
    straight_erased_link_trace V ω erased a hn hfirst hlast hnext hdir huncut hblank
  exact ⟨e,he,he'⟩

end CutVolume

end LorentzMirror.Affine
