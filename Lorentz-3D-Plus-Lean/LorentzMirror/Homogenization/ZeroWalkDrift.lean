import LorentzMirror.Homogenization.ZeroObservedCurrentPair

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The active physical star, in the fixed named-port frame at a
given site. -/
noncomputable def observedZeroStar (L M K slope : ℝ) (x : Site d)
    (z : RootedZeroSignedSample b d) : Finset (Port d) :=
  zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) x

/-- The actual zero-cut displacement in the named departure frame.
Missing incidences contribute zero in the finite star sums. -/
noncomputable def observedZeroDisplacement (L M K slope : ℝ) (a : State d)
    (i : Fin d) (z : RootedZeroSignedSample b d) : ℝ :=
  ((observedZeroEndpoint (B := B) L M K slope a z).map
    (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0

noncomputable def observedZeroOutgoingMean (L M K slope : ℝ) (x : Site d) (i : Fin d)
    (J : State d → ℝ) (z : RootedZeroSignedSample b d) : ℝ :=
  let out := (observedZeroStar (B := B) L M K slope x z).filter (fun q => z.2 (x,q) = true)
  (∑ q ∈ out, ((observedZeroDisplacement (B := B) L M K slope (x,q) i z + J (x,q))/2)) / out.card

noncomputable def observedZeroIncomingMean (L M K slope : ℝ) (x : Site d) (i : Fin d)
    (J : State d → ℝ) (z : RootedZeroSignedSample b d) : ℝ :=
  let incoming := (observedZeroStar (B := B) L M K slope x z).filter (fun q => z.2 (x,q) = false)
  (∑ q ∈ incoming, ((-observedZeroDisplacement (B := B) L M K slope (x,q) i z + J (x,q))/2)) /
    incoming.card

private theorem observedForce_eq_signedDisplacement
    (L M K slope : ℝ) (a : State d) (i : Fin d) (z : RootedZeroSignedSample b d) :
    rootedZeroReadWindow (B := B) L M K slope Prod.snd true a i 1 (fun _ => 1) z =
      ∑ q ∈ observedZeroStar (B := B) L M K slope a.1 z,
        if z.2 (a.1,q) then observedZeroDisplacement (B := B) L M K slope (a.1,q) i z
        else -observedZeroDisplacement (B := B) L M K slope (a.1,q) i z := by
  simp only [rootedZeroReadWindow,zeroNamedWindow,ite_true,zeroPolynomialPotential,
    Finset.range_one,Finset.sum_singleton,one_mul,Function.iterate_zero,id_eq]
  unfold zeroCurrentForce observedZeroStar
  apply Finset.sum_congr rfl
  intro q _
  unfold observedZeroDisplacement observedZeroEndpoint
  cases h : zeroCurrentEndpoint (fun y => (z.1.2 y).2)
      (zeroSampleCore (B := B) L M K slope z.1) (a.1,q) <;> simp

/-- The two drift means for the forward and backward walk cancel
exactly at each observed balanced physical star. On a reciprocal
arrival port the named displacement and the incidence current are
both negated, yielding the incoming oriented summand (a-J). -/
theorem observedZeroMeans_cancel (L M K slope : ℝ) (a : State d) (i : Fin d)
    (J : State d → ℝ) (z : RootedZeroSignedSample b d)
    (hdiv : -(∑ q : Port d, J (a.1,q)) =
      rootedZeroReadWindow (B := B) L M K slope Prod.snd true a i 1 (fun _ => 1) z)
    (hzero : ∀ q ∉ observedZeroStar (B := B) L M K slope a.1 z, J (a.1,q) = 0)
    (hbal : ((observedZeroStar (B := B) L M K slope a.1 z).filter
      (fun q => z.2 (a.1,q) = true)).card =
      ((observedZeroStar (B := B) L M K slope a.1 z).filter
      (fun q => z.2 (a.1,q) = false)).card) :
    observedZeroOutgoingMean (B := B) L M K slope a.1 i J z =
      -observedZeroIncomingMean (B := B) L M K slope a.1 i J z := by
  let star := observedZeroStar (B := B) L M K slope a.1 z
  let out := star.filter (fun q => z.2 (a.1,q) = true)
  let incoming := star.filter (fun q => z.2 (a.1,q) = false)
  let X q := observedZeroDisplacement (B := B) L M K slope (a.1,q) i z
  have hu : ∑ q : Port d, J (a.1,q) = ∑ q ∈ star, J (a.1,q) := by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hzero q hq)).symm
  have hdisj : Disjoint out incoming := by
    refine Finset.disjoint_left.mpr fun q hq hq' => ?_
    exact Bool.noConfusion ((Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hq').2)
  have hun : out ∪ incoming = star := by
    ext q
    cases h : z.2 (a.1,q) <;> simp [out,incoming,h]
  have hsplit : (∑ q ∈ out, (X q + J (a.1,q))) +
      (∑ q ∈ incoming, (-X q + J (a.1,q))) = 0 := by
    let g q := (if z.2 (a.1,q) then X q else -X q) + J (a.1,q)
    have hout : (∑ q ∈ out, (X q + J (a.1,q))) = ∑ q ∈ out, g q := by
      exact Finset.sum_congr rfl (fun q hq => by simp [g,(Finset.mem_filter.mp hq).2])
    have hin : (∑ q ∈ incoming, (-X q + J (a.1,q))) = ∑ q ∈ incoming, g q := by
      exact Finset.sum_congr rfl (fun q hq => by simp [g,(Finset.mem_filter.mp hq).2])
    rw [hout,hin,← Finset.sum_union hdisj,hun]
    simp only [g,Finset.sum_add_distrib]
    rw [observedForce_eq_signedDisplacement,hu] at hdiv
    change -(∑ q ∈ star, J (a.1,q)) = ∑ q ∈ star, (if z.2 (a.1,q) then X q else -X q) at hdiv
    rw [← hdiv,neg_add_cancel]
  change ((∑ q ∈ out, ((X q + J (a.1,q))/2)) / (out.card : ℝ)) =
    -((∑ q ∈ incoming, ((-X q + J (a.1,q))/2)) / (incoming.card : ℝ))
  change out.card = incoming.card at hbal
  rw [hbal,← Finset.sum_div,← Finset.sum_div,← neg_div,← neg_div]
  congr 2
  exact eq_neg_of_add_eq_zero_left hsplit

/-- Exact forward/backward centering identity for a physical walk
prefix. Its two sums use the actual signed coordinate displacement
and current on each traversed named edge. The drift discrepancy is
only the difference at the two endpoint sites. -/
theorem observedZeroWalk_forwardBackward (L M K slope : ℝ) (i : Fin d)
    (z : RootedZeroSignedSample b d) (J : State d → ℝ)
    (vertex : ℕ → Site d) (departure arrival : ℕ → State d)
    (htail : ∀ j, (departure j).1 = vertex j)
    (hhead : ∀ j, (arrival j).1 = vertex (j+1))
    (hroute : ∀ j, observedZeroEndpoint (B := B) L M K slope (departure j) z = some (.inl (arrival j)))
    (hcent : ∀ x, observedZeroOutgoingMean (B := B) L M K slope x i J z =
      -observedZeroIncomingMean (B := B) L M K slope x i J z) (N : ℕ) :
    let disp j := observedZeroDisplacement (B := B) L M K slope (departure j) i z
    let out j := observedZeroOutgoingMean (B := B) L M K slope (vertex j) i J z
    let incoming j := observedZeroIncomingMean (B := B) L M K slope (vertex j) i J z
    realSite (vertex N) i - realSite (vertex 0) i =
      (∑ j ∈ Finset.range N, ((disp j + J (departure j))/2 - out j)) +
      (∑ j ∈ Finset.range N, ((disp j - J (departure j))/2 - incoming (j+1))) +
      out 0 - out N := by
  intro disp out incoming
  have hd j : disp j = realSite (vertex (j+1)) i - realSite (vertex j) i := by
    simp [disp,observedZeroDisplacement,hroute,rootedDartPosition,htail,hhead]
  have hi j : incoming j = -out j := by
    change observedZeroIncomingMean (B := B) L M K slope (vertex j) i J z =
      -observedZeroOutgoingMean (B := B) L M K slope (vertex j) i J z
    rw [hcent,neg_neg]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,hd N,hi (N+1)]
    linarith

end LorentzMirror.Homogenization
