import LorentzMirror.Moments.WalkKernel

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- A nonempty directed trace that can visit only interior vertices between
its first and last vertices. Edge labels preserve multiplicity on revisits. -/
inductive Through : I ⊕ T → I ⊕ T → List E → Prop
  | one (e : E) (x y : I ⊕ T) (ht : G.tail e = x) (hh : G.head e = y) :
      Through x y [e]
  | cons (e : E) (es : List E) (x y : I ⊕ T) (z : I)
      (ht : G.tail e = x) (hh : G.head e = .inl z)
      (h : Through (.inl z) y es) : Through x y (e :: es)

omit [Fintype E] in
theorem gradient_telescope {x y : I ⊕ T} {es : List E}
    (h : G.Through x y es) (coord : I ⊕ T → ℝ) :
    (es.map (G.gradient coord)).sum = coord y - coord x := by
  induction h with
  | one e x y ht hh => simp [gradient, ht, hh]
  | cons e es x y z ht hh _ ih =>
    simp only [List.map_cons, List.sum_cons, gradient, ht, hh,
      show (es.map (G.gradient coord)).sum = coord y - coord (.inl z) from ih]
    ring

def outgoingCenter (a : E → ℝ) (y : I → ℝ) (e : E) : ℝ :=
  a e + G.gradient (zeroExtend y) e -
    zeroExtend (G.outMean (fun f => a f + G.gradient (zeroExtend y) f)) (G.tail e)

def incomingCenter (a : E → ℝ) (y : I → ℝ) (e : E) : ℝ :=
  a e - G.gradient (zeroExtend y) e -
    zeroExtend (G.inMean (fun f => a f - G.gradient (zeroExtend y) f)) (G.head e)

theorem outFlux_outgoingCenter (hs : G.ReachesSink) (a : E → ℝ) (y : I → ℝ)
    (x : I) : G.outFlux (G.outgoingCenter a y) x = 0 := by
  let b : E → ℝ := fun f => a f + G.gradient (zeroExtend y) f
  let u : I → ℝ := G.outMean b
  have he : G.outgoingCenter a y = b - (fun e => zeroExtend u (G.tail e)) := rfl
  have h := congrFun (G.outFluxLinear.map_sub b (fun e => zeroExtend u (G.tail e))) x
  simp only [G.outFluxLinear_apply, Pi.sub_apply, G.outFlux_tail] at h
  rw [he, h]
  change G.outFlux b x - G.outDegree x * G.outMean b x = 0
  rw [G.degree_mul_outMean hs, sub_self]

/-- Opposite martingale centerings cancel along every actual terminal trace.
Only the grounded Poisson equation and interior degree balance are needed
for this deterministic decomposition. -/
theorem sum_centered_terminal (hb : G.Balanced) (a : E → ℝ) (y : I → ℝ)
    (hy : G.grounded y = G.incidence a) {s t : T} {es : List E}
    (h : G.Through (.inr s) (.inr t) es) :
    (es.map (G.outgoingCenter a y)).sum + (es.map (G.incomingCenter a y)).sum =
      2 * (es.map a).sum := by
  let o := G.outMean (fun e => a e + G.gradient (zeroExtend y) e)
  let i := G.inMean (fun e => a e - G.gradient (zeroExtend y) e)
  have hc (x : I) : o x + i x = 0 := G.paired_means_cancel hb a y hy x
  have hgeneral {x z : I ⊕ T} {fs : List E} (ht : G.Through x z fs) :
      (fs.map (G.outgoingCenter a y)).sum + (fs.map (G.incomingCenter a y)).sum =
        2 * (fs.map a).sum - zeroExtend o x - zeroExtend i z := by
    induction ht with
    | one e x z ht hh =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        outgoingCenter, incomingCenter, ht, hh]
      change a e + G.gradient (zeroExtend y) e - zeroExtend o x +
        (a e - G.gradient (zeroExtend y) e - zeroExtend i z) = _
      ring
    | cons e fs x z w ht hh _ ih =>
      simp only [List.map_cons, List.sum_cons, outgoingCenter, incomingCenter, ht, hh]
      change a e + G.gradient (zeroExtend y) e - zeroExtend o x +
          (fs.map (G.outgoingCenter a y)).sum +
        (a e - G.gradient (zeroExtend y) e - i w + (fs.map (G.incomingCenter a y)).sum) = _
      change (fs.map (G.outgoingCenter a y)).sum + (fs.map (G.incomingCenter a y)).sum =
        2 * (fs.map a).sum - o w - zeroExtend i z at ih
      linarith [hc w]
  simpa using hgeneral h

end

end LorentzMirror.Moments.DirectedNetwork
