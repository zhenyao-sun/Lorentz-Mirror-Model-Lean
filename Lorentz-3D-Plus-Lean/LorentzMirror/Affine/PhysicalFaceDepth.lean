import LorentzMirror.Affine.FacePairComparison
import LorentzMirror.Affine.PhysicalWindowEdges
import LorentzMirror.Affine.MidpointCentralEdge

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (s : V.PathSigns ω) (axis : Fin d) (p : ℝ)

local notation "O" => V.orientationFromSigns ω core s
local notation "G" => V.directed ω core (O)
local notation "a" => increment V ω core s axis p

/-- Exact trial score at a physical sampled bond when its actual central
crossing and the ideal arrow have the same scaled increment and matched
head windows. The physical bond score uses the sign of its oriented
crossing, including a reversal. -/
theorem physical_bondScore_eq_ideal_of_layers {J U F : Type*} [Fintype F]
    (H : DirectedNetwork J U F) (b : F → ℝ)
    (R : ℕ → V.Interior ω core → J → Prop)
    (layers : ∀ n x y, R (n+1) x y → DepthAgrees (G) H (a) b (R n) x y)
    (K : ℕ) (z : Crossing V ω core (O)) (f : F) {x : V.Interior ω core} {y : J}
    (hx : (G).head z.1.val = .inl x) (hy : H.head f = .inl y)
    (hab : a z.1.val = b f) (hhead : R K x y) :
    bondScore V ω core (O) ((G).fluxWeight (a) (trial (G) (a) K))
        (positiveBond V ω core (O) z) =
      crossingSign V ω core (O) z * H.fluxWeight b (trial H b K) f := by
  rw [bondScore_of_crossing]
  exact crossingScore_eq_of_layers (G) H (a) b R layers K z.1.val f
    (crossingSign V ω core (O) z) hx hy hab hhead

end LorentzMirror.Affine.CutVolume

namespace LorentzMirror.Affine.Raw

open Moments
open CutVolume

variable {d : ℕ}

/-- The central bond selected by the two certified half-searches is
a scored bond of the actual cut graph whenever the endpoint marks
survive in the core and the interval is intact. Its underlying jump
length is exactly the ideal two-half-search length. -/
theorem midpoint_central_physical_crossing_ports (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core)
    (a : Site d) (i : Fin d) (l r : ℕ)
    (hvol : ∀ j ≤ l + 1 + r,
      raySite (midpointRay a i false l) (i, true) j ∈ V.sites)
    (hcut : ∀ j (hj : j < l + 1 + r),
      ¬V.IsTerminated (⟨raySite (midpointRay a i false l) (i, true) j, hvol j hj.le⟩, (i, true)))
    (hl : midpointRay a i false l ∈ core) (hr : midpointRay a i true r ∈ core)
    (hbl : ∀ j < l, midpointRay a i false j ∉ core ∧
      ω (midpointRay a i false j) = Matching.straight d)
    (hbr : ∀ j < r, midpointRay a i true j ∉ core ∧
      ω (midpointRay a i true j) = Matching.straight d)
    (hact : ∀ x : V.PortAt, x.1.val = midpointRay a i false l → x.2 = (i,true) →
      V.Active ω (.inl x)) :
    ∃ z : Crossing V ω core O,
      (positiveBond V ω core O z).1.val = a ∧ (positiveBond V ω core O z).2 = (i,true) ∧
      (V.alternating ω core).length z.1.val.val = l + 1 + r ∧
      ∃ xl xr : V.PortAt, xl.1.val = midpointRay a i false l ∧ xr.1.val = midpointRay a i true r ∧
        xl.2 = (i,true) ∧ xr.2 = (i,false) ∧
        ((z.1.val.val.val.val = .inl xl ∧
          (V.reverseJump ω core z.1.val.val).val.val = .inl xr ∧ crossingSign V ω core O z = 1) ∨
         (z.1.val.val.val.val = .inl xr ∧
          (V.reverseJump ω core z.1.val.val).val.val = .inl xl ∧ crossingSign V ω core O z = -1)) := by
  obtain ⟨e,xl,xr,he₁,he₂,hxl,hxr,hil,hir,hL,v,hv,hvi,ht⟩ :=
    midpoint_central_erased_trace V ω core a i l r hvol hcut hl hr hbl hbr
  have he : V.Active ω e.val := he₁ ▸ hact xl hxl hil
  obtain ⟨j,hj,hjL,hjo,hjt⟩ := activeJump_of_erasedTrace V ω core e he
  have hh : l < (V.alternating ω core).length j := by rw [hjL,hL]; omega
  obtain ⟨z,hz,hdir⟩ := crossing_of_positive_route_dart V ω core O j xl xr v
    (hj.trans he₁) (hjo.trans he₂) ⟨l,hh⟩ ((hjt ⟨l,hh⟩).trans ht) (congrArg Prod.snd hvi)
  refine ⟨z,by rw [hz,hv],by rw [hz,hvi],?_,xl,xr,hxl,hxr,hil,hir,?_⟩
  · rcases hdir with ⟨he,_⟩ | ⟨he,_⟩
    · rw [he,hjL,hL]
    · rw [he,show V.reverseJump ω core j = (V.alternating ω core).opposite j from rfl,
        Alternating.length_opposite,hjL,hL]
  · rcases hdir with ⟨he,hs⟩ | ⟨he,hs⟩
    · exact Or.inl ⟨by rw [he]; exact hj.trans he₁,by rw [he]; exact hjo.trans he₂,hs⟩
    · refine Or.inr ⟨?_,?_,hs⟩
      · rw [he]
        exact hjo.trans he₂
      · rw [he,V.reverseJump_reverseJump]
        exact hj.trans he₁

theorem midpoint_central_physical_crossing_endpoints (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core)
    (a : Site d) (i : Fin d) (l r : ℕ)
    (hvol : ∀ j ≤ l + 1 + r,
      raySite (midpointRay a i false l) (i, true) j ∈ V.sites)
    (hcut : ∀ j (hj : j < l + 1 + r),
      ¬V.IsTerminated (⟨raySite (midpointRay a i false l) (i, true) j, hvol j hj.le⟩, (i, true)))
    (hl : midpointRay a i false l ∈ core) (hr : midpointRay a i true r ∈ core)
    (hbl : ∀ j < l, midpointRay a i false j ∉ core ∧
      ω (midpointRay a i false j) = Matching.straight d)
    (hbr : ∀ j < r, midpointRay a i true j ∉ core ∧
      ω (midpointRay a i true j) = Matching.straight d)
    (hact : ∀ x : V.PortAt, x.1.val = midpointRay a i false l → x.2 = (i,true) →
      V.Active ω (.inl x)) :
    ∃ z : Crossing V ω core O,
      (positiveBond V ω core O z).1.val = a ∧ (positiveBond V ω core O z).2 = (i,true) ∧
      (V.alternating ω core).length z.1.val.val = l + 1 + r ∧
      ∃ xl xr : V.PortAt, xl.1.val = midpointRay a i false l ∧ xr.1.val = midpointRay a i true r ∧
        ((z.1.val.val.val.val = .inl xl ∧
          (V.reverseJump ω core z.1.val.val).val.val = .inl xr ∧ crossingSign V ω core O z = 1) ∨
         (z.1.val.val.val.val = .inl xr ∧
          (V.reverseJump ω core z.1.val.val).val.val = .inl xl ∧ crossingSign V ω core O z = -1)) := by
  obtain ⟨z,hz,hd,hL,xl,xr,hl',hr',_,_,hdir⟩ :=
    midpoint_central_physical_crossing_ports V ω core O a i l r hvol hcut hl hr hbl hbr hact
  exact ⟨z,hz,hd,hL,xl,xr,hl',hr',hdir⟩

/-- The central bond selected by the two certified half-searches is
a scored bond of the actual cut graph whenever the endpoint marks
survive in the core and the interval is intact. Its underlying jump
length is exactly the ideal two-half-search length. -/
theorem midpoint_central_physical_crossing (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core)
    (a : Site d) (i : Fin d) (l r : ℕ)
    (hvol : ∀ j ≤ l + 1 + r,
      raySite (midpointRay a i false l) (i, true) j ∈ V.sites)
    (hcut : ∀ j (hj : j < l + 1 + r),
      ¬V.IsTerminated (⟨raySite (midpointRay a i false l) (i, true) j, hvol j hj.le⟩, (i, true)))
    (hl : midpointRay a i false l ∈ core) (hr : midpointRay a i true r ∈ core)
    (hbl : ∀ j < l, midpointRay a i false j ∉ core ∧
      ω (midpointRay a i false j) = Matching.straight d)
    (hbr : ∀ j < r, midpointRay a i true j ∉ core ∧
      ω (midpointRay a i true j) = Matching.straight d)
    (hact : ∀ x : V.PortAt, x.1.val = midpointRay a i false l → x.2 = (i,true) →
      V.Active ω (.inl x)) :
    ∃ z : Crossing V ω core O,
      (positiveBond V ω core O z).1.val = a ∧ (positiveBond V ω core O z).2 = (i,true) ∧
      (V.alternating ω core).length z.1.val.val = l + 1 + r := by
  obtain ⟨z,hz,hv,hlen,_⟩ := midpoint_central_physical_crossing_endpoints V ω core O a i l r hvol hcut
    hl hr hbl hbr hact
  exact ⟨z,hz,hv,hlen⟩

end LorentzMirror.Affine.Raw
