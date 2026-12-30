import LorentzMirror.Homogenization.PhysicalResolventCurrent
import LorentzMirror.Homogenization.RootedCurrentJointLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory
open scoped Classical BigOperators unitInterval Topology ENNReal

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
  (hr : Function.Injective rank)

local notation "V[" n "," z "]" => rootedCurrentVolume (B := B) n z
local notation "K[" n "," z "]" =>
  rootedCurrentCore (B := B) lineCap trailCap incompleteCap expansion n z
local notation "ω[" z "]" => sampleMatching z.1
local notation "S[" n "," z "]" => rootedCurrentSigns (B := B) rank hr n z

/-- The exact finite resolvent current under the actual rooted sample,
read along a named site's incidence and zero at absent incidences. -/
noncomputable def rootedFiniteResolventAt (n : ℕ) (a : State d) (i : Fin d)
    (z : RootedSignedSample b d) : ℝ :=
  if a.2 ∈ finiteCurrentPorts (V[n,z]) ω[z] (S[n,z]) (K[n,z]) a.1 then
    finiteNamedIncidenceCurrent (V[n,z]) ω[z] (K[n,z])
      (finitePhysicalCoordinatePotential (V[n,z]) ω[z] (K[n,z]) (S[n,z]) i) a
  else 0

noncomputable def rootedFiniteForcingAt (n : ℕ) (x : Site d) (i : Fin d)
    (z : RootedSignedSample b d) : ℝ :=
  finiteNamedCoordinateForce (V[n,z]) ω[z] (S[n,z]) (K[n,z]) i x

/-- The finite physical divergence identity on every named site of
the rooted law, with the entire unweighted half-port star. -/
theorem rootedFiniteResolvent_divergence (n : ℕ) (x : Site d) (i : Fin d)
    (z : RootedSignedSample b d) :
    -(∑ q : Port d, rootedFiniteResolventAt (B := B) lineCap trailCap incompleteCap expansion
      rank hr n (x,q) i z) =
    rootedFiniteForcingAt (B := B) lineCap trailCap incompleteCap expansion rank hr n x i z := by
  unfold rootedFiniteResolventAt rootedFiniteForcingAt
  have hf := Finset.sum_filter
    (s := (Finset.univ : Finset (Port d)))
    (p := fun q => q ∈ finiteCurrentPorts (V[n,z]) ω[z] (S[n,z]) (K[n,z]) x)
    (f := fun q => finiteNamedIncidenceCurrent (V[n,z]) ω[z] (K[n,z])
      (finitePhysicalCoordinatePotential (V[n,z]) ω[z] (K[n,z]) (S[n,z]) i) (x,q))
  rw [← hf,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact finitePhysicalCoordinatePotential_named_divergence_site _ _ _ _ _ _

/-- If the actual finite resolvent currents and forcing converge in
(L^2), the limit satisfies the physical divergence identity in
(L^2). This transfers an exact finite identity and leaves the
uniform approximation budget as a separate obligation. -/
theorem rootedCurrent_divergence_of_convergence (p : ℝ) (rate : I) (x : Site d) (i : Fin d)
    (J : Port d → Lp ℝ 2 (rootedSignedLaw b d p rate)) (g : Lp ℝ 2 (rootedSignedLaw b d p rate))
    (hJ : ∀ n q, MemLp (rootedFiniteResolventAt (B := B) lineCap trailCap incompleteCap expansion
      rank hr n (x,q) i) 2 (rootedSignedLaw b d p rate))
    (hg : ∀ n, MemLp (rootedFiniteForcingAt (B := B) lineCap trailCap incompleteCap expansion
      rank hr n x i) 2 (rootedSignedLaw b d p rate))
    (hJL : ∀ q, Tendsto (fun n => (hJ n q).toLp _) atTop (𝓝 (J q)))
    (hgL : Tendsto (fun n => (hg n).toLp _) atTop (𝓝 g)) :
    -(∑ q, J q) = g := by
  let μ := rootedSignedLaw b d p rate
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let Jn (n : ℕ) (q : Port d) : Lp ℝ 2 μ := (hJ n q).toLp _
  let gn (n : ℕ) : Lp ℝ 2 μ := (hg n).toLp _
  have hd (n : ℕ) : -(∑ q, Jn n q) = gn n := by
    apply Lp.ext
    have hsum := Lp.coeFn_fun_finsetSum Finset.univ (Jn n)
    have hJae (q : Port d) := MemLp.coeFn_toLp (hJ n q)
    filter_upwards [Lp.coeFn_neg (∑ q, Jn n q),hsum,ae_all_iff.mpr hJae,
      MemLp.coeFn_toLp (hg n)] with z hneg hs hj hforce
    change (-(∑ q, Jn n q) : Lp ℝ 2 μ) z = gn n z
    calc
      _ = -(∑ q, Jn n q z) := hneg.trans (congrArg Neg.neg hs)
      _ = -(∑ q, rootedFiniteResolventAt (B := B) lineCap trailCap incompleteCap expansion
          rank hr n (x,q) i z) := congrArg Neg.neg (Finset.sum_congr rfl (fun q _ => hj q))
      _ = _ := (rootedFiniteResolvent_divergence (B := B) lineCap trailCap incompleteCap expansion
        rank hr n x i z).trans hforce.symm
  have hlim : Tendsto (fun n => -(∑ q, Jn n q)) atTop (𝓝 (-(∑ q, J q))) :=
    (tendsto_finsetSum Finset.univ (fun q _ => hJL q)).neg
  exact tendsto_nhds_unique hlim (hgL.congr fun n => (hd n).symm)

end LorentzMirror.Homogenization
