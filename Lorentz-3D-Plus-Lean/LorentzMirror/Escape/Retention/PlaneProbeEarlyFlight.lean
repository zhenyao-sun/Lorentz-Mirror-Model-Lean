import LorentzMirror.Escape.Retention.ClippedFlightPrefixCost
import LorentzMirror.Escape.Retention.PlaneProbeEarlyConfinement

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- A live early straight continuation is entirely in its first
physical row until it leaves the original central margin. -/
theorem flightTrace_early_displacement (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (m n : ℕ) (hmn : m+n ≤ B) (x y : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m)
    (hy : report.flightTrace x n = some y) :
    y.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j (m+n) ∧
      y.2 = x.2 ∧
      unionPhysicalSite (lower := lower) (positive := positive) y.1 =
        unionPhysicalSite (lower := lower) (positive := positive) x.1 +
          n • (clippedPort (positive j) x.2).displacement := by
  induction n generalizing y with
  | zero =>
      change some x = some y at hy
      cases Option.some.inj hy
      simpa using hx
  | succ n ih =>
      unfold flightTrace at hy
      rw [Function.iterate_succ_apply'] at hy
      change (report.flightTrace x n).bind report.straightNext = some y at hy
      cases he : report.flightTrace x n with
      | none => simp [he] at hy
      | some z =>
          simp only [he,Option.bind_some,straightNext] at hy
          cases hmove : report.exteriorLinks.move (z.1,z.2) with
          | none => simp [hmove] at hy
          | some next =>
              simp only [hmove,Option.map_some,Option.some.injEq] at hy
              subst y
              obtain ⟨hz,hv,hd⟩ := ih (by omega) z he
              obtain ⟨hn,hstep,hvel⟩ := report.earlyEnvelope_live_step origin B hface
                (show m+n < B by omega) hz hmove
              refine ⟨by simpa only [Nat.add_assoc] using hn,hvel.trans hv,?_⟩
              rw [hstep,hd,hv,succ_nsmul,add_assoc]

/-- A transverse pivot cannot arise on a completed early short
flight: a positive number of straight decisions in the central
margin moves its flight axis strictly. -/
theorem flightTrace_early_ne_start (origin : I → Site d) (B : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (j : I) (m n : ℕ) (hn : 0 < n) (hmn : m+n ≤ B) (x y : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j m)
    (hy : report.flightTrace x n = some y) :
    unionPhysicalSite (lower := lower) (positive := positive) y.1 ≠
      unionPhysicalSite (lower := lower) (positive := positive) x.1 := by
  intro he
  have hp := (report.flightTrace_early_displacement origin B hface j m n hmn x y hx hy).2.2
  rw [he] at hp
  have hi := congrFun (add_left_cancel (by simpa only [add_zero] using hp.symm) :
    n • (clippedPort (positive j) x.2).displacement = 0) x.2.1
  rcases x.2 with ⟨i,s⟩
  cases s <;> cases hz : positive j i <;>
    simp [clippedPort,Port.displacement,Pi.smul_apply,hz] at hi <;> omega

end LorentzMirror.Retention.ClippedUnionExterior
