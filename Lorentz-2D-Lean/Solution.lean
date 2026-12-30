import Lorentz

open MeasureTheory

namespace Lorentz

/-- For fixed `0 < q < 1`, almost surely every iid Lorentz trajectory is a finite circuit. -/
theorem ae_allCircuits (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∀ᵐ ω ∂iidLaw q hq, AllCircuits ω :=
  ae_allCircuits_of_transport q hq (Transport.iid_packing_growth q hq)

end Lorentz
