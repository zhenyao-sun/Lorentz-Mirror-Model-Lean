module

public import Lorentz.AxialSeed.Boundary
public import Lorentz.RouteInverse

@[expose] public section

namespace Lorentz.AxialSeed

open Lorentz.LocalCounts Lorentz.Surgery

/-- The physical switch keeps a left inlet and the reverse of the old
right outlet. The latter now starts the long top return. -/
structure AxialSwitch {s : ℤ} (ω : Config) (a b : CutStub (steepCut s)) where
  site : Vertex
  site_inside : site ∈ steepCut s
  pairing : Pairing
  changes : pairing ≠ ω site
  crossing : axialCrossing s (switch ω site pairing) a
  returnPath : topReturn (switch ω site pairing) (otherEnd b ω)
  inverse : ω ∈ oneSwitchCandidates a (switch ω site pairing)
    (terminalSites (otherEnd b ω) (switch ω site pairing))

end Lorentz.AxialSeed
