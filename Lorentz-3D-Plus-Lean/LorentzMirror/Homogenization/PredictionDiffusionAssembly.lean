import LorentzMirror.Homogenization.PredictionCommonPhysicalLimits
import LorentzMirror.Affine.DiffusionAssembly

namespace LorentzMirror.Homogenization

/-- The unchanged approved diffusion statement follows from the exact
original-law (28) amplitudes. Escape, moments, both physical limits,
and the affine dilute comparison use the verified source theorems. -/
theorem diffusion_of_physicalPortAmplitudes (h : PhysicalPortAmplitudeLimit) :
    DiffusionStatement :=
  Affine.diffusion_of_common_physical_limits (commonPhysicalLimits_of_portAmplitudes h)

end LorentzMirror.Homogenization
