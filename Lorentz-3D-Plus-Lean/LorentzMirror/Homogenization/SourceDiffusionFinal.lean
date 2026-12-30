import LorentzMirror.Homogenization.SourcePhysicalAmplitudeFinal
import LorentzMirror.Homogenization.PredictionDiffusionAssembly

namespace LorentzMirror.Homogenization

/-- The exact approved diffusion statement, on the original fixed
escape law and with the same physical variance and dilute estimate. -/
theorem diffusion : DiffusionStatement :=
  diffusion_of_physicalPortAmplitudes physicalPortAmplitudeLimit

end LorentzMirror.Homogenization
