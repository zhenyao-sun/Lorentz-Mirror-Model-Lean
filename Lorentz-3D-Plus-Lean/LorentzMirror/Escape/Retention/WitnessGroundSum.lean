import LorentzMirror.Escape.Retention.WitnessScaleSum
import LorentzMirror.Escape.Retention.PhysicalWitnessMass
import LorentzMirror.Escape.Retention.PhysicalGroundTile

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- Telescope the actual intermediate descendant weights on the fine
graph after embedding all generation currents. The residual divergence
is the leaf mass and the signed artificial ground mass. -/
theorem witness_current_to_ground_sum (G : CurrentLevel) (height : ℕ)
    (η D : ℝ) (hη : 0 ≤ η) (hη' : 2*η < 1) (hD : 0 ≤ D)
    (layerMass : ℕ → G.Vertex → ℝ) (ground : G.Vertex → ℝ)
    (heightFlow : ℕ → G.Edge → ℝ) (top : G.Edge → ℝ)
    (hdiv : ∀ r < height, ∀ x, G.divergence (heightFlow r) x = layerMass r x-layerMass (r+1) x)
    (htopDiv : ∀ x, G.divergence top x = layerMass height x-(2 : ℝ)^height*ground x)
    (hheight : ∀ r < height, G.energy (heightFlow r) ≤ 2*D*(2 : ℝ)^height*(2*η)^r)
    (htop : G.energy top ≤ (2 : ℝ)^(2*height)*η^height) :
    ∃ J : G.Edge → ℝ,
      (∀ x, G.divergence J x = layerMass 0 x-(2 : ℝ)^height*ground x) ∧
      G.energy J ≤ (2 : ℝ)^height*(Real.sqrt (2*D)/(1-Real.sqrt (2*η))+1)^2 := by
  let J := fun e => (∑ r ∈ Finset.range height, heightFlow r e)+top e
  refine ⟨J,?_,witness_current_geometric_energy G height η D hη hη' hD heightFlow top hheight htop⟩
  intro x
  have hadd (f g : G.Edge → ℝ) :
      G.divergence (fun e => f e+g e) x = G.divergence f x+G.divergence g x := by
    unfold divergence currentDivergence
    have he (q : Prop) [Decidable q] (a b : ℝ) :
        (if q then a+b else 0) = (if q then a else 0)+(if q then b else 0) := by split <;> simp
    simp only [he,Finset.sum_add_distrib]
    ring
  have hfinite (n : ℕ) :
      G.divergence (fun e => ∑ r ∈ Finset.range n, heightFlow r e) x =
        ∑ r ∈ Finset.range n, G.divergence (heightFlow r) x := by
    induction n with
    | zero => simp [divergence,currentDivergence]
    | succ n ih => simp_rw [Finset.sum_range_succ,hadd,ih]
  have hs : (∑ r ∈ Finset.range height, G.divergence (heightFlow r) x) =
      layerMass 0 x-layerMass height x := by
    calc
      _ = ∑ r ∈ Finset.range height, (layerMass r x-layerMass (r+1) x) :=
        Finset.sum_congr rfl (fun r hr => hdiv r (Finset.mem_range.mp hr) x)
      _ = _ := by
        have telescope (n : ℕ) :
            (∑ r ∈ Finset.range n, (layerMass r x-layerMass (r+1) x)) =
              layerMass 0 x-layerMass n x := by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ,ih]; ring
        exact telescope height

  dsimp [J]
  rw [hadd,hfinite,hs,htopDiv]
  ring

end LorentzMirror.Retention
