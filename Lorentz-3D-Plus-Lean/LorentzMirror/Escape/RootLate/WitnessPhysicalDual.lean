import LorentzMirror.Escape.RootLate.WitnessFaceLoads
import LorentzMirror.Escape.RootLate.WitnessCurrentRestriction
import LorentzMirror.Escape.RootLate.WitnessTerminalLoad

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ e, V.cut e = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "C" => B.physicalContactCompression flags known hW X.origin width
local notation "contacts" => B.physicalFaceContacts X.origin width

set_option maxHeartbeats 900000 in
/-- The current divergence on the real witness leaves and the actual
complete-port errors are charged in the same subdivided report. -/
theorem witnessCompleteFaces_dual
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (b top : ℕ) (roots points leafs : Finset (Site d)) (good : Site d → Prop)
    (outside : ∀ x ∈ points, good x → x ∉ real → (tileParent b)^[top] x ∉ roots)
    (hleaf : leafs ⊆ points.filter good) (hreal : leafs ⊆ real)
    (Gnd : Site d → ℝ) (hground : ∀ x ∈ real, Gnd x = 0)
    (flow : (positiveTileLevel points).Edge → ℝ) (hflow : GoodEdgeSupport points good flow)
    (hdiv : ∀ x : (positiveTileLevel points).Vertex, x.val ∈ real →
      (positiveTileLevel points).divergence flow x = (if x.val ∈ leafs then 1 else 0) - Gnd x.val)
    (axis : leafs → Fin d) (side : leafs → Bool)
    (hbad : ∀ x : leafs, GridLink.head (x.val,(axis x,side x)) ∉ real)
    (volume : ∀ z ∈ V.sites, ∃ x : Site d, (tileParent b)^[top] x ∈ roots ∧
      z ∈ cellSites (scaledCellCorner X.origin width x) width)
    (K M h α β : ℝ) (hK : 0 < K) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(d-1) ≤ K)
    (shared : ∀ (i j : real) a, j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : real) (v : Port d), (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ roots →
      K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) v.1).card)
    (hports : ∀ x : leafs, K ≤ (Fintype.card (X.CompleteFace ⟨x.val,hreal x.property⟩ (axis x)) : ℝ))
    (expand : X.Expands h) (u : (C).graph.OccupiedSite → ℝ) :
    let owner : leafs ↪ real := ⟨fun x => ⟨x.val,hreal x.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun z : real => z.val) he)⟩
    let port := witnessFaceContact B hcut flags known hW A J X hmark hknown owner axis side hbad
    let D := (8*(100+1280*(d:ℝ)^2/α^2)/β) * (M/(width:ℝ)^(d-1))
    (∑ a : Σ i, X.CompleteFace (owner i) (axis i),
      witnessFaceWeight B flags known A J X owner axis a *
      u (B.physicalContactSite flags known hW X.origin width (port a)))^2 ≤
      2*((positiveTileLevel points).energy flow + (leafs.card : ℝ))*D*(C).graph.supportGraph.edgeEnergy u := by
  intro owner port D
  let mean := X.refinedMean B flags known hW A J u
  let face := fun x : leafs => X.completeFaceAverage B hcut flags known hW A J hmark hknown
    (owner x) (axis x) (side x) u
  let E := (C).graph.supportGraph.edgeEnergy u
  let R := (positiveTileLevel points).energy flow
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomp := X.normalized_refined_comparison B hcut flags known hW A J b top roots hmark hknown
    volume K hK shared outer M h α β hM hmarks hα hβ hh hwidth expand u
  have hm := goodEdgeWitness_mean_bound b top roots real points leafs good outside hleaf hreal
    mean Gnd hground flow hflow hdiv
  have hm' : (∑ x, mean (owner x))^2 ≤ R*(D*E) := hm.trans (mul_le_mul_of_nonneg_left hcomp hR)
  have he := witnessFaceAverage_error B hcut flags known hW A J X hmark hknown owner axis side hbad
    K M h α β hK hM hmarks hα hβ hh hwidth hports expand u
  have hs : (∑ x, (face x - mean (owner x)))^2 ≤ (leafs.card:ℝ)*(D*E) := by
    have hh' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : leafs => (1:ℝ))
      (fun x => face x - mean (owner x))
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_coe] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [witnessFaceWeight_pairing B hcut flags known hW A J X hmark hknown owner axis side hbad]
  change (∑ x, face x)^2 ≤ 2*(R+(leafs.card:ℝ))*D*E
  have ht : ∑ x, face x = (∑ x, mean (owner x)) + ∑ x, (face x-mean (owner x)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [ht]
  calc
    _ ≤ 2*((∑ x, mean (owner x))^2 + (∑ x, (face x - mean (owner x)))^2) := by
      nlinarith only [sq_nonneg ((∑ x, mean (owner x)) - ∑ x, (face x - mean (owner x)))]
    _ ≤ 2*(R*(D*E) + (leafs.card:ℝ)*(D*E)) :=
      mul_le_mul_of_nonneg_left (add_le_add hm' hs) (by norm_num)
    _ = _ := by ring

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

/-- A selected subfamily of nonnegative loads inherits the full
dual budget by testing the full load on the absolute potential. -/
theorem dual_mono_nonnegativeLoads {V E I : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype I] (G : ArrowGraph V E)
    (point : I → V) (w sub : I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hsub : ∀ i, 0 ≤ sub i) (hle : ∀ i, sub i ≤ w i)
    (hdual : ∀ u, (∑ i, w i * u (point i))^2 ≤ K * G.edgeEnergy u) (u : V → ℝ) :
    (∑ i, sub i * u (point i))^2 ≤ K * G.edgeEnergy u := by
  have henergy : G.edgeEnergy (fun x => |u x|) ≤ G.edgeEnergy u := by
    apply Finset.sum_le_sum
    intro e _
    have habs (a : Option V) : grounded (fun x => |u x|) a = |grounded u a| := by
      cases a <;> simp [grounded]
    rw [habs,habs]
    rw [← sq_abs (|grounded u (G.tail e)| - |grounded u (G.head e)|),
      ← sq_abs (grounded u (G.tail e) - grounded u (G.head e))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
  have hsum : |∑ i, sub i * u (point i)| ≤ ∑ i, w i * |u (point i)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (hsub i)]
    exact mul_le_mul_of_nonneg_right (hle i) (abs_nonneg _)
  rw [← sq_abs (∑ i, sub i * u (point i))]
  exact ((pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans (hdual (fun x => |u x|))).trans
    (mul_le_mul_of_nonneg_left henergy hK)

end LorentzMirror.Retention.ArrowGraph
