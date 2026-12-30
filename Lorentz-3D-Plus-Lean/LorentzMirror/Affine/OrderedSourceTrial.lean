import LorentzMirror.Affine.OrderedFullTrial

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale DirectedNetwork

noncomputable section

def actualMarkedBulkResidual {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) : ℝ :=
  (∫ w, ∑ x : sites, ∫ u, (actualMarkedResidual corners inside embed axis p K (w,x) u)^2
    ∂(Measure.infinitePi fun _ : ℕ => fairCoin) ∂markedFiniteLaw sites p rate) / (p * sites.card)

theorem ordered_marked_source_budget {d : ℕ} (anchor : Site d) (radius B b : ℕ)
    (hB : 0 < B) (hb : 1 < b) (p raw short long : ℝ) (hp : 0 < p)
    {Λ : Type} (cuts : Filter Λ) (rate : Λ → I) (hr : Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0))
    (budget : ℝ × ℝ → ℝ) (hcon : Continuous budget) (payoff : ℕ → Λ → ℝ) :
    let E := (((2*radius+1)^d : ℕ) : ℝ)*(2*d : ℕ)
    let P (top : ℕ) (i : Λ) := raw + E*(rate i : ℝ) +
      ((markedShellBoundary anchor (B*b^top) radius).card : ℝ) / ((B*b^top : ℕ) : ℝ)^d
    let Q (top : ℕ) (i : Λ) :=
      let sites := CutVolume.cellSites anchor (B*b^top)
      (short*(2*(d : ℝ)*(p+(rate i : ℝ))*sites.card+exteriorPortCount sites)+long*sites.card) / (p*sites.card)
    (∀ top i, 0 < top → payoff top i ≤ budget (P top i,Q top i)) →
    OrderedUpper cuts payoff (budget (raw,(short*(2*(d : ℝ)*p)+long)/p)) := by
  intro E P Q hfinite eps heps
  let final := budget (raw,(short*(2*(d : ℝ)*p)+long)/p)
  have hcut : Tendsto (fun i => budget (raw+E*(rate i : ℝ),
      (short*(2*(d : ℝ)*(p+(rate i : ℝ)))+long)/p)) cuts (𝓝 final) := by
    have h : Continuous (fun r : ℝ => budget (raw+E*r,(short*(2*(d : ℝ)*(p+r))+long)/p)) := by fun_prop
    have ht := (h.continuousAt (x := 0)).tendsto.comp hr
    change Tendsto (fun i => budget (raw+E*(rate i : ℝ),
      (short*(2*(d : ℝ)*(p+(rate i : ℝ)))+long)/p)) cuts
      (𝓝 (budget (raw+E*0,(short*(2*(d : ℝ)*(p+0))+long)/p))) at ht
    simpa only [mul_zero,add_zero,final] using ht
  filter_upwards [(tendsto_order.mp hcut).2 (final+eps/2) (by linarith)] with i hi
  have hv := markedSource_statistics_volume_limit anchor radius B b hB hb p (rate i : ℝ) raw short long hp
  have hv' := (hcon.tendsto _).comp hv
  have hlt : budget (raw+E*(rate i : ℝ),(short*(2*(d : ℝ)*(p+(rate i : ℝ)))+long)/p) < final+eps :=
    hi.trans (by linarith)
  filter_upwards [(tendsto_order.mp hv').2 _ hlt,Filter.eventually_gt_atTop (0 : ℕ)] with top ht htop
  exact (hfinite top i htop).trans ht.le

/-- The actual normalized full signed (39) trial error on the source
hierarchy, in the order increasing volume and then vanishing cuts.
The right side keeps only the remaining dilute-depth budget. -/
theorem eventually_ordered_fullTrial_source (n : ℕ) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hdepth : (1/20 : ℝ) < 1-c₁*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (extraPower : ℕ := 0) :
    ∃ (b : ℕ) (hb : 0 < b), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
        FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
          (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^(extraPower+2)))) ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q : I), (q : ℝ) = p → ∀ [NeZero (box p)],
      ∀ (anchor : Site (n+3)) (axis : Fin (n+3)),
      let B := box p
      let K := Affine.depth c₁ p
      let D : ℝ := (n+3 : ℕ)
      let raw := ((((D+1)*(1+2*D)^2+(1+2*D)+1) + (2*D+1)^(K+1)*(2*D+2)) +
        ((2*D-1)^3*(2*D+1)*(2*D+2))*((2*D-1)^2*(2*D+1))^K) * p^(1/20 : ℝ)
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let C := 2*b*B
      let short := (p*(((C*b : ℕ) : ℝ)+2))^4
      let long := (2*p)^4 * (4*D * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*(p^2)^2)))
      let Q := (short*(2*D*p)+long)/p
      let I₄ := (Fintype.card (Port (n+3)) : ℝ)^2 * (3 : ℝ)^4 * ((K : ℝ)^4+1) * 5^5
      let ρ : ℝ := 1/(2*D-1)
      let Iᵣ := D^2*((2+1/(1-D*ρ^2))/D^K)
      let Mᵣ := 8*D^3 * (((K : ℝ)+1)^4+(K : ℝ)^4)
      let ideal := ∫ t, idealDecoratedEnergy q axis K K (by omega) t ∂idealDecoratedLaw (n+3) q (K+1)
      let sites (top : ℕ) := CutVolume.cellSites anchor (B*b^top)
      let base (top : ℕ) := sampledCellBase (sites top) anchor B (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
      let corners (top : ℕ) z := frontierCorners anchor B b top (base top z)
      let inside (top : ℕ) z := frontierCorners_inside (B := B) (top := top) anchor hb (base top z)
      ∀ {Λ : Type} (cuts : Filter Λ) (rate : Λ → I),
        Tendsto (fun i => (rate i : ℝ)) cuts (𝓝 0) →
        OrderedUpper cuts (fun top i =>
          |actualMarkedFullTrial (corners top) (inside top) p (rate i) axis K - ideal|)
          (√raw * √(2*(D*(8+128*(K : ℝ)^4)*Q+I₄))) ∧
        (∀ (embed : ∀ top cuts, (sampleVolume (sites top) cuts).Dart ↪ ℕ),
          OrderedUpper cuts (fun top i =>
            actualMarkedBulkResidual (corners top) (inside top) p (rate i) axis K (embed top))
            (Iᵣ + √raw * √(Mᵣ*Q))) := by
  obtain ⟨b,hb,hodd,hsize,hgap,c,hc,hW,hfinite⟩ :=
    eventually_actualMarked_source_bulk_residual_bound n c₁ hc₁ hdepth extraPower
  refine ⟨b,hb,hodd,hsize,hgap,c,hc,hW,?_⟩
  have hweak : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^2)) := by
    filter_upwards [hW, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hw hp
    intro anchor top _
    exact (hw anchor top).mono_decay (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hp.1.le hp.2.le (show 2 ≤ extraPower+2 by omega)))
  filter_upwards [hfinite,actualMarkedTerminalCorrection_source_of_witness n b hb hsize c hweak,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hfinite hterm hp
  intro q hq _ anchor axis B K D raw A C short long Q I₄ ρ Iᵣ Mᵣ ideal sites base corners inside Λ cuts rate hr
  have hp0 : 0 < p := hp
  let embed (top : ℕ) (c : CutSample (sites top)) : (sampleVolume (sites top) c).Dart ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have hterm' := (hterm q hq anchor axis K false).2 cuts rate hr
  have hb' : 1 < b := (by decide : 1 < 16*2).trans_le
    ((Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))).trans hsize)
  let radius := (K+1)*(B/4)+1
  let trialBudget (z : ℝ × ℝ) := √z.1 * √(2*(D*(8+128*(K : ℝ)^4)*z.2+I₄))
  let residualBudget (z : ℝ × ℝ) := Iᵣ + √z.1 * √(Mᵣ*z.2)
  have ht : Continuous trialBudget := by unfold trialBudget; fun_prop
  have hR : Continuous residualBudget := by unfold residualBudget; fun_prop
  constructor
  · refine ordered_fullTrial_error cuts rate sites corners inside embed p hp0.le axis K ideal _ ?_ ?_
    · apply ordered_marked_source_budget anchor radius B b (NeZero.pos B) hb'
        p raw short long hp0 cuts rate hr trialBudget ht
      intro top i htop
      have hf := (hfinite q (rate i) hq anchor top htop (embed top) axis).1
      rw [hq] at hf
      apply hf.trans_eq
      dsimp [trialBudget,raw,short,long,D,C,A,radius,B,sites,I₄,K]
      congr 2
      push_cast
      ring
    · simpa only [hq] using hterm'
  · intro embed
    apply ordered_marked_source_budget anchor radius B b (NeZero.pos B) hb'
      p raw short long hp0 cuts rate hr residualBudget hR
    intro top i htop
    have hf := (hfinite q (rate i) hq anchor top htop (embed top) axis).2
    rw [hq] at hf
    apply hf.trans_eq
    dsimp [residualBudget,raw,short,long,D,C,A,radius,B,sites,I₄,K,Iᵣ,Mᵣ,ρ]
    congr 3
    push_cast
    ring

end
end LorentzMirror.Affine.Raw
