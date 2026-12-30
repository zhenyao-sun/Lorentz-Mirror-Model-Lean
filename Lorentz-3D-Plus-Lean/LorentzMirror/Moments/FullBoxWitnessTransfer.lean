import LorentzMirror.Moments.FullBoxHierarchy

namespace LorentzMirror.Moments
open CutVolume CutVolume.RouteSection LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal unitInterval

variable {d B b top : ℕ} [NeZero B]

/-- The remaining physical witness estimate on the full uncut box:
each specified tile is bad and its strict ancestors are good. -/
def FullBoxWitnessBound (anchor : Site d) (B b top : ℕ) [NeZero B] (p : ℝ)
    (L K M : ℕ) (h : ℝ) (r : ℝ≥0∞) : Prop :=
  let sites := cellSites anchor (B*b^top)
  let base := uncutCellBase sites anchor B L K M h
  ∀ (n : ℕ) (x : Site d), n ≤ top → (tileParent b)^[top-n] x = 0 →
    ∀ i ∈ Finset.Icc 0 (top-n),
      markedBoxLaw sites p (highestBadOnChain (b := b) (top := top) base n x i) ≤ r^(2^(n+i))

theorem FullBoxWitnessBound.mono_decay {anchor : Site d} {p : ℝ} {L K M : ℕ}
    {h : ℝ} {r r' : ℝ≥0∞} (w : FullBoxWitnessBound anchor B b top p L K M h r)
    (hle : r ≤ r') : FullBoxWitnessBound anchor B b top p L K M h r' :=
  fun n x hn hx i hi => (w n x hn hx i hi).trans (pow_le_pow_left' hle _)

theorem FullBoxWitnessBound.top_gap {anchor : Site d} {p : ℝ} {L K M : ℕ} {h : ℝ} {r : ℝ≥0∞}
    (w : FullBoxWitnessBound anchor B b top p L K M h r) :
    let sites := cellSites anchor (B*b^top)
    markedBoxLaw sites p
      {z | ¬physicalTileGood b (uncutCellBase sites anchor B L K M h z) top 0} ≤ r^(2^top) := by
  have h := w top 0 le_rfl (by simp) 0 (by simp)
  simpa [highestBadOnChain] using h

private theorem exponential_witness_power (κ : ℝ) (n : ℕ) :
    (ENNReal.ofReal (Real.exp (-κ)))^(2^n) = ENNReal.ofReal (Real.exp (-κ * (2^n : ℕ))) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The same specified-tile witness bound controls the exact pre-cut
and post-cut depth tails consumed by the full depth moment. -/
theorem sampledCell_ancestor_tail_of_witness (anchor : Site d) (p : ℝ) (rate : I)
    (hb : 0 < b) (L K M : ℕ) (h κ : ℝ) (post : Bool)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (x : FullBottom b top ({0} : Finset (Site d))) (j : ℕ) (hj : j < top) :
    let sites := cellSites anchor (B*b^top)
    (markedFiniteLaw sites p rate).real {z | (tileParent b)^[j] x.val ∉
        physicalTileFrontier b top (sampledCellBase sites anchor B L K M h post z) {0} (top-j)} ≤
      2 * Real.exp (-κ * (2^j : ℕ)) := by
  intro sites
  have hx : (tileParent b)^[top-j] ((tileParent b)^[j] x.val) ∈ ({0} : Finset (Site d)) := by
    rw [← Function.iterate_add_apply, show top-j+j = top by omega]
    exact x.property
  have hw := sampledCell_frontier_gap (B := B) sites p rate anchor hb L K M h post j hj.le
    ((tileParent b)^[j] x.val) hx hκ (w _ _ hj.le (Finset.mem_singleton.mp hx))
  rw [exponential_witness_power, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at hw
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hw

/-- The top, local and nearby-tile exclusions of the full-box decoder
are controlled by the one uncut witness estimate. -/
theorem fullBox_jumpTailGood_gap_of_witness
    (p : ℝ) (hB : 6 ≤ B) (hb : 1 < b)
    (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M : ℕ) (h κ : ℝ) (hκ : 0 ≤ κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (anchor : Site d) (top : ℕ) (rate : I)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ)))) :
      let sites := cellSites anchor (B*b^top)
      let base := sampledCellBase sites anchor B L K M h true
      let corners z := frontierCorners anchor B b top (base z)
      let vol (z : MarkedSample sites × CutSample sites) := sampleVolume sites z.2
      let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
      ∀ (a : (sites × Port d) × Bool) (j : ℕ), 0 < j →
        2 * (b : ℝ) * (b : ℝ)^j < (b : ℝ)^top →
      (markedFiniteLaw sites p rate) {z | ¬ jumpTailGood (vol z) (env z) (sampleMark z.1)
        anchor B b top (jumpScale B b top (2 * (b : ℝ) * (b : ℝ)^j))
        (base z) {0} (corners z) (frontierCorners_inside anchor (by omega : 0 < b) (base z))
        transverse K M ((vol z).sampleDartLabel a)} ≤
      ENNReal.ofReal ((1 + 1 + (2*3^d : ℕ)*2 : ℝ) * Real.exp (-κ * (2^j : ℕ))) := by
  intro sites base corners vol env a j hj hfit
  have hb₀ : 0 < b := by omega
  have hb₁ := hb
  have hut := w.top_gap
  rw [exponential_witness_power] at hut
  obtain ⟨ht,hl⟩ := sampledCell_top_and_local_gap (top := top) anchor p rate hB hb₀ L K M h
    transverse offAxis
  apply jumpTailGood_branching_gap sites p rate anchor top j (by omega) hb₁ hfit
    base {0} corners (fun z => frontierCorners_inside anchor hb₀ (base z))
    transverse K M a κ 1 1 2 hκ (by norm_num) (by norm_num) (by norm_num)
  · simpa using ht.trans hut
  · simpa using hl.trans hut
  · intro t ht
    have hdepth : j+1 ≤ top := by
      have hb' : (1 : ℝ) < b := by exact_mod_cast hb₁
      by_contra! h
      have hp := pow_le_pow_right₀ hb'.le h.le
      rw [pow_succ] at hp
      nlinarith only [hp, hfit, pow_pos (zero_lt_one.trans hb') j, hb']
    have hroot := fixedCrossingTiles_ancestor_fullBox anchor B (j+1) hdepth ht
    have he := sampledCell_frontier_gap (B := B) sites p rate anchor hb₀ L K M h true
      (j+1) hdepth t hroot hsmall (w _ _ hdepth (Finset.mem_singleton.mp hroot))
    rw [exponential_witness_power, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at he
    exact he

/-- Original-law fixed-dart tail for the actual post-cut full-box
core. Unlike the integrated jump moment, this keeps the decay
prefactor required when charging rare long increments. -/
theorem markedFiniteLaw_fullBox_longJump_of_uncut_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (anchor : Site d) (top : ℕ) (rate : I)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ)))) :
      let sites := cellSites anchor (B*b^top)
      let base := sampledCellBase sites anchor B L K M h true
      let corners z := frontierCorners anchor B b top (base z)
      let vol z := sampleVolume sites z.2
      let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
      let core z := (vol z).retainedCore (env z) (sampleMark z.1) (corners z)
        (frontierCorners_inside anchor (show 0 < b by
          have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
          omega) (base z))
      ∀ (a : (sites × Port d) × Bool) (j : ℕ), 0 < j →
        (markedFiniteLaw sites p rate).real
          {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel a)
            ((2*b*B*b^j : ℕ) : ℝ)} ≤
          (4 + (2 * 3^d : ℕ) * 2 : ℝ) * (Real.exp (-min c κ))^(2^j) := by
  intro sites base corners vol env core
  have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
  have hb₀ : 0 < b := by omega
  have hb₁ : 1 < b := by omega
  have box : ∀ x ∈ sites, ∀ k, anchor k ≤ x k ∧ x k < anchor k + ((B*b^top : ℕ) : ℤ) := by
    intro x hx k
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    have hq : ((q k).val : ℤ) < ((B*b^top : ℕ) : ℤ) := by exact_mod_cast (q k).isLt
    exact ⟨by simpa using add_le_add_right (Int.ofNat_nonneg (q k).val) (anchor k),
      by simpa using add_lt_add_right hq (anchor k)⟩
  have hg := fullBox_jumpTailGood_gap_of_witness p hB hb₁ transverse offAxis L K M
    h κ hκ.le hsmall anchor top rate w
  have hh := markedFiniteLaw_branching_longJump_of_goodGap p hp hB hb hd transverse K M N
    hbudget c κ (1 + 1 + (2*3^d : ℕ)*2) hc hκ (by positivity) hcost sites rate anchor anchor top
    box base {0} corners (fun z => frontierCorners_inside anchor hb₀ (base z)) hg
  intro a j hj
  have he : (1+1+(2*3^d : ℕ)*2 : ℝ)+2 = (4+(2*3^d : ℕ)*2 : ℝ) := by ring
  simpa only [he,vol,env,core] using hh a j hj

/-- Uniform depth-weight budget with the actual full-box volume factor.
Taking post to be false gives the old cells used by the mean transfer. -/
theorem sampledCell_projectionDepthTotal_of_uncut_witness (p : ℝ)
    (L K M : ℕ) (h κ r : ℝ) (hκ : 0 < κ) (hr : 1 ≤ r)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2) (hb : 0 < b) (hs : 3 ≤ b^d) :
    ∃ C : ℝ, ∀ (anchor : Site d) (top : ℕ) (rate : I) (post : Bool),
      FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      (∫ z, projectionDepthTotal (top := top) (roots := ({0} : Finset (Site d))) hb hs
        (sampledCellBase sites anchor B L K M h post z) r ∂markedFiniteLaw sites p rate) ≤
        C * (sites.card : ℝ) := by
  obtain ⟨C,hC⟩ := projectionDepthTotal_integral_le r κ 2 hr hκ (by norm_num)
  refine ⟨max C 0, ?_⟩
  intro anchor top rate post w sites
  let μ := markedFiniteLaw sites p rate
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ,markedFiniteLaw]
    infer_instance
  have hdepth := hC μ (top := top) (roots := ({0} : Finset (Site d))) hb hs
    (sampledCellBase sites anchor B L K M h post)
    (fun x j hj => sampledCell_ancestor_tail_of_witness anchor p rate hb L K M h κ post hsmall w x j hj)
  have hcard : (fullBottomSites b top ({0} : Finset (Site d))).card ≤ sites.card := by
    have hbottom : (fullBottomSites b top ({0} : Finset (Site d))).card ≤ (b^top)^d := by
      have he : (b^d)^top = (b^top)^d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm d top]
      simpa only [Finset.card_singleton,one_mul,he] using
        fullBottomSites_card_le b top ({(0 : Site d)} : Finset (Site d))
    have hsCard : sites.card = (B*b^top)^d := by
      change (Finset.univ.image (fun q : Fin d → Fin (B*b^top) => fun i => anchor i + (q i : ℤ))).card = _
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y he
        funext i
        have hi := congrFun he i
        apply Fin.ext
        exact_mod_cast add_left_cancel hi
    rw [hsCard]
    exact hbottom.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (NeZero.pos B)) _)
  exact hdepth.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (le_max_right _ _)))

/-- All physical jump powers on the original full-box marked-and-cut
experiment follow from the one uncut witness estimate. In particular
the local event and the list of nearby roots are no longer independent
probability inputs. -/
theorem markedFiniteLaw_fullBox_jumpMoment_of_uncut_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (power : ℕ) :
    ∃ R : ℝ, ∀ (anchor : Site d) (top : ℕ) (rate : I),
      FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      let base := sampledCellBase sites anchor B L K M h true
      let corners z := frontierCorners anchor B b top (base z)
      let vol z := sampleVolume sites z.2
      let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
      let core z := (vol z).retainedCore (env z) (sampleMark z.1) (corners z)
        (frontierCorners_inside anchor (show 0 < b by
          have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
          omega) (base z))
      ∀ O : ∀ z, (vol z).Orientation (env z) (core z),
        (∫ z, ∑ e : (vol z).Arrow (env z) (core z) (O z),
          (((vol z).jumpSiteDiameter (env z) (core z) e.val + 1 : ℕ) : ℝ)^power
          ∂markedFiniteLaw sites p rate) ≤ R * (sites.card : ℝ) := by
  obtain ⟨R, hR⟩ := markedFiniteLaw_jumpMoment_of_goodGap p hp hB hb hd transverse K M N
    hbudget c κ (1+1+(2*3^d : ℕ)*2) hc hκ (by positivity) hcost power
  refine ⟨R, ?_⟩
  intro anchor top rate w sites base corners vol env core O
  have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
  have hb₀ : 0 < b := by omega
  have hb₁ : 1 < b := by omega
  have box : ∀ x ∈ sites, ∀ k, anchor k ≤ x k ∧ x k < anchor k + ((B*b^top : ℕ) : ℤ) := by
    intro x hx k
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    have hq : ((q k).val : ℤ) < ((B*b^top : ℕ) : ℤ) := by exact_mod_cast (q k).isLt
    exact ⟨by simpa using add_le_add_right (Int.ofNat_nonneg (q k).val) (anchor k),
      by simpa using add_lt_add_right hq (anchor k)⟩
  exact hR sites rate anchor anchor top box base {0} corners
    (fun z => frontierCorners_inside anchor hb₀ (base z))
    (fullBox_jumpTailGood_gap_of_witness p hB hb₁ transverse offAxis L K M
      h κ hκ.le hsmall anchor top rate w) O

end LorentzMirror.Moments
