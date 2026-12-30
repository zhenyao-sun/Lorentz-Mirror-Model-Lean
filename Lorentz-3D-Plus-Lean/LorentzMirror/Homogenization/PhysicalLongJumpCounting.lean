import LorentzMirror.Moments.FullBoxCoreReport
import LorentzMirror.Homogenization.RootedCurrentSamplingBudget

open MeasureTheory LorentzMirror.Retention
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume

/-- A compressed physical route cannot visit more distinct darts
than the elementary labels in the box of its actual site diameter.
This converts the available per-jump moments to route-load moments. -/
theorem physicalJump_length_le_diameter {d : ℕ} (V : CutVolume d)
    (ω : Environment d) (core : Finset (Site d)) (e : V.Jump ω core) :
    (V.alternating ω core).length e ≤
      (2 * V.jumpSiteDiameter ω core e + 1)^d * (Fintype.card (Port d) * 2) := by
  let length := (V.alternating ω core).length e
  let D := V.jumpSiteDiameter ω core e
  let first : Fin length := ⟨0,(V.alternating ω core).length_pos e⟩
  let site (i : Fin length) := V.dartSite (V.route ω core e i)
  have hdiam (j k : Fin length) (a : Fin d) :
      (site k a - site j a).toNat ≤ D := Finset.le_sup
    (f := fun t : Fin length × Fin length × Fin d => (site t.2.1 t.2.2 - site t.1 t.2.2).toNat)
    (Finset.mem_univ (j,k,a))
  have hup (j k : Fin length) (a : Fin d) : site k a - site j a ≤ (D : ℤ) := by
    have h := hdiam j k a
    exact Int.toNat_le.mp h
  let localCoord (i : Fin length) (a : Fin d) : Fin (2*D+1) :=
    ⟨(site i a - site first a + (D : ℤ)).toNat,by
      have hi := hup first i a
      omega⟩
  let label (i : Fin length) := V.dartLabel (V.route ω core e i)
  let code (i : Fin length) := (localCoord i, (label i).1.2, (label i).2)
  have hinj : Function.Injective code := by
    intro i j h
    have hs : site i = site j := by
      funext a
      have h' := congrArg (fun v => (v.1 a).val) h
      change (site i a - site first a + (D : ℤ)).toNat =
        (site j a - site first a + (D : ℤ)).toNat at h'
      have hi := hup i first a
      have hj := hup j first a
      omega
    have hlabel : label i = label j := by
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          have he (k : Fin length) : ((label k).1.1 : Site d) = site k := by
            dsimp only [label,site]
            cases V.route ω core e k <;> rfl
          exact (he i).trans (hs.trans (he j).symm)
        · exact congrArg (fun v => v.2.1) h
      · exact congrArg (fun v => v.2.2) h
    apply V.route_injective ω core e
    simpa only [label,sampleDartLabel_dartLabel] using congrArg V.sampleDartLabel hlabel
  have h := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] using h

/-- The number of elementary darts whose physical route reaches a
given radius is bounded by the available high diameter moment over
original directed jumps. -/
theorem physicalLongJump_dart_count_le {d : ℕ} (V : CutVolume d)
    (ω : Environment d) (core : Finset (Site d)) {R : ℕ} (hR : 0 < R) (r : ℕ) :
    (↑(Finset.univ.filter (fun a : V.Dart => V.LongJumpThrough ω core a (R : ℝ))).card : ℝ) *
        (R : ℝ)^r ≤
      (2 : ℝ)^d * (Fintype.card (Port d) * 2) *
        ∑ e : V.Jump ω core, ((V.jumpSiteDiameter ω core e + 1 : ℕ) : ℝ)^(d+r) := by
  let E := Finset.univ.filter (fun e : V.Jump ω core => R ≤ V.jumpSiteDiameter ω core e)
  let D := Finset.univ.filter (fun a : V.Dart => V.LongJumpThrough ω core a (R : ℝ))
  let length (e : V.Jump ω core) := (V.alternating ω core).length e
  let S := E.sigma (fun e => (Finset.univ : Finset (Fin (length e))))
  let f (p : Σ e : V.Jump ω core, Fin (length e)) := V.route ω core p.1 p.2
  have hsub : D ⊆ S.image f := by
    intro a ha
    obtain ⟨e,i,he,j,k,axis,h⟩ := (Finset.mem_filter.mp ha).2
    have hdiam : R ≤ V.jumpSiteDiameter ω core e := by
      calc
        R ≤ (V.dartSite (V.route ω core e k) axis - V.dartSite (V.route ω core e j) axis).toNat := by
          have h' : (R : ℤ) ≤ V.dartSite (V.route ω core e k) axis -
              V.dartSite (V.route ω core e j) axis := by exact_mod_cast h
          omega
        _ ≤ _ := Finset.le_sup
          (f := fun t : Fin (length e) × Fin (length e) × Fin d =>
            (V.dartSite (V.route ω core e t.2.1) t.2.2 -
              V.dartSite (V.route ω core e t.1) t.2.2).toNat)
          (Finset.mem_univ (j,k,axis))
    exact Finset.mem_image.mpr ⟨⟨e,i⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e,hdiam⟩,Finset.mem_univ i⟩,he⟩
  have hcard : D.card ≤ ∑ e ∈ E, length e := by
    calc
      _ ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = _ := by simp [S,Finset.card_sigma]
  calc
    _ ≤ (∑ e ∈ E, (length e : ℝ)) * (R : ℝ)^r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ ≤ ∑ e ∈ E, ((2 : ℝ)^d * (Fintype.card (Port d) * 2)) *
        ((V.jumpSiteDiameter ω core e + 1 : ℕ) : ℝ)^(d+r) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e he
      let diam := V.jumpSiteDiameter ω core e
      have hl := physicalJump_length_le_diameter V ω core e
      change length e ≤ (2*diam+1)^d * (Fintype.card (Port d)*2) at hl
      have hp : (2*(diam : ℝ)+1)^d ≤ (2*((diam : ℝ)+1))^d := by
        apply pow_le_pow_left₀ (by positivity) _ _
        linarith
      have hr' : (R : ℝ)^r ≤ ((diam : ℝ)+1)^r := by
        apply pow_le_pow_left₀ (by positivity) _ _
        have hd : (R : ℝ) ≤ (diam : ℝ) := by exact_mod_cast (Finset.mem_filter.mp he).2
        linarith
      have hlen : (length e : ℝ) ≤ (2*(diam : ℝ)+1)^d * (Fintype.card (Port d)*2) := by
        exact_mod_cast hl
      rw [Nat.cast_add,Nat.cast_one,pow_add]
      calc
        _ ≤ ((2*(diam : ℝ)+1)^d * (Fintype.card (Port d)*2)) * ((diam : ℝ)+1)^r :=
          mul_le_mul hlen hr' (by positivity) (by positivity)
        _ ≤ ((2*((diam : ℝ)+1))^d * (Fintype.card (Port d)*2)) * ((diam : ℝ)+1)^r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => by positivity)

/-- The complementary orientation accounts for the half of the
original directed jumps omitted by a physical orientation. -/
def complementPhysicalOrientation {d : ℕ} {V : CutVolume d}
    {ω : Environment d} {core : Finset (Site d)} (O : V.Orientation ω core) :
    V.Orientation ω core where
  forward e := ! O.forward e
  reverse_forward e := by rw [O.reverse_forward]

theorem sum_originalJumps_eq_orientations {d : ℕ} {V : CutVolume d}
    {ω : Environment d} {core : Finset (Site d)} (O : V.Orientation ω core)
    (f : V.Jump ω core → ℝ) :
    (∑ e : V.Jump ω core, f e) = (∑ e : V.Arrow ω core O, f e.val) +
      ∑ e : V.Arrow ω core (complementPhysicalOrientation O), f e.val := by
  symm
  let q (e : V.Jump ω core) := O.forward e = true
  have h (e : V.Jump ω core) : (complementPhysicalOrientation O).forward e = true ↔ ¬ q e := by
    simp [complementPhysicalOrientation,q]
  let eqv : V.Arrow ω core (complementPhysicalOrientation O) ≃ {e // ¬ q e} :=
    Equiv.subtypeEquivRight h
  have hsum : (∑ e : V.Arrow ω core (complementPhysicalOrientation O), f e.val) =
      ∑ e : {e // ¬ q e}, f e.val :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  rw [hsum]
  have hu : @Finset.univ {x // q x} (V.instFintypeArrow ω core O) =
      @Finset.univ {x // q x} (Subtype.fintype q) := by
    ext x
    simp
  change (∑ e ∈ @Finset.univ {x // q x} (V.instFintypeArrow ω core O), f e.val) + _ = _
  rw [hu]
  exact Fintype.sum_subtype_add_sum_subtype q f

/-- Existing original-law jump powers bound the actual count of
long-route elementary darts. This uses the physical witness input
already used for the signed full-box moments. -/
theorem physicalFullBox_longJump_count_of_witness {d B b : ℕ} [NeZero B]
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (anchor : Site d) (top : ℕ) (rate : I) (R : ℕ), 0 < R →
      FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      let base := sampledCellBase sites anchor B L K M h true
      let corners z := frontierCorners anchor B b top (base z)
      let vol z := sampleVolume sites z.2
      let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
      let core z := (vol z).retainedCore (env z) (sampleMark z.1) (corners z)
        (frontierCorners_inside anchor (show 0 < b by
          have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d)); omega) (base z))
      (∫ z, (↑(Finset.univ.filter (fun a : (vol z).Dart =>
        (vol z).LongJumpThrough (env z) (core z) a (R : ℝ))).card : ℝ)
        ∂markedFiniteLaw sites p rate) * (R : ℝ)^r ≤ C * sites.card := by
  obtain ⟨J,hJ⟩ := markedFiniteLaw_fullBox_jumpMoment_of_uncut_witness p hp hB hb hd
    transverse offAxis L K M N hbudget h c κ hc hκ hsmall hcost (d+r)
  let factor : ℝ := (2 : ℝ)^d * (Fintype.card (Port d) * 2)
  refine ⟨factor * (2 * max J 0), by dsimp [factor]; positivity, ?_⟩
  intro anchor top rate R hR hw sites base corners vol env core
  let μ := markedFiniteLaw sites p rate
  letI : IsFiniteMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  let weight (z : MarkedSample sites × CutSample sites) (e : (vol z).Jump (env z) (core z)) :=
    (((vol z).jumpSiteDiameter (env z) (core z) e + 1 : ℕ) : ℝ)^(d+r)
  let O (z : MarkedSample sites × CutSample sites) :=
    (vol z).orientationFromSigns (env z) (core z)
      ((vol z).pathSignsOfHalfSigns (env z) ((vol z).markedProfileReferenceSigns z.1))
  let P (z : MarkedSample sites × CutSample sites) :=
    ∑ e : (vol z).Arrow (env z) (core z) (O z), weight z e.val
  let Q (z : MarkedSample sites × CutSample sites) :=
    ∑ e : (vol z).Arrow (env z) (core z) (complementPhysicalOrientation (O z)), weight z e.val
  let count (z : MarkedSample sites × CutSample sites) := (↑(Finset.univ.filter
    (fun a : (vol z).Dart => (vol z).LongJumpThrough (env z) (core z) a (R : ℝ))).card : ℝ)
  have hp' : Integrable P μ := (SimpleFunc.ofFinite P).integrable_of_isFiniteMeasure
  have hq : Integrable Q μ := (SimpleFunc.ofFinite Q).integrable_of_isFiniteMeasure
  have hc' : Integrable count μ := (SimpleFunc.ofFinite count).integrable_of_isFiniteMeasure
  have hP : (∫ z, P z ∂μ) ≤ max J 0 * sites.card :=
    (hJ anchor top rate hw O).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hQ : (∫ z, Q z ∂μ) ≤ max J 0 * sites.card :=
    (hJ anchor top rate hw (fun z => complementPhysicalOrientation (O z))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  change (∫ z, count z ∂μ) * (R : ℝ)^r ≤ _
  rw [← integral_mul_const]
  calc
    _ ≤ ∫ z, factor * (P z + Q z) ∂μ := by
      apply integral_mono (hc'.mul_const _) ((hp'.add hq).const_mul _)
      intro z
      have hb' := physicalLongJump_dart_count_le (vol z) (env z) (core z) hR r
      rw [sum_originalJumps_eq_orientations (O z)] at hb'
      exact hb'
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hp' hq]
      rw [mul_assoc factor]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [factor]; positivity)
      linarith

/-- A uniform ambient cell with a fixed offset samples a long-route
event at the expected spatial cost of one elementary cell volume. -/
theorem fixedOffset_longJumpThrough_average_le {d B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (V : CutVolume d) (hV : V.sites = cube d (B*m))
    (ω : Environment d) (core : Finset (Site d)) (a : State d) (R : ℕ) :
    ((∑ c : AmbientCell d m,
      if ∃ hx : ambientCellCorner B c + a.1 ∈ V.sites,
        V.LongJumpThrough ω core (.inl (⟨ambientCellCorner B c + a.1,hx⟩,a.2)) R
      then (1 : ℝ) else 0) / Fintype.card (AmbientCell d m)) ≤
      (B : ℝ)^d * ((↑(Finset.univ.filter (fun q : V.Dart =>
        V.LongJumpThrough ω core q (R : ℝ))).card : ℝ) / V.sites.card) := by
  let cost (x : Site d) : ℝ := if ∃ hx : x ∈ V.sites,
    V.LongJumpThrough ω core (.inl (⟨x,hx⟩,a.2)) R then 1 else 0
  have hcost (x : Site d) : 0 ≤ cost x := by unfold cost; split <;> norm_num
  have h := ambientCell_fixedOffset_cost_le hB hm a.1 cost hcost
  change (∑ c : AmbientCell d m, cost (ambientCellCorner B c + a.1)) / _ ≤ _
  have hs (x : Site d) : (if x ∈ cube d (B*m) then cost x else 0) = cost x := by
    split
    · rfl
    · unfold cost
      rw [ite_eq_right]
      rintro ⟨hx,_⟩
      exact ‹x ∉ cube d (B*m)› (hV ▸ hx)
  simp_rw [hs] at h
  refine h.trans ?_
  have hD : (∑ x ∈ cube d (B*m), cost x) ≤
      (↑(Finset.univ.filter (fun q : V.Dart => V.LongJumpThrough ω core q (R : ℝ))).card : ℝ) := by
    let T := (cube d (B*m)).filter fun x => ∃ hx : x ∈ V.sites,
      V.LongJumpThrough ω core (.inl (⟨x,hx⟩,a.2)) R
    have hT : (∑ x ∈ cube d (B*m), cost x) = T.card := by
      unfold cost T
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    let send (x : T) : V.Dart :=
      .inl (⟨x.val,hV.symm ▸ (Finset.mem_filter.mp x.property).1⟩,a.2)
    have he (x : T) : send x ∈ Finset.univ.filter (fun q : V.Dart =>
        V.LongJumpThrough ω core q (R : ℝ)) := by
      obtain ⟨hx,hl⟩ := (Finset.mem_filter.mp x.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
    have hi : Function.Injective (fun x : T => (⟨send x,he x⟩ :
      ↥(Finset.univ.filter (fun q : V.Dart => V.LongJumpThrough ω core q (R : ℝ))))) := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg V.dartSite (Subtype.ext_iff.mp hxy)
    rw [hT]
    exact_mod_cast (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hi :
      T.card ≤ (Finset.univ.filter (fun q : V.Dart => V.LongJumpThrough ω core q (R : ℝ))).card)
  rw [← hV]
  apply mul_le_mul_of_nonneg_left
  · exact div_le_div_of_nonneg_right (by simpa only [← hV] using hD) (by positivity)
  · positivity

end LorentzMirror.Homogenization
