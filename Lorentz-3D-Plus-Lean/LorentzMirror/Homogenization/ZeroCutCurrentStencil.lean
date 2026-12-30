import LorentzMirror.Homogenization.ZeroCutReturn
import LorentzMirror.Homogenization.ZeroCutJointSigns
import LorentzMirror.Homogenization.RootedCurrentDivergenceLimit

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B]

/-- Port star on the actual uncut retained network. The inactive circuits
are excluded even when their sites belong to the retained core. -/
noncomputable def zeroCurrentPorts (ω : Environment d) (K : Set (Site d)) (x : Site d) :
    Finset (Port d) :=
  Finset.univ.filter fun p => x ∈ K ∧ Nonreturning ω (x,p)

/-- The actual first return at rate zero, expressed by named half-ports. -/
noncomputable def zeroCurrentEndpoint (ω : Environment d) (K : Set (Site d)) (a : State d) :
    Option (PhysicalDart d) :=
  (namedReturn ω (fun _ => false) K (.inl a)).map Prod.snd

noncomputable def zeroCurrentOperator (ω : Environment d) (K : Set (Site d))
    (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ p ∈ zeroCurrentPorts ω K x,
    ((zeroCurrentEndpoint ω K (x,p)).map
      (fun y => u x - rootedGroundedPotential u y)).getD 0

noncomputable def zeroCurrentForce (ω : Environment d) (K : Set (Site d))
    (sign : State d → Bool) (i : Fin d) (x : Site d) : ℝ :=
  ∑ p ∈ zeroCurrentPorts ω K x,
    ((zeroCurrentEndpoint ω K (x,p)).map (fun y =>
      let displacement := (rootedDartPosition y) i - (realSite x) i
      if sign (x,p) then displacement else -displacement)).getD 0

noncomputable def zeroPolynomialPotential (ω : Environment d) (K : Set (Site d))
    (sign : State d → Bool) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (x : Site d) : ℝ :=
  ∑ k ∈ Finset.range N, coeff k *
    (((zeroCurrentOperator ω K)^[k] (zeroCurrentForce ω K sign i)) x)

noncomputable def zeroPolynomialCurrent (ω : Environment d) (K : Set (Site d))
    (sign : State d → Bool) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) : ℝ :=
  if a.2 ∈ zeroCurrentPorts ω K a.1 then
    ((zeroCurrentEndpoint ω K a).map (fun y =>
      rootedGroundedPotential (zeroPolynomialPotential ω K sign i N coeff) y -
        zeroPolynomialPotential ω K sign i N coeff a.1)).getD 0
  else 0

/-- Sites inspected by a polynomial of a prescribed degree. The
star at every visited site is observed, including the initial site. -/
noncomputable def zeroStencilSites (ω : Environment d) (K : Set (Site d)) :
    ℕ → Site d → Finset (Site d)
  | 0, x => {x}
  | k+1, x =>
    insert x (zeroStencilSites ω K k x ∪ (zeroCurrentPorts ω K x).biUnion fun p =>
      ((zeroCurrentEndpoint ω K (x,p)).map
        (zeroStencilSites ω K k ∘ physicalDartSite)).getD ∅)

/-- The signs used by the stencil are exactly the active incidences
at its finitely many sites. -/
noncomputable def zeroStencilPorts (ω : Environment d) (K : Set (Site d))
    (k : ℕ) (x : Site d) : Finset (State d) :=
  (zeroStencilSites ω K k x).biUnion fun y =>
    (zeroCurrentPorts ω K y).image fun p => (y,p)

theorem zeroStencilSites_self (ω : Environment d) (K : Set (Site d)) (k : ℕ) (x : Site d) :
    x ∈ zeroStencilSites ω K k x := by
  cases k <;> simp [zeroStencilSites]

theorem zeroStencilSites_le (ω : Environment d) (K : Set (Site d)) {k l : ℕ}
    (h : k ≤ l) (x : Site d) : zeroStencilSites ω K k x ⊆ zeroStencilSites ω K l x := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    exact ih.trans (by
      intro y hy
      simp only [zeroStencilSites, Finset.mem_insert,Finset.mem_union]
      exact Or.inr (Or.inl hy))

theorem zeroStencilSites_child (ω : Environment d) (K : Set (Site d)) (k : ℕ)
    (x : Site d) {p : Port d} (hp : p ∈ zeroCurrentPorts ω K x) {q : PhysicalDart d}
    (hq : zeroCurrentEndpoint ω K (x,p) = some q) :
    zeroStencilSites ω K k (physicalDartSite q) ⊆ zeroStencilSites ω K (k+1) x := by
  intro y hy
  simp only [zeroStencilSites,Finset.mem_insert,Finset.mem_union,Finset.mem_biUnion]
  exact Or.inr (Or.inr ⟨p,hp,by simpa [hq] using hy⟩)

theorem zeroStencilPorts_mem (ω : Environment d) (K : Set (Site d))
    {k : ℕ} {x y : Site d} {p : Port d}
    (hy : y ∈ zeroStencilSites ω K k x) (hp : p ∈ zeroCurrentPorts ω K y) :
    (y,p) ∈ zeroStencilPorts ω K k x :=
  Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩

theorem zeroStencilPorts_mono (ω : Environment d) (K : Set (Site d))
    {k l : ℕ} {x y : Site d} (h : zeroStencilSites ω K k x ⊆ zeroStencilSites ω K l y) :
    zeroStencilPorts ω K k x ⊆ zeroStencilPorts ω K l y := by
  intro q hq
  obtain ⟨z,hz,hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨z,h hz,hq⟩

/-- Evaluation of the finite named polynomial needs the graph and
orientation only on the uncut stencil at the chosen site. -/
theorem finiteZeroPolynomialPotential_eq
    (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (K : Set (Site d)) (sign : State d → Bool) (x : Site d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ)
    (hports : ∀ y ∈ zeroStencilSites ω K N x, finiteCurrentPorts V ω s core y = zeroCurrentPorts ω K y)
    (hend : ∀ a ∈ zeroStencilPorts ω K N x,
      finiteCurrentEndpoint V ω core (.inl a) = zeroCurrentEndpoint ω K a)
    (hsign : ∀ a ∈ zeroStencilPorts ω K N x,
      (V.exposureBoxOrientation ω s).outward a ↔ sign a = true) :
    finiteNamedPolynomialPotential V ω s core i N coeff x =
      zeroPolynomialPotential ω K sign i N coeff x := by
  let A := finiteNamedGroundedOperator V ω s core
  let F := finiteNamedCoordinateForce V ω s core i
  let A₀ := zeroCurrentOperator ω K
  let F₀ := zeroCurrentForce ω K sign i
  have hIter (k : ℕ) (y : Site d)
      (hsub : zeroStencilSites ω K k y ⊆ zeroStencilSites ω K N x) :
      ((A^[k]) F) y = ((A₀^[k]) F₀) y := by
    induction k generalizing y with
    | zero =>
      have hy := hsub (zeroStencilSites_self ω K 0 y)
      have hsite := hports y hy
      change F y = F₀ y
      unfold F F₀ finiteNamedCoordinateForce zeroCurrentForce
      rw [hsite]
      apply Finset.sum_congr rfl
      intro p hp
      have hmem := zeroStencilPorts_mem ω K hy hp
      rw [hend _ hmem]
      simp only [hsign _ hmem]
    | succ k ih =>
      have hy := hsub (zeroStencilSites_self ω K (k+1) y)
      have hsite := hports y hy
      simp only [Function.iterate_succ_apply']
      change (∑ p ∈ finiteCurrentPorts V ω s core y, _) = ∑ p ∈ zeroCurrentPorts ω K y, _
      rw [hsite]
      apply Finset.sum_congr rfl
      intro p hp
      have hmem := zeroStencilPorts_mem ω K hy hp
      rw [hend _ hmem]
      cases hq : zeroCurrentEndpoint ω K (y,p) with
      | none => rfl
      | some q =>
        have hhere := ih y ((zeroStencilSites_le ω K (Nat.le_succ k) y).trans hsub)
        have hthere := ih (physicalDartSite q) ((zeroStencilSites_child ω K k y hp hq).trans hsub)
        change (((some q : Option (PhysicalDart d)).map (fun t =>
          ((A^[k]) F) y - rootedGroundedPotential ((A^[k]) F) t)).getD 0) =
          ((some q : Option (PhysicalDart d)).map (fun t =>
          ((A₀^[k]) F₀) y - rootedGroundedPotential ((A₀^[k]) F₀) t)).getD 0
        cases q with
        | inl a => simpa only [Option.map_some,Option.getD_some,Sum.elim_inl,Sum.elim_inr,rootedGroundedPotential,physicalDartSite] using
            congrArg₂ (· - ·) hhere hthere
        | inr a => simpa only [Option.map_some,Option.getD_some,Sum.elim_inl,Sum.elim_inr,rootedGroundedPotential] using
            congrArg (· - (0 : ℝ)) hhere
  unfold finiteNamedPolynomialPotential zeroPolynomialPotential
  exact Finset.sum_congr rfl fun k hk => congrArg (coeff k * ·)
    (hIter k x (zeroStencilSites_le ω K (Finset.mem_range.mp hk).le x))

private theorem currentReadout_eq (a : State d) (endₙ end₀ : Option (PhysicalDart d))
    (u v : Site d → ℝ) (he : endₙ = end₀) (hx : u a.1 = v a.1)
    (hy : ∀ q ∈ end₀, u (physicalDartSite q) = v (physicalDartSite q)) :
    (endₙ.map (fun y => rootedGroundedPotential u y - rootedGroundedPotential u (.inl a))).getD 0 =
      (end₀.map (fun y => rootedGroundedPotential v y - v a.1)).getD 0 := by
  subst endₙ
  cases end₀ with
  | none => rfl
  | some q =>
    have hq := hy q (by simp)
    cases q with
    | inl p => exact congrArg₂ (· - ·) hq hx
    | inr p => exact congrArg (fun y => 0 - y) hx

/-- Evaluating the physical outward current needs one more layer
than evaluating the polynomial potential at the departure. -/
theorem finiteZeroPolynomialCurrent_eq
    (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
    (K : Set (Site d)) (sign : State d → Bool) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ)
    (hports : ∀ y ∈ zeroStencilSites ω K (N+1) a.1,
      finiteCurrentPorts V ω s core y = zeroCurrentPorts ω K y)
    (hend : ∀ q ∈ zeroStencilPorts ω K (N+1) a.1,
      finiteCurrentEndpoint V ω core (.inl q) = zeroCurrentEndpoint ω K q)
    (hsign : ∀ q ∈ zeroStencilPorts ω K (N+1) a.1,
      (V.exposureBoxOrientation ω s).outward q ↔ sign q = true) :
    (if a.2 ∈ finiteCurrentPorts V ω s core a.1 then
      (finiteNamedPolynomialCurrent V ω s core i N coeff (.inl a)).getD 0 else 0) =
        zeroPolynomialCurrent ω K sign a i N coeff := by
  let u := finiteNamedPolynomialPotential V ω s core i N coeff
  let v := zeroPolynomialPotential ω K sign i N coeff
  let en := finiteCurrentEndpoint V ω core (.inl a)
  let ez := zeroCurrentEndpoint ω K a
  have hsite := zeroStencilSites_self ω K (N+1) a.1
  change (if a.2 ∈ finiteCurrentPorts V ω s core a.1 then
      (en.map (fun y => rootedGroundedPotential u y - rootedGroundedPotential u (.inl a))).getD 0
      else 0) = (if a.2 ∈ zeroCurrentPorts ω K a.1 then
      (ez.map (fun y => rootedGroundedPotential v y - v a.1)).getD 0 else 0)
  rw [hports _ hsite]
  split
  · rename_i ha
    have hp (y : Site d) (hy : zeroStencilSites ω K N y ⊆ zeroStencilSites ω K (N+1) a.1) :
        u y = v y :=
      finiteZeroPolynomialPotential_eq V ω s core K sign y i N coeff
        (fun x hx => hports x (hy hx))
        (fun q hq => hend q (zeroStencilPorts_mono ω K hy hq))
        (fun q hq => hsign q (zeroStencilPorts_mono ω K hy hq))
    refine currentReadout_eq a en ez u v
      (hend _ (zeroStencilPorts_mem ω K hsite ha))
      (hp a.1 (zeroStencilSites_le ω K (Nat.le_succ N) a.1)) ?_
    intro q hq
    exact hp _ (zeroStencilSites_child ω K N a.1 ha (by simpa [ez] using hq))
  · rfl

theorem zeroPolynomialPotential_congr_sign
    (ω : Environment d) (K : Set (Site d)) (s t : State d → Bool)
    (x : Site d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (h : ∀ a ∈ zeroStencilPorts ω K N x, s a = t a) :
    zeroPolynomialPotential ω K s i N coeff x = zeroPolynomialPotential ω K t i N coeff x := by
  let A := zeroCurrentOperator ω K
  let F := zeroCurrentForce ω K s i
  let G := zeroCurrentForce ω K t i
  have hIter (k : ℕ) (y : Site d)
      (hsub : zeroStencilSites ω K k y ⊆ zeroStencilSites ω K N x) :
      ((A^[k]) F) y = ((A^[k]) G) y := by
    induction k generalizing y with
    | zero =>
      change F y = G y
      unfold F G zeroCurrentForce
      apply Finset.sum_congr rfl
      intro p hp
      rw [h _ (zeroStencilPorts_mem ω K (hsub (zeroStencilSites_self ω K 0 y)) hp)]
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      change (∑ p ∈ zeroCurrentPorts ω K y,
        ((zeroCurrentEndpoint ω K (y,p)).map
          (fun q => ((A^[k]) F) y - rootedGroundedPotential ((A^[k]) F) q)).getD 0) =
        ∑ p ∈ zeroCurrentPorts ω K y,
          ((zeroCurrentEndpoint ω K (y,p)).map
            (fun q => ((A^[k]) G) y - rootedGroundedPotential ((A^[k]) G) q)).getD 0
      apply Finset.sum_congr rfl
      intro p hp
      cases hq : zeroCurrentEndpoint ω K (y,p) with
      | none => rfl
      | some q =>
        have hx := ih y ((zeroStencilSites_le ω K (Nat.le_succ k) y).trans hsub)
        have hz := ih (physicalDartSite q) ((zeroStencilSites_child ω K k y hp hq).trans hsub)
        cases q with
        | inl p => simpa only [Option.map_some,Option.getD_some,Sum.elim_inl,Sum.elim_inr,rootedGroundedPotential,physicalDartSite] using
            congrArg₂ (· - ·) hx hz
        | inr p => simpa only [Option.map_some,Option.getD_some,Sum.elim_inl,Sum.elim_inr,rootedGroundedPotential] using
            congrArg (· - (0 : ℝ)) hx
  unfold zeroPolynomialPotential
  exact Finset.sum_congr rfl fun k hk => congrArg (coeff k * ·)
    (hIter k x (zeroStencilSites_le ω K (Finset.mem_range.mp hk).le x))

theorem zeroPolynomialCurrent_congr_sign
    (ω : Environment d) (K : Set (Site d)) (s t : State d → Bool)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (h : ∀ q ∈ zeroStencilPorts ω K (N+1) a.1, s q = t q) :
    zeroPolynomialCurrent ω K s a i N coeff = zeroPolynomialCurrent ω K t a i N coeff := by
  let u := zeroPolynomialPotential ω K s i N coeff
  let v := zeroPolynomialPotential ω K t i N coeff
  let e := zeroCurrentEndpoint ω K a
  change (if a.2 ∈ zeroCurrentPorts ω K a.1 then
      (e.map (fun y => rootedGroundedPotential u y - rootedGroundedPotential u (.inl a))).getD 0
      else 0) = (if a.2 ∈ zeroCurrentPorts ω K a.1 then
      (e.map (fun y => rootedGroundedPotential v y - v a.1)).getD 0 else 0)
  split
  · rename_i ha
    have hp (y : Site d) (hy : zeroStencilSites ω K N y ⊆ zeroStencilSites ω K (N+1) a.1) :
        u y = v y :=
      zeroPolynomialPotential_congr_sign ω K s t y i N coeff fun q hq =>
        h q (zeroStencilPorts_mono ω K hy hq)
    refine currentReadout_eq a e e u v rfl
      (hp a.1 (zeroStencilSites_le ω K (Nat.le_succ N) a.1)) ?_
    intro q hq
    exact hp _ (zeroStencilSites_child ω K N a.1 ha (by simpa [e] using hq))
  · rfl

/-- First-return geometry stabilizes on every actual zero-cut port star,
along any exhaustion with cuts vanishing locally. -/
theorem zeroCut_portGeometry_eventually
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (hfirst : ∀ a, Nonreturning ω a → ∃ m,
      (stateAt ω a (m+1)).1 ∈ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits ∧
      ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ zeroCutMarkedGridCore (B := B)
        lineCap trailCap incompleteCap expansion mark ω digits)
    (x : Site d) :
    let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let Kₙ := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
        (cuts n) n
      (∀ s : V.PathSigns ω, finiteCurrentPorts V ω s Kₙ x = zeroCurrentPorts ω K x) ∧
      ∀ p ∈ zeroCurrentPorts ω K x,
        finiteCurrentEndpoint V ω Kₙ (.inl (x,p)) = zeroCurrentEndpoint ω K (x,p) := by
  intro K
  let V n := CutVolume.mk (digitRootBox B digits n) (cuts n)
  let Kₙ n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
    (cuts n) n
  have hK := zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion
    mark ω hb digits cuts hex hcuts x
  have hact (p : Port d) := eventually_boxActivity_iff_nonreturning ω (x,p)
    (digitRootBox B digits) cuts hex hcuts
  have hEnd (p : {p // p ∈ zeroCurrentPorts ω K x}) :
      ∀ᶠ n in atTop, finiteCurrentEndpoint (V n) ω (Kₙ n) (.inl (x,p.val)) =
        zeroCurrentEndpoint ω K (x,p.val) := by
    obtain ⟨m,hh,ha⟩ := hfirst (x,p.val) (Finset.mem_filter.mp p.property).2.2
    have he := zeroCutNamedReturn_eventually_eq hb lineCap trailCap incompleteCap expansion
      mark ω digits cuts hex hcuts (x,p.val) m ha hh
    have hz := namedReturn_of_frozen_firstHit ω (fun _ => false) K (x,p.val) m
      (fun _ _ => rfl) ha hh
    exact he.mono fun n hn => congrArg (Option.map Prod.snd) (hn.trans hz.symm)
  filter_upwards [hK,hex x,eventually_all.mpr hact,eventually_all.mpr hEnd] with n hk hx ha he
  refine ⟨fun s => ?_,fun p hp => he ⟨p,hp⟩⟩
  ext p
  simp only [finiteCurrentPorts,zeroCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and]
  change (x ∈ Kₙ n ∧ x ∈ (V n).sites ∧ Active ω
    (keptBonds (V n).sites (V n).cuts) (x,p)) ↔ x ∈ K ∧ Nonreturning ω (x,p)
  simp only [show x ∈ (V n).sites from hx, true_and]
  exact and_congr (show x ∈ Kₙ n ↔ x ∈ K from hk) (ha p)

end LorentzMirror.Homogenization
