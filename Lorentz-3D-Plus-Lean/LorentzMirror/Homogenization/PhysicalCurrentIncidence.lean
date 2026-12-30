import LorentzMirror.Homogenization.RootedPhysicalCurrentLimit
import LorentzMirror.Homogenization.CurrentReversal
import LorentzMirror.Moments.HeatHighMoment

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

noncomputable section

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
  (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O
local notation "J" => V.Jump ω K

private def jumpName (e : J) : PhysicalDart d := finiteDartName V e.val.val

private theorem jumpName_injective : Function.Injective (jumpName V ω K) := by
  intro e f h
  apply Subtype.ext
  apply Subtype.ext
  exact finiteDartName_injective V h

private theorem activeTail_inl_iff_jumpName (e : J) (x : V.Interior ω K) :
    V.activeTail ω K e = .inl x ↔ ∃ p, jumpName V ω K e = .inl (x.val.val,p) := by
  cases he : e.val.val with
  | inr q =>
    have ht := (V.activeTail_eq_inr_iff ω K e q).mpr (V.terminalJump_unique ω K q e he)
    simp [ht,jumpName,he,finiteDartName]
  | inl q =>
    have ht : V.tail ω K e = .inl q.1 := by simp [CutVolume.tail,CutVolume.endpoint,he]
    let y : V.Interior ω K := ⟨q.1,⟨e,ht⟩⟩
    have ht' : V.activeTail ω K e = .inl y := by
      unfold CutVolume.activeTail
      split
      · rename_i u hu
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hu.symm.trans ht)))
      · rename_i t hu
        exact (Sum.inr_ne_inl (hu.symm.trans ht)).elim
    rw [ht']
    simp only [jumpName,he,finiteDartName,Sum.map_inl,CutVolume.PortAt.state,
      Sum.inl.injEq,Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨q.2,congrArg (fun u : V.Interior ω K => u.val.val) h,rfl⟩
    · rintro ⟨p,h,_⟩
      exact Subtype.ext (Subtype.ext h)

private theorem activeTail_groundedPotential (u : Site d → ℝ) (e : J) :
    rootedGroundedPotential u (jumpName V ω K e) =
      DirectedNetwork.zeroExtend (fun x : V.Interior ω K => u x.val.val) (V.activeTail ω K e) := by
  cases h : V.activeTail ω K e with
  | inl x =>
    obtain ⟨p,hp⟩ := (activeTail_inl_iff_jumpName V ω K e x).mp h
    rw [hp]
    rfl
  | inr t =>
    have he := (V.activeTail_eq_inr_iff ω K e t).mp h
    subst e
    rfl

private theorem activeTail_coordinate (i : Fin d) (e : J) :
    (rootedDartPosition (jumpName V ω K e)) i = V.coordinate ω K i (V.activeTail ω K e) := by
  cases h : V.activeTail ω K e with
  | inl x =>
    obtain ⟨p,hp⟩ := (activeTail_inl_iff_jumpName V ω K e x).mp h
    rw [hp]
    rfl
  | inr t =>
    have he := (V.activeTail_eq_inr_iff ω K e t).mp h
    subst e
    change bondMidpoint t.val.state i = ((V.endpointTwice (.inr t) i : ℤ) : ℝ) / 2
    rw [bondMidpoint_terminal]
    simp [CutVolume.terminalPosition, CutVolume.endpointTwice, realSite, div_eq_mul_inv, mul_comm]

/-- The finite physical displacement uses exactly the named midpoint
coordinates of the forward and reverse jumps. -/
theorem finiteDisplacement_eq_named (O' : V.Orientation ω K) (i : Fin d)
    (e : V.Arrow ω K O') :
    V.displacement ω K O' i e =
      rootedDartPosition (finiteDartName V (V.reverseJump ω K e.val).val.val) i -
        rootedDartPosition (finiteDartName V e.val.val.val) i := by
  change V.coordinate ω K i (V.activeTail ω K (V.reverseJump ω K e.val)) -
    V.coordinate ω K i (V.activeTail ω K e.val) = _
  rw [← activeTail_coordinate V ω K i,← activeTail_coordinate V ω K i]
  rfl

private theorem finiteCurrentEndpoint_jump (e : J) :
    finiteCurrentEndpoint V ω K (jumpName V ω K e) =
      some (jumpName V ω K (V.reverseJump ω K e)) := by
  unfold finiteCurrentEndpoint jumpName
  rw [namedReturn_finiteBoxCut]
  rfl

theorem namedCurrentEndpoint_of_jump (e : J) :
    finiteCurrentEndpoint V ω K (finiteDartName V e.val.val) =
      some (finiteDartName V (V.reverseJump ω K e).val.val) :=
  finiteCurrentEndpoint_jump V ω K e

theorem finiteCurrentPorts_iff_jumpName (a : State d) :
    a.2 ∈ finiteCurrentPorts V ω s K a.1 ↔
      ∃ e : J, finiteDartName V e.val.val = .inl a := by
  constructor
  · intro h
    have ha := (Finset.mem_filter.mp h).2
    exact active_siteJump_name V ω K a ha.2.1 ha.1 ha.2.2
  · rintro ⟨e,he⟩
    obtain ⟨hc,ha⟩ := jump_name_site_facts V ω K e a he
    have hs : a.1 ∈ V.sites := by
      cases hj : e.val.val with
      | inl p =>
        have h : p.state = a := Sum.inl.inj (show (.inl p.state : PhysicalDart d) = .inl a by
          simpa [finiteDartName,hj] using he)
        rw [← h]
        exact p.1.property
      | inr t => simp [finiteDartName,hj] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hs,ha⟩

theorem jump_forward_iff_outward (e : J) (q : State d)
    (he : jumpName V ω K e = .inl q) :
    (O).forward e = true ↔ (V.exposureBoxOrientation ω s).outward q := by
  cases h : e.val.val with
  | inr t => simp [jumpName,finiteDartName,h] at he
  | inl p =>
    have hp : p.state = q := Sum.inl.inj (show (.inl p.state : PhysicalDart d) = .inl q by
      simpa [jumpName,finiteDartName,h] using he)
    subst q
    let a : ActiveHalf ω V.sites V.cuts :=
      ⟨p.state,p.1.property,(V.active_iff_retention ω p).mp (h ▸ e.val.property)⟩
    have ha : V.activeHalfDart ω a = e.val := Subtype.ext h.symm
    change s.forward (V.pathEntry ω e.val) = true ↔
      ∃ h : p.state.1 ∈ V.sites ∧ Active ω (keptBonds V.sites V.cuts) p.state,
        s.forward (V.pathEntry ω (V.activeHalfDart ω ⟨p.state,h⟩)) = true
    rw [← ha]
    exact ⟨fun hf => ⟨a.property,hf⟩,fun ⟨_,hf⟩ => hf⟩

private def incidencePort (x : V.Interior ω K) (e : {e : J // V.activeTail ω K e = .inl x}) :
    Port d :=
  Classical.choose ((activeTail_inl_iff_jumpName V ω K e.val x).mp e.property)

private theorem incidencePort_name (x : V.Interior ω K)
    (e : {e : J // V.activeTail ω K e = .inl x}) :
    jumpName V ω K e.val = .inl (x.val.val,incidencePort V ω K x e) :=
  Classical.choose_spec ((activeTail_inl_iff_jumpName V ω K e.val x).mp e.property)

/-- Each retained active site port is exactly one physical incidence.
Both half-ports of a loop remain in this equivalence. -/
private def currentIncidenceEquiv (x : V.Interior ω K) :
    {e : J // V.activeTail ω K e = .inl x} ≃
      {p : Port d // p ∈ finiteCurrentPorts V ω s K x.val.val} := by
  let name := incidencePort V ω K x
  have hn := incidencePort_name V ω K x
  have hm (e : {e : J // V.activeTail ω K e = .inl x}) :
      name e ∈ finiteCurrentPorts V ω s K x.val.val := by
    obtain ⟨hc,ha⟩ := jump_name_site_facts V ω K e.val _ (hn e)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,x.val.property,ha⟩
  refine Equiv.ofBijective (fun e => ⟨name e,hm e⟩) ⟨?_,?_⟩
  · intro a b hab
    apply Subtype.ext
    apply jumpName_injective
    have h : incidencePort V ω K x a = incidencePort V ω K x b := congrArg Subtype.val hab
    rw [hn a,hn b,h]
  · intro p
    have hp := (Finset.mem_filter.mp p.property).2
    obtain ⟨e,he⟩ := active_siteJump_name V ω K (x.val.val,p) x.val.property hp.1 hp.2.2
    let a : {e : J // V.activeTail ω K e = .inl x} :=
      ⟨e,(activeTail_inl_iff_jumpName V ω K e x).mpr ⟨p,he⟩⟩
    exact ⟨a,Subtype.ext (congrArg (Prod.snd : State d → Port d) (Sum.inl.inj ((hn a).symm.trans he)))⟩

/-- The two copies of oriented arrows are exactly the two physical
half-incidences, with the second copy read in reverse. -/
private def jumpOrientationEquiv : (V.Arrow ω K O ⊕ V.Arrow ω K O) ≃ J where
  toFun := Sum.elim Subtype.val (fun e => V.reverseJump ω K e.val)
  invFun e := if h : (O).forward e = true then .inl ⟨e,h⟩
    else .inr ⟨V.reverseJump ω K e, by
      rw [(O).reverse_forward]
      cases h' : (O).forward e <;> simp_all⟩
  left_inv e := by
    cases e with
    | inl a => simp [a.property]
    | inr a => simp [(O).reverse_forward,a.property,V.reverseJump_reverseJump]
  right_inv e := by
    dsimp only
    split
    · rfl
    · exact V.reverseJump_reverseJump ω K e

private theorem sum_currentPorts (x : V.Interior ω K) (F : Port d → ℝ) (f : J → ℝ)
    (hf : ∀ e : {e : J // V.activeTail ω K e = .inl x}, F (incidencePort V ω K x e) = f e.val) :
    (∑ p ∈ finiteCurrentPorts V ω s K x.val.val, F p) =
      (G).outFlux (fun e => f e.val) x + (G).inFlux (fun e => f (V.reverseJump ω K e.val)) x := by
  classical
  let : Fintype J := Fintype.ofFinite _
  let e := currentIncidenceEquiv V ω K s x
  let funJ (j : J) := if V.activeTail ω K j = .inl x then f j else 0
  have hEq : (∑ p ∈ finiteCurrentPorts V ω s K x.val.val, F p) = ∑ j : J, funJ j := by
    calc
      _ = ∑ p : {p // p ∈ finiteCurrentPorts V ω s K x.val.val}, F p.val :=
        (Finset.sum_coe_sort _ _).symm
      _ = ∑ j : {e : J // V.activeTail ω K e = .inl x}, F (e j).val :=
        (e.sum_comp (fun p => F p.val)).symm
      _ = ∑ j : {e : J // V.activeTail ω K e = .inl x}, f j.val :=
        Finset.sum_congr rfl (fun j _ => hf j)
      _ = ∑ j : J, funJ j := by
        calc
          _ = ∑ j ∈ Finset.univ.filter (fun j : J => V.activeTail ω K j = .inl x), f j :=
            (Finset.sum_subtype _ (by simp) _).symm
          _ = _ := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j _
            exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hEq, ← (jumpOrientationEquiv V ω K s).sum_comp funJ, Fintype.sum_sum_type]
  unfold DirectedNetwork.outFlux DirectedNetwork.inFlux
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    have h : V.activeTail ω K ((jumpOrientationEquiv V ω K s) (.inl a)) = (G).tail a := rfl
    unfold funJ
    by_cases ha : (G).tail a = .inl x
    · rw [ite_eq_left (h.trans ha), ite_eq_left ha]
      rfl
    · rw [ite_eq_right (fun hj => ha (h.symm.trans hj)), ite_eq_right ha]
  · apply Finset.sum_congr rfl
    intro a _
    have h : V.activeTail ω K ((jumpOrientationEquiv V ω K s) (.inr a)) = (G).head a := rfl
    unfold funJ
    by_cases ha : (G).head a = .inl x
    · rw [ite_eq_left (h.trans ha), ite_eq_left ha]
      rfl
    · rw [ite_eq_right (fun hj => ha (h.symm.trans hj)), ite_eq_right ha]

/-- Read a terminal-zero potential difference along an actual named
incidence in the direction from its site to its first-return endpoint. -/
noncomputable def finiteNamedIncidenceCurrent (u : Site d → ℝ) (a : State d) : ℝ :=
  ((finiteCurrentEndpoint V ω K (.inl a)).map
    (fun q => rootedGroundedPotential u q - u a.1)).getD 0

theorem finiteNamedIncidenceCurrent_of_jump (u : Site d → ℝ) (a : State d) (e : J)
    (he : finiteDartName V e.val.val = .inl a) :
    finiteNamedIncidenceCurrent V ω K u a =
      (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val))
        (V.activeTail ω K (V.reverseJump ω K e)) -
      (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val))
        (V.activeTail ω K e) := by
  have hn : jumpName V ω K e = .inl a := he
  unfold finiteNamedIncidenceCurrent
  rw [← hn,finiteCurrentEndpoint_jump,Option.map_some,Option.getD_some,
    activeTail_groundedPotential]
  have ht := activeTail_groundedPotential V ω K u e
  rw [hn] at ht
  rw [← ht]
  rfl

theorem finiteNamedIncidenceCurrent_sub (u v : Site d → ℝ) (a : State d) :
    finiteNamedIncidenceCurrent V ω K (u - v) a =
      finiteNamedIncidenceCurrent V ω K u a - finiteNamedIncidenceCurrent V ω K v a := by
  unfold finiteNamedIncidenceCurrent
  cases h : finiteCurrentEndpoint V ω K (.inl a) with
  | none => simp
  | some q => cases q <;> simp [rootedGroundedPotential,Pi.sub_apply] <;> ring

private theorem finiteNamedIncidenceCurrent_eq_jump (u : Site d → ℝ) (x : V.Interior ω K)
    (e : {e : J // V.activeTail ω K e = .inl x}) :
    finiteNamedIncidenceCurrent V ω K u (x.val.val,incidencePort V ω K x e) =
      DirectedNetwork.zeroExtend (fun x : V.Interior ω K => u x.val.val)
        (V.activeTail ω K (V.reverseJump ω K e.val)) -
      DirectedNetwork.zeroExtend (fun x : V.Interior ω K => u x.val.val)
        (V.activeTail ω K e.val) := by
  unfold finiteNamedIncidenceCurrent
  rw [← incidencePort_name V ω K x e,finiteCurrentEndpoint_jump,Option.map_some,Option.getD_some,
    activeTail_groundedPotential]
  simp [e.property]

/-- The negative sum of currents read outward over the actual
half-ports is the finite physical divergence. -/
theorem finiteNamedIncidenceCurrent_divergence (u : Site d → ℝ) (x : V.Interior ω K) :
    -(∑ p ∈ finiteCurrentPorts V ω s K x.val.val,
      finiteNamedIncidenceCurrent V ω K u (x.val.val,p)) =
    (G).grounded (fun y : V.Interior ω K => u y.val.val) x := by
  let U := DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val) (T := V.Terminal)
  let f (j : J) := U (V.activeTail ω K (V.reverseJump ω K j)) - U (V.activeTail ω K j)
  rw [sum_currentPorts V ω K s x _ f (finiteNamedIncidenceCurrent_eq_jump V ω K u x)]
  unfold DirectedNetwork.grounded DirectedNetwork.dirichlet DirectedNetwork.reverseDirichlet
  have hf : (fun e : V.Arrow ω K O => f e.val) = (G).gradient U := rfl
  have hr : (fun e : V.Arrow ω K O => f (V.reverseJump ω K e.val)) =
      (fun e => -(G).gradient U e) := by
    funext e
    simp only [f,V.reverseJump_reverseJump,DirectedNetwork.gradient,neg_sub]
    rfl
  rw [hf,hr]
  change -(((G).outFluxLinear ((G).gradient U)) x +
    ((G).inFluxLinear (-(G).gradient U)) x) =
      ((G).outFluxLinear (-(G).gradient U)) x + ((G).inFluxLinear ((G).gradient U)) x
  rw [map_neg,map_neg]
  simp only [Pi.neg_apply]
  ring

private theorem finiteNamedIncidenceCurrent_cost_mass_le (u v : Site d → ℝ)
    (φ : ℝ → ℝ → ℝ) (hflip : ∀ a b, φ (-a) (-b) = φ a b)
    (hnonneg : ∀ a b, 0 ≤ φ a b) :
    (∑ x : V.Interior ω K, ∑ p ∈ finiteCurrentPorts V ω s K x.val.val,
      φ (finiteNamedIncidenceCurrent V ω K u (x.val.val,p))
        (finiteNamedIncidenceCurrent V ω K v (x.val.val,p))) ≤
    2 * ∑ e, φ ((G).gradient (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val)) e)
      ((G).gradient (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => v y.val.val)) e) := by
  let U := DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val) (T := V.Terminal)
  let W := DirectedNetwork.zeroExtend (fun y : V.Interior ω K => v y.val.val) (T := V.Terminal)
  let f (j : J) := φ (U (V.activeTail ω K (V.reverseJump ω K j)) - U (V.activeTail ω K j))
    (W (V.activeTail ω K (V.reverseJump ω K j)) - W (V.activeTail ω K j))
  let cost (e : V.Arrow ω K O) := φ ((G).gradient U e) ((G).gradient W e)
  have hf : (fun e : V.Arrow ω K O => f e.val) = cost := rfl
  have hr : (fun e : V.Arrow ω K O => f (V.reverseJump ω K e.val)) = cost := by
    funext e
    simp only [f,V.reverseJump_reverseJump,cost,DirectedNetwork.gradient]
    simpa only [DirectedNetwork.gradient,CutVolume.directed,neg_sub] using (hflip ((G).gradient U e) ((G).gradient W e))
  have hs (x : V.Interior ω K) :
      (∑ p ∈ finiteCurrentPorts V ω s K x.val.val,
        φ (finiteNamedIncidenceCurrent V ω K u (x.val.val,p))
          (finiteNamedIncidenceCurrent V ω K v (x.val.val,p))) =
        (G).outFlux cost x + (G).inFlux cost x := by
    rw [sum_currentPorts V ω K s x _ f, hf, hr]
    exact fun j => congrArg₂ φ (finiteNamedIncidenceCurrent_eq_jump V ω K u x j)
      (finiteNamedIncidenceCurrent_eq_jump V ω K v x j)
  simp_rw [hs]
  have ho := (G).sum_mul_outFlux (fun _ => 1) cost
  have hi := (G).sum_mul_inFlux (fun _ => 1) cost
  simp only [one_mul] at ho hi
  rw [Finset.sum_add_distrib,ho,hi,two_mul]
  have hq (q : V.Interior ω K ⊕ V.Terminal) : DirectedNetwork.zeroExtend (fun _ => (1 : ℝ)) q ≤ 1 := by
    cases q <;> simp
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro e _ <;>
    exact mul_le_of_le_one_left (hnonneg _ _) (hq _)

/-- In a spatial sum the squared cost on named site incidences is
bounded by twice the physical arrow cost. This also handles loops and
terminal arrows without a degree or route-length assumption. -/
theorem finiteNamedIncidenceCurrent_sq_mass_le (u : Site d → ℝ) :
    (∑ x : V.Interior ω K, ∑ p ∈ finiteCurrentPorts V ω s K x.val.val,
      (finiteNamedIncidenceCurrent V ω K u (x.val.val,p))^2) ≤
    2 * ∑ e, ((G).gradient
      (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val)) e)^2 :=
  finiteNamedIncidenceCurrent_cost_mass_le V ω K s u u (fun a _ => a^2)
    (fun a _ => neg_sq a) (fun a _ => sq_nonneg a)

/-- Every nonempty named incidence star determines an actual vertex
in the finite grounded graph. -/
theorem finiteCurrentPorts_nonempty_interior (x : Site d)
    (h : (finiteCurrentPorts V ω s K x).Nonempty) :
    ∃ y : V.Interior ω K, y.val.val = x := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨hK,hsite,hactive⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨e,he⟩ := active_siteJump_name V ω K (x,p) hsite hK hactive
  change jumpName V ω K e = .inl (x,p) at he
  cases htail : V.activeTail ω K e with
  | inl y =>
    obtain ⟨q,hq⟩ := (activeTail_inl_iff_jumpName V ω K e y).mp htail
    exact ⟨y,congrArg Prod.fst (Sum.inl.inj (hq.symm.trans he))⟩
  | inr t =>
    have ht := (V.activeTail_eq_inr_iff ω K e t).mp htail
    subst e
    change (.inr t.val.state : PhysicalDart d) = .inl (x,p) at he
    exact (Sum.inr_ne_inl he).elim

/-- A nonnegative cost invariant under simultaneous reversal of two
currents is charged at most twice when summed over the named site
incidences of the original volume. -/
theorem finiteNamedIncidenceCurrent_cost_site_mass_le (u v : Site d → ℝ)
    (φ : ℝ → ℝ → ℝ) (hflip : ∀ a b, φ (-a) (-b) = φ a b)
    (hnonneg : ∀ a b, 0 ≤ φ a b) :
    (∑ x ∈ V.sites, ∑ p ∈ finiteCurrentPorts V ω s K x,
      φ (finiteNamedIncidenceCurrent V ω K u (x,p))
        (finiteNamedIncidenceCurrent V ω K v (x,p))) ≤
    2 * ∑ e, φ ((G).gradient (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val)) e)
      ((G).gradient (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => v y.val.val)) e) := by
  let F (x : Site d) :=
    ∑ p ∈ finiteCurrentPorts V ω s K x, φ (finiteNamedIncidenceCurrent V ω K u (x,p))
      (finiteNamedIncidenceCurrent V ω K v (x,p))
  have hc (x : V.sites) (hx : ¬ ∃ e, V.tail ω K e = .inl x) : F x.val = 0 := by
    have hp : finiteCurrentPorts V ω s K x.val = ∅ := by
      by_contra hn
      obtain ⟨y,hy⟩ := finiteCurrentPorts_nonempty_interior V ω K s x.val (Finset.nonempty_iff_ne_empty.mpr hn)
      exact hx ((Subtype.ext hy) ▸ y.property)
    simp [F,hp]
  change (∑ x ∈ V.sites, F x) ≤ _
  rw [← Finset.sum_coe_sort]
  let P (x : V.sites) := ∃ e, V.tail ω K e = .inl x
  have he : (∑ x : V.sites, F x.val) = ∑ x : V.Interior ω K, F x.val.val := by
    calc
      _ = ∑ x : V.sites, if P x then F x.val else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : P x
        · rw [ite_eq_left hx]
        · rw [ite_eq_right hx]
          exact hc x hx
      _ = ∑ x ∈ Finset.univ.filter P, F x.val := (Finset.sum_filter _ _).symm
      _ = _ := Finset.sum_subtype (p := P) _ (fun _ => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _
  rw [he]
  exact finiteNamedIncidenceCurrent_cost_mass_le V ω K s u v φ hflip hnonneg

/-- The charge for the named incidences over all original sites,
including discarded sites, is controlled by twice the physical
arrow charge. -/
theorem finiteNamedIncidenceCurrent_sq_site_mass_le (u : Site d → ℝ) :
    (∑ x ∈ V.sites, ∑ p ∈ finiteCurrentPorts V ω s K x,
      (finiteNamedIncidenceCurrent V ω K u (x,p))^2) ≤
    2 * ∑ e, ((G).gradient
      (DirectedNetwork.zeroExtend (fun y : V.Interior ω K => u y.val.val)) e)^2 :=
  finiteNamedIncidenceCurrent_cost_site_mass_le V ω K s u u (fun a _ => a^2)
    (fun a _ => neg_sq a) (fun a _ => sq_nonneg a)

/-- The named finite grounded operator is exactly the restriction of
the symmetric physical matrix operator to actual interior sites. -/
theorem finiteNamedGroundedOperator_eq_grounded (u : Site d → ℝ) (x : V.Interior ω K) :
    finiteNamedGroundedOperator V ω s K u x.val.val =
      (G).grounded (fun x : V.Interior ω K => u x.val.val) x := by
  let U := DirectedNetwork.zeroExtend (fun x : V.Interior ω K => u x.val.val) (T := V.Terminal)
  let f (j : J) := U (V.activeTail ω K j) - U (V.activeTail ω K (V.reverseJump ω K j))
  unfold finiteNamedGroundedOperator
  rw [sum_currentPorts V ω K s x _ f]
  · unfold DirectedNetwork.grounded DirectedNetwork.dirichlet DirectedNetwork.reverseDirichlet
    congr 1
    · apply congrArg (fun a => (G).outFlux a x)
      funext e
      simp only [f,DirectedNetwork.gradient,neg_sub]
      rfl
    · apply congrArg (fun a => (G).inFlux a x)
      funext e
      simp only [f,V.reverseJump_reverseJump,DirectedNetwork.gradient]
      rfl
  · intro j
    rw [← incidencePort_name V ω K x j,finiteCurrentEndpoint_jump,Option.map_some,Option.getD_some,
      activeTail_groundedPotential]
    simp [f,U,j.property]

/-- The exact signed forcing agrees with the matrix current's unsigned
incidence sum of signed displacements. -/
theorem finiteNamedCoordinateForce_eq_coordinateCurrentForce (i : Fin d) (x : V.Interior ω K) :
    finiteNamedCoordinateForce V ω s K i x.val.val = coordinateCurrentForce G (V.coordinate ω K i) x := by
  let f (j : J) :=
    let δ := V.coordinate ω K i (V.activeTail ω K (V.reverseJump ω K j)) -
      V.coordinate ω K i (V.activeTail ω K j)
    if (O).forward j = true then δ else -δ
  unfold finiteNamedCoordinateForce
  rw [sum_currentPorts V ω K s x _ f]
  · unfold coordinateCurrentForce
    rw [add_comm ((G).inFlux _ x)]
    congr 1
    · apply congrArg (fun a => (G).outFlux a x)
      funext e
      simp only [f,e.property,ite_true]
      rfl
    · apply congrArg (fun a => (G).inFlux a x)
      funext e
      simp only [f,(O).reverse_forward,e.property,Bool.not_true,Bool.false_eq_true,ite_false,
        V.reverseJump_reverseJump,neg_sub]
      rfl
  · intro j
    have hn := incidencePort_name V ω K x j
    have he := (jump_forward_iff_outward V ω K s _ _ hn).symm
    rw [← hn,finiteCurrentEndpoint_jump,Option.map_some,Option.getD_some,
      activeTail_coordinate]
    simp only [he,f,j.property]
    rfl



/-- An actual finite named force inherits any jump displacement
moment of order at least one by the physical incidence bound. -/
theorem finiteNamedCoordinateForce_rpow_mass_le (hd : 1 ≤ d) (i : Fin d) (r : ℝ) (hr : 1 ≤ r) :
    (∑ x : V.Interior ω K, |finiteNamedCoordinateForce V ω s K i x.val.val|^r) ≤
      2 * (2 * (d : ℝ))^(r - 1) * ∑ e, |V.displacement ω K O i e|^r := by
  simp_rw [finiteNamedCoordinateForce_eq_coordinateCurrentForce V ω K s i]
  have hdegree (x : V.Interior ω K) : (G).outDegree x + (G).inDegree x ≤ 2 * (d : ℝ) := by
    have hb := V.orientationFromSigns_balanced ω K s x
    change (G).outDegree x = (G).inDegree x at hb
    rw [← hb]
    have h := V.orientationFromSigns_outDegree_le ω K s x
    change (G).outDegree x ≤ d at h
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hforce (x : V.Interior ω K) : coordinateCurrentForce G (V.coordinate ω K i) x =
      (G).incidence (V.displacement ω K O i) x := add_comm _ _
  simp_rw [hforce]
  exact (G).incidence_rpow_mass_le _ _ r (by linarith) hr hdegree

private theorem finiteNamedOperator_iterate (u : Site d → ℝ) (k : ℕ)
    (x : V.Interior ω K) :
    (((finiteNamedGroundedOperator V ω s K)^[k] u) x.val.val) =
      ((G).groundedMatrix ^ k *ᵥ (fun y : V.Interior ω K => u y.val.val)) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [finiteNamedGroundedOperator_eq_grounded, ← (G).groundedMatrix_mulVec,
      show (fun y : V.Interior ω K => ((finiteNamedGroundedOperator V ω s K)^[k] u) y.val.val) =
        ((G).groundedMatrix ^ k *ᵥ (fun y : V.Interior ω K => u y.val.val)) from funext ih,
      Matrix.mulVec_mulVec, pow_succ']

/-- The actual finite named polynomial is the matrix polynomial at each
retained interior site. -/
theorem finiteNamedPolynomialPotential_eq_matrix (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (x : V.Interior ω K) :
    finiteNamedPolynomialPotential V ω s K i N coeff x.val.val =
      ((∑ k ∈ Finset.range N, coeff k • (G).groundedMatrix ^ k) *ᵥ
        coordinateCurrentForce G (V.coordinate ω K i)) x := by
  unfold finiteNamedPolynomialPotential
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => congrArg (coeff k * ·) ?_
  rw [finiteNamedOperator_iterate]
  congr 2
  exact funext (finiteNamedCoordinateForce_eq_coordinateCurrentForce V ω K s i)

/-- The actual named polynomial current on an oriented physical arrow
agrees with the matrix polynomial current, including terminal arrows. -/
theorem finiteNamedPolynomialCurrent_eq_matrix (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    (e : V.Arrow ω K O) :
    finiteNamedPolynomialCurrent V ω s K i N coeff (physicalArrowName V ω K O e) =
      some ((G).gradient (DirectedNetwork.zeroExtend
        ((∑ k ∈ Finset.range N, coeff k • (G).groundedMatrix ^ k) *ᵥ
          coordinateCurrentForce G (V.coordinate ω K i))) e) := by
  unfold finiteNamedPolynomialCurrent
  rw [finiteCurrentEndpoint_eq_physicalArrowEnd, Option.map_some]
  change some (rootedGroundedPotential _ (jumpName V ω K (V.reverseJump ω K e.val)) -
    rootedGroundedPotential _ (jumpName V ω K e.val)) = _
  rw [activeTail_groundedPotential, activeTail_groundedPotential]
  have h := funext (finiteNamedPolynomialPotential_eq_matrix V ω K s i N coeff)
  rw [h]
  rfl

end

end LorentzMirror.Homogenization
