import LorentzMirror.Escape.RootLate.GridBoundaryCharge
import LorentzMirror.Escape.RootLate.SafeFlightRecord
import LorentzMirror.Escape.RootLate.FreshLongFlight

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {region : Finset (Site d)}

/-- A straight fragment consists of live arrivals joined by unit
physical straight steps. Exterior hops are kept separate. -/
def straightFragment (a : GridState region) :
    ℕ → GridState region → Prop
  | 0, b => a = b
  | n+1, b => ∃ q, straightFragment a n q ∧
      b.1.val = q.1.val + q.2.opposite.displacement ∧ b.2 = q.2

theorem straightFragment_geometry {a b : GridState region} {n : ℕ}
    (h : straightFragment a n b) :
    b.2 = a.2 ∧ b.1.val = a.1.val + n • a.2.opposite.displacement := by
  induction n generalizing b with
  | zero =>
    change a = b at h
    subst b
    simp
  | succ n ih =>
    obtain ⟨q,hq,hsite,hdir⟩ := h
    obtain ⟨hqa,hpos⟩ := ih hq
    exact ⟨hdir.trans hqa,by rw [hsite,hpos,hqa,succ_nsmul,add_assoc]⟩

theorem straightFragment_onLine {a b : GridState region} {n : ℕ}
    (h : straightFragment a n b) : onLine a.2.1 a.1.val b.1.val := by
  intro i hi
  rw [(straightFragment_geometry h).2,Pi.add_apply]
  simp [Port.displacement,hi]

/-- A physical route that differs from an interior unit step can
only depart through a boundary port. -/
theorem physical_nonunit_hop_crosses (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ region, z ∈ keep) {out a : GridState region}
    (ha : (physicalExteriorLinksWithin region ω keep).move out = some a)
    (hneq : a.1.val ≠ out.1.val + out.2.displacement ∨ a.2 ≠ out.2.opposite) :
    out.1.val + out.2.displacement ∉ region := by
  intro hi
  have h0 : (nextIncoming ω (outState region out) 0).1 ∈ region := hi
  have he := physicalRouteWithin_interior region ω keep hkeep out h0
  change physicalRouteWithin region ω keep out = some a at ha
  have h := Option.some.inj (ha.symm.trans he)
  exact hneq.elim (fun h₁ => h₁ (congrArg (fun a : GridState region => a.1.val) h))
    (fun h₂ => h₂ (congrArg (fun a : GridState region => a.2) h))

/-- A turn followed by two straight fragments and a single transverse
exterior hop returning to its own site starts in the counted hazard
set. This statement uses the physical exterior link. -/
theorem oneHop_selfReturn_hazard (ω : Environment d) (keep : Set (Site d))
    (outgoing : Finset (GridState region)) {z u beforeHop afterHop last : GridState region}
    {n m : ℕ} (hturn : u.1.val = z.1.val)
    (hfrag₁ : straightFragment u n beforeHop)
    (hout : (beforeHop.1,beforeHop.2.opposite) ∈ outgoing)
    (hlink : (physicalExteriorLinksWithin region ω keep).move
      (beforeHop.1,beforeHop.2.opposite) = some afterHop)
    (htransverse : beforeHop.2.1 ≠ afterHop.2.1)
    (hfrag₂ : straightFragment afterHop m last)
    (hreturn : last.1.val = z.1.val) :
    z ∈ hopTurnArrivals (physicalExteriorLinksWithin region ω keep) outgoing := by
  have hAxis := congrArg Prod.fst (straightFragment_geometry hfrag₁).1
  apply mem_hopTurnArrivals _ _ hout hlink htransverse
  · change onLine beforeHop.2.1 beforeHop.1.val z.1.val
    rw [hAxis,← hturn]
    intro i hi
    exact (straightFragment_onLine hfrag₁ i hi).symm
  · rw [← hreturn]
    exact straightFragment_onLine hfrag₂


/-- A live exterior hop reenters through a boundary incidence. The
predecessor of the first reentry lies outside the region. -/
theorem physical_external_hop_incoming_boundary (ω : Environment d) (keep : Set (Site d))
    {out a : GridState region}
    (ha : (physicalExteriorLinksWithin region ω keep).move out = some a)
    (hout : out.1.val + out.2.displacement ∉ region) :
    a.1.val + a.2.displacement ∉ region := by
  change physicalRouteWithin region ω keep out = some a at ha
  unfold physicalRouteWithin at ha
  split at ha
  next he =>
    split at ha
    next hk =>
      unfold physicalRoute at ha
      rw [dif_pos he] at ha
      have hv := Option.some.inj ha
      let n := Nat.find he
      have hpos : 0 < n := by
        by_contra! h
        have hn : n = 0 := by omega
        have ht := Nat.find_spec he
        change (nextIncoming ω (outState region out) n).1 ∈ region at ht
        rw [hn] at ht
        exact hout ht
      intro hin
      apply Nat.find_min he (show n-1 < n by omega)
      have hx : a.1.val + a.2.displacement =
          (stateAt ω (outState region out) n).1 := by
        change (reverseState (outState region a)).1 = _
        have hv' : outState region a = nextIncoming ω (outState region out) n :=
          congrArg (outState region) hv.symm
        rw [hv',nextIncoming,reverseState_reverseState]
      rw [hx] at hin
      have hN : n = n-1+1 := by omega
      rw [hN,stateAt_succ] at hin
      exact hin
    next _ => cases ha
  next _ => cases ha

/-- From an inward-facing boundary arrival, the next fewer than B
straight moves stay inside the cubical row. -/
theorem grid_incoming_boundary_room (low : Site d) (forward : Fin d → Bool)
    (a : GridState (gridRegion low forward B))
    (ha : a ∈ gridCrossingPorts low forward B) (k : ℕ) (hk : k < B) :
    a.1.val + k • a.2.opposite.displacement ∈ gridRegion low forward B := by
  have he := crossing_face_value low forward a ha
  obtain ⟨⟨z,hz⟩,j,s⟩ := a
  change z j = (if s then low j+B-1 else low j) at he
  apply (mem_gridRegion_iff low forward _).mpr
  intro i
  have hz' := (mem_gridRegion_iff low forward z).mp hz i
  by_cases hi : i = j
  · subst i
    cases s <;> simp [Port.opposite,Port.displacement,he] <;> omega
  · simpa [Port.opposite,Port.displacement,hi] using hz'

/-- If a prescribed straight segment stays in the region, the actual
fresh deterministic straight route takes those unit steps. -/
theorem physical_straightArrival_room (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ region, x ∈ keep) (a : GridState region) (n : ℕ)
    (hroom : ∀ j ≤ n, a.1.val + j • a.2.opposite.displacement ∈ region) :
    ∃ b, straightArrival (physicalExteriorLinksWithin region ω keep) a n = some b ∧
      straightFragment a n b := by
  induction n with
  | zero => exact ⟨a,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨b,hb,hfrag⟩ := ih (fun j hj => hroom j (by omega))
    have hg := straightFragment_geometry hfrag
    let out : GridState region := (b.1,b.2.opposite)
    have hnext : (nextIncoming ω (outState region out) 0).1 ∈ region := by
      change b.1.val + b.2.opposite.displacement ∈ region
      rw [hg.1,hg.2,add_assoc,← succ_nsmul]
      exact hroom (n+1) le_rfl
    have hstep := physicalRouteWithin_interior region ω keep hkeep out hnext
    let c : GridState region :=
      (⟨(nextIncoming ω (outState region out) 0).1,hnext⟩,
        (nextIncoming ω (outState region out) 0).2)
    refine ⟨c,?_,b,hfrag,rfl,?_⟩
    · rw [straightArrival,hb]
      exact hstep
    · exact Port.opposite_opposite _


theorem straightArrival_add (L : ExteriorLinks ↥region d) (a : GridState region) (m n : ℕ) :
    straightArrival L a (m+n) =
      (straightArrival L a m).bind (fun b => straightArrival L b n) := by
  induction n with
  | zero => cases straightArrival L a m <;> rfl
  | succ n ih =>
    rw [Nat.add_succ,straightArrival,ih]
    cases straightArrival L a m with
    | none => rfl
    | some b => rfl

/-- Under the short-flight cutoff, the actual live straight route
has either one internal fragment or two separated by its first
boundary hop. The second fragment lies within the reentry row. -/
theorem shortPhysicalFlight_fragments {B : ℕ} (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (a b : GridState (gridRegion low forward B)) (n : ℕ) (hn : n < B)
    (hb : straightArrival (physicalExteriorLinksWithin (gridRegion low forward B) ω keep) a n =
      some b) :
    straightFragment a n b ∨
      ∃ k j before after, k+1+j = n ∧ straightFragment a k before ∧
        (before.1,before.2.opposite) ∈ gridCrossingPorts low forward B ∧
        (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).move
          (before.1,before.2.opposite) = some after ∧
        after ∈ gridCrossingPorts low forward B ∧ straightFragment after j b := by
  let R := gridRegion low forward B
  let L := physicalExteriorLinksWithin R ω keep
  change straightArrival L a n = some b at hb
  let cross := fun k => ∃ q, straightArrival L a k = some q ∧
    (q.1,q.2.opposite) ∈ gridCrossingPorts low forward B
  have hlive (k : ℕ) (hk : k ≤ n) : ∃ q, straightArrival L a k = some q := by
    have he : k + (n-k) = n := by omega
    rw [← he,straightArrival_add] at hb
    cases hq : straightArrival L a k with
    | none => simp [hq] at hb
    | some q => exact ⟨q,rfl⟩
  have hfrag (k : ℕ) (hk : k ≤ n) (havoid : ∀ i < k, ¬cross i) (q : GridState R)
      (hq : straightArrival L a k = some q) : straightFragment a k q := by
    induction k generalizing q with
    | zero => exact Option.some.inj hq
    | succ k ih =>
      obtain ⟨r,hr⟩ := hlive k (by omega)
      have hr' : straightFragment a k r := ih (by omega) (fun i hi => havoid i (by omega)) r hr
      have hi : r.1.val + r.2.opposite.displacement ∈ R := by
        by_contra hnot
        exact havoid k (by omega) ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnot⟩⟩
      have hstep := physicalRouteWithin_interior R ω keep hkeep (r.1,r.2.opposite) hi
      rw [straightArrival,hr] at hq
      change physicalRouteWithin R ω keep (r.1,r.2.opposite) = some q at hq
      have he := Option.some.inj (hq.symm.trans hstep)
      exact ⟨r,hr',congrArg (fun a : GridState R => a.1.val) he,
        (congrArg (fun a : GridState R => a.2) he).trans (Port.opposite_opposite _)⟩
  by_cases hex : ∃ k, k < n ∧ cross k
  · let k := Nat.find hex
    obtain ⟨hk,before,hbefore,hcross⟩ := Nat.find_spec hex
    obtain ⟨after,hafter⟩ := hlive (k+1) (by dsimp [k]; omega)
    have hk' : k < n := hk
    have hlink : L.move (before.1,before.2.opposite) = some after := by
      rw [straightArrival,hbefore] at hafter
      exact hafter
    have hentered : after ∈ gridCrossingPorts low forward B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,physical_external_hop_incoming_boundary ω keep hlink
        (Finset.mem_filter.mp hcross).2⟩
    let j := n-(k+1)
    have hj : k+1+j = n := by dsimp [j]; omega
    have hb' : straightArrival L after j = some b := by
      have hx : straightArrival L a n = some b := hb
      rw [← hj,straightArrival_add,hafter] at hx
      exact hx
    obtain ⟨last,hlast,hseg⟩ := physical_straightArrival_room ω keep hkeep after j
      (fun t ht => grid_incoming_boundary_room low forward after hentered t (by dsimp [j] at ht; omega))
    have he : last = b := Option.some.inj (hlast.symm.trans hb')
    exact Or.inr ⟨k,j,before,after,hj,hfrag k hk'.le
      (fun i hi hci => Nat.find_min hex hi ⟨by omega,hci⟩) before hbefore,
      hcross,hlink,hentered,he ▸ hseg⟩
  · exact Or.inl (hfrag n le_rfl (fun i hi hc => hex ⟨i,hi,hc⟩) b hb)


theorem physicalExteriorLinks_ne_samePort (ω : Environment d) (keep : Set (Site d))
    (a : GridState region) : (physicalExteriorLinksWithin region ω keep).move a ≠ some a := by
  intro ha
  change physicalRouteWithin region ω keep a = some a at ha
  unfold physicalRouteWithin at ha
  split at ha
  next he =>
    split at ha
    next hk =>
      unfold physicalRoute at ha
      rw [dif_pos he] at ha
      have hr := congrArg (outState region) (Option.some.inj ha)
      change reverseState (stateAt ω (outState region a) (Nat.find he)) = outState region a at hr
      have hr' := congrArg reverseState hr
      rw [reverseState_reverseState] at hr'
      exact stateAtInt_ne_reverse ω (outState region a) (Nat.find he : ℤ) hr'
    next _ => cases ha
  next _ => cases ha

/-- A same-axis single-hop return consumes a whole row. The link
cannot return through its own exit port, so its entrance is on the
opposite face of the same row. -/
theorem sameAxis_selfReturn_fullRow {B : ℕ} (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    {a before after last : GridState (gridRegion low forward B)} {k j : ℕ}
    (hbefore : straightFragment a k before)
    (hafter : straightFragment after j last)
    (hout : (before.1,before.2.opposite) ∈ gridCrossingPorts low forward B)
    (hin : after ∈ gridCrossingPorts low forward B)
    (hlink : (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).move
        (before.1,before.2.opposite) = some after)
    (haxis : before.2.1 = after.2.1)
    (hret : last.1.val = a.1.val) :
    k+1+j = B := by
  let p := before.2.opposite
  have hp : p.1 = after.2.1 := haxis
  have hsame : after.2 ≠ p := by
    intro he
    have hsite : after.1.val = before.1.val := by
      funext i
      by_cases hi : i = p.1
      · rw [hi]
        have hx := crossing_face_value low forward (before.1,p) hout
        have hy := crossing_face_value low forward after hin
        rw [he] at hy
        exact hy.trans hx.symm
      · have hx := straightFragment_onLine hbefore i (by
          have hh := congrArg Prod.fst (straightFragment_geometry hbefore).1
          rw [← hh]
          exact hi)
        have hy := straightFragment_onLine hafter i (by rwa [he])
        exact hy.symm.trans ((congrArg (fun x : Site d => x i) hret).trans hx.symm)
    have ha : after = (before.1,p) := Prod.ext (Subtype.ext hsite) he
    exact physicalExteriorLinks_ne_samePort ω keep _ (ha ▸ hlink)
  have hport : after.2 = p.opposite :=
    (port_same_axis_eq_or_opposite after.2 p hp.symm).resolve_left hsame
  have hg₁ := straightFragment_geometry hbefore
  have hg₂ := straightFragment_geometry hafter
  have h₁ := congrArg (fun x : Site d => x p.1) hg₁.2
  have h₂ := congrArg (fun x : Site d => x p.1) hg₂.2
  have h₃ := congrArg (fun x : Site d => x p.1) hret
  have hx := crossing_face_value low forward (before.1,p) hout
  have hy := crossing_face_value low forward after hin
  have hdir : a.2.opposite = p := congrArg Port.opposite hg₁.1.symm
  rw [hdir] at h₁
  rw [hport,Port.opposite_opposite] at h₂
  rw [hport] at hy
  rcases hs : p.2 with _ | _
  · simp [Port.displacement,Port.opposite,hs] at h₁ h₂ hx hy
    omega
  · simp [Port.displacement,Port.opposite,hs] at h₁ h₂ hx hy
    omega


/-- All actual return-capable incoming arrivals. A possible outgoing
turn is followed by the killed straight route under the fixed exterior. -/
noncomputable def shortSelfReturnArrivals {B : ℕ} (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) :
    Finset (GridState (gridRegion low forward B)) :=
  Finset.univ.filter fun z => ∃ out : Port d, out.1 ≠ z.2.1 ∧
    ∃ n : ℕ, 0 < n ∧ n < B ∧ ∃ a,
      straightArrival (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
        (z.1,out.opposite) n = some a ∧ a.1.val = z.1.val

theorem shortSelfReturnArrivals_subset {B : ℕ} (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep) :
    shortSelfReturnArrivals low forward ω keep ⊆
      hopTurnArrivals (physicalExteriorLinksWithin (gridRegion low forward B) ω keep)
        (gridCrossingPorts low forward B) := by
  intro z hz
  obtain ⟨out,_,n,hn,hB,b,hb,hbz⟩ := (Finset.mem_filter.mp hz).2
  rcases shortPhysicalFlight_fragments low forward ω keep hkeep (z.1,out.opposite) b n hB hb with h |
    ⟨k,j,before,after,hkj,hbefore,hout,hlink,hin,hafter⟩
  · have hh := (straightFragment_geometry h).2
    rw [hbz] at hh
    change z.1.val = z.1.val + n • out.opposite.opposite.displacement at hh
    rw [Port.opposite_opposite] at hh
    have hi := congrArg (fun x : Site d => x out.1) hh
    cases ho : out.2 <;> simp [Port.displacement,ho] at hi <;> omega
  · by_cases haxis : before.2.1 = after.2.1
    · have he := sameAxis_selfReturn_fullRow low forward ω keep hbefore hafter hout hin hlink haxis hbz
      omega
    · exact oneHop_selfReturn_hazard ω keep _ (u := (z.1,out.opposite)) (show (z.1,out.opposite).1.val = z.1.val from rfl) hbefore hout hlink haxis hafter hbz

/-- The actual short same-flight return hazard costs at most the fresh
turn probability times the maximal propagated seed atom, times the
number of possible incoming arrivals. -/
theorem shortSelfReturn_weighted_charge {B : ℕ} (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (mass : GridState (gridRegion low forward B) → ℝ)
    (hm0 : ∀ x, 0 ≤ mass x) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ x, mass x ≤ C) (M : ℕ) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (∑ n ∈ Finset.range M, ∑ y ∈ shortSelfReturnArrivals low forward ω keep,
      ((propagateMass (L.kernel p))^[n] mass y) * freshTurn p y.2) ≤
      M*((2*d)*B^(d-1)*Fintype.card (Port d) : ℕ)*C*p := by
  intro L
  have hcard : (shortSelfReturnArrivals (B := B) low forward ω keep).card ≤
      (2*d)*B^(d-1)*Fintype.card (Port d) := by
    exact (Finset.card_le_card (shortSelfReturnArrivals_subset low forward ω keep hkeep)).trans
      ((hopTurnArrivals_card L _).trans
        (Nat.mul_le_mul_right _ (gridCrossingPorts_card low forward B)))
  exact fresh_link_turn_mass_le L hp mass C hC hm M _ (fun _ => shortSelfReturnArrivals low forward ω keep)
    (fun _ _ => hcard)


theorem straightFragment_prefix {a b : GridState region} {n t : ℕ}
    (h : straightFragment a n b) (ht : t ≤ n) :
    ∃ q, straightFragment a t q := by
  induction n generalizing b with
  | zero =>
    have he : t = 0 := by omega
    subst t
    exact ⟨a,rfl⟩
  | succ n ih =>
    by_cases he : t = n+1
    · exact ⟨b,he.symm ▸ h⟩
    · obtain ⟨q,hq,_,_⟩ := h
      exact ih hq (by omega)

theorem liveStraightArrival_of_fragment (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ region, z ∈ keep) {a b : GridState region} {n : ℕ}
    (h : straightFragment a n b) :
    straightArrival (physicalExteriorLinksWithin region ω keep) a n = some b := by
  have hroom (j : ℕ) (hj : j ≤ n) : a.1.val + j • a.2.opposite.displacement ∈ region := by
    obtain ⟨q,hq⟩ := straightFragment_prefix h hj
    rw [← (straightFragment_geometry hq).2]
    exact q.1.property
  obtain ⟨c,hc,hcfrag⟩ := physical_straightArrival_room ω keep hkeep a n hroom
  have he : c = b := Prod.ext
    (Subtype.ext ((straightFragment_geometry hcfrag).2.trans (straightFragment_geometry h).2.symm))
    ((straightFragment_geometry hcfrag).1.trans (straightFragment_geometry h).1.symm)
  exact he ▸ hc

/-- A straight segment has an injective physical position map, also
when its varying coordinate decreases. -/
def flightPosition (a : GridState region) : ℕ ↪ Site d where
  toFun k := a.1.val + k • a.2.opposite.displacement
  inj' := by
    intro m n h
    have hi := congrArg (fun x : Site d => x a.2.1) h
    cases he : a.2.2 <;> simp [Port.displacement,Port.opposite,he] at hi <;> omega


/-- Substitute the root-scale parameters and the averaged seed atom
into the physical short same-flight return charge. -/
theorem shortSelfReturn_rootScale_charge {B : ℕ} (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    {p H C : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (mass : GridState (gridRegion low forward B) → ℝ)
    (hm0 : ∀ x, 0 ≤ mass x) (hm : ∀ x, mass x ≤ C*p^d)
    (hd : 0 < d) (hB : p*B ≤ 2*H^4) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let M := ⌈H^14/p⌉₊
    (∑ n ∈ Finset.range M, ∑ y ∈ shortSelfReturnArrivals low forward ω keep,
      ((propagateMass (L.kernel p))^[n] mass y) * freshTurn p y.2) ≤
        2*(2*d)^2*C*2^(d-1)*p*H^(14+4*(d-1)) := by
  intro L M
  have hHp : 0 ≤ H := zero_le_one.trans hH
  have hp0 := hp.1
  have hM : (M : ℝ)*p ≤ 2*H^14 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ H^14/p by positivity)
    have hh := (mul_le_mul_of_nonneg_right hc.le hp.1.le)
    rw [add_mul,div_mul_cancel₀ _ hp.1.ne'] at hh
    have he : 1 ≤ H^14 := one_le_pow₀ hH
    exact hh.trans (by linarith [hp.2])
  have hport : Fintype.card (Port d) = 2*d := by simp [Port,Nat.mul_comm]
  have hpow : (B : ℝ)^(d-1)*p^d = p*(p*B)^(d-1) := by
    conv_lhs =>
      arg 2
      rw [show d = d-1+1 by omega,pow_succ]
    rw [mul_pow]
    ring
  have hB' : (p*(B : ℝ))^(d-1) ≤ (2*H^4)^(d-1) :=
    pow_le_pow_left₀ (by positivity) hB _
  refine (shortSelfReturn_weighted_charge low forward ω keep hkeep
    ⟨hp.1.le,hp.2⟩ mass hm0 (C*p^d) (by positivity) hm M).trans ?_
  rw [hport]
  push_cast
  calc
    _ = ((M : ℝ)*p)*(2*d)^2*C*((B : ℝ)^(d-1)*p^d) := by ring
    _ ≤ (2*H^14)*(2*d)^2*C*(p*(2*H^4)^(d-1)) := by rw [hpow]; gcongr
    _ = _ := by
      rw [mul_pow (2 : ℝ) (H^4),← pow_mul H,pow_add H]
      ring

end LorentzMirror.Escape.RootLate
