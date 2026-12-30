import LorentzMirror.Affine.MatchedDecoratedScore
import LorentzMirror.Affine.ExteriorSignBridge
import LorentzMirror.Affine.CompletedPhysicalChildren

open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

/-- The local leader is one of the two ports of the actual matching. -/
theorem pairLeader_eq_self_or_mate {d : ℕ} (m : Matching d) (v : Port d) :
    pairLeader m v = v ∨ pairLeader m v = m v := by
  unfold pairLeader
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Recording the actual direction at the representative of each pair
recovers the orientation on every port. -/
theorem rootOut_of_mateSigns {d : ℕ} (m : Matching d) (out : Port d → Bool)
    (hm : ∀ v, out (m v) = !out v) :
    rootOut m out = out := by
  funext v
  unfold rootOut orientCoin
  rcases pairLeader_eq_self_or_mate m v with he | he
  · simp [he]
  · simp [he,Ne.symm (m.apply_ne v),hm]

namespace CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (signs : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω core signs
local notation "G" => V.directed ω core (O)

noncomputable def physicalPortOut (x : V.sites) (hx : x.val ∈ core)
    (ha : ∀ v : Port d, V.Active ω (.inl (x,v))) (v : Port d) : Bool :=
  (O).forward (Raw.coreJumpAt core (x,v) hx (ha v))

theorem physicalPortOut_mate (x : V.sites) (hx : x.val ∈ core)
    (ha : ∀ v : Port d, V.Active ω (.inl (x,v))) (v : Port d) :
    physicalPortOut V ω core signs x hx ha (ω x.val v) = !physicalPortOut V ω core signs x hx ha v := by
  let a : V.PortAt := (x,v)
  let b : V.PortAt := (x,ω x.val v)
  have hb : (V.alternating ω ∅).turn ⟨.inl a,ha v⟩ = ⟨.inl b,ha (ω x.val v)⟩ := by
    apply Subtype.ext
    change V.exposedTurn ω ∅ (.inl a) = _
    simp [Moments.CutVolume.exposedTurn, Moments.CutVolume.scatter,a,b]
  change signs.forward (V.pathEntry ω (⟨.inl b,ha (ω x.val v)⟩ : V.ActiveDart ω)) =
    !signs.forward (V.pathEntry ω (⟨.inl a,ha v⟩ : V.ActiveDart ω))
  rw [← hb, V.pathEntry_scatter_site, signs.opposite_forward]

theorem physicalPortOut_root (x : V.sites) (hx : x.val ∈ core)
    (ha : ∀ v : Port d, V.Active ω (.inl (x,v))) :
    rootOut (ω x.val) (physicalPortOut V ω core signs x hx ha) =
       physicalPortOut V ω core signs x hx ha :=
  rootOut_of_mateSigns _ _ (physicalPortOut_mate V ω core signs x hx ha)

theorem physicalPortOut_arrival (x : V.sites) (hx : x.val ∈ core)
    (ha : ∀ v : Port d, V.Active ω (.inl (x,v))) (v : Port d)
    (hinward : physicalPortOut V ω core signs x hx ha v.opposite = false) :
    childOut (ω x.val) (physicalPortOut V ω core signs x hx ha) v.opposite =
       physicalPortOut V ω core signs x hx ha := by
  have h := rootOut_eq_childOut_of_inward (ω x.val) v.opposite
    (physicalPortOut V ω core signs x hx ha) (by rwa [physicalPortOut_root])
  simpa only [physicalPortOut_root] using h.symm

/-- On each retained active vertex the complete list of physical
outgoing arrows has exactly the port labels selected by the shared
matching and signs in the local ideal decoration. -/
noncomputable def physical_sceneOut_equiv (x : V.Interior ω core) (hx : x.val.val ∈ core)
    (ha : ∀ v : Port d, V.Active ω (.inl (x.val,v))) (entry : Option (Port d)) (seed : PortSeed d)
    (hsel : ∀ v, v ∈ sceneOutPorts entry seed ↔ physicalPortOut V ω core signs x.val hx ha v = true) :
    ↥(sceneOutPorts entry seed) ≃ Outgoing (G) x := by
  let R : ↥(sceneOutPorts entry seed) ≃ OutPort V ω core (O) x hx :=
    { toFun := fun v => ⟨v.val,ha v.val,(hsel v.val).1 v.property⟩
      invFun := fun v => ⟨v.val,(hsel v.val).2 v.property.choose_spec⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact R.trans (outPortEquiv V ω core (O) x hx)

theorem physical_sceneOut_equiv_dart (x : V.Interior ω core) (hx : x.val.val ∈ core)
    (ha : ∀ v : Port d, V.Active ω (.inl (x.val,v))) (entry : Option (Port d)) (seed : PortSeed d)
    (hsel : ∀ v, v ∈ sceneOutPorts entry seed ↔ physicalPortOut V ω core signs x.val hx ha v = true)
    (v : ↥(sceneOutPorts entry seed)) :
    ((physical_sceneOut_equiv V ω core signs x hx ha entry seed hsel) v).val.val.val.val =
      .inl (x.val,v.val) := rfl

/-- A certified unoriented scan becomes the actual forward arrow
once the physically outgoing dart is selected. The opposite orientation
is ruled out by the signed reversal identity. -/
theorem physicalTranscriptChild_at_departure (η : Site d → Bool × Matching d)
    (t : Raw.RayTask d) (core : Finset (Site d)) (s : V.PathSigns (fun x => (η x).2))
    (axis : Fin d) (r : ℝ) (h : Raw.PhysicalTranscriptChild V η core s axis r t)
    (x : V.sites) (hx : x.val = t.anchor) (v : Port d) (hv : v = t.direction)
    (e : V.Arrow (fun x => (η x).2) core (V.orientationFromSigns (fun x => (η x).2) core s))
    (he : e.val.val.val = .inl (x,v)) :
    CutVolume.increment V (fun x => (η x).2) core s axis r e =
        r * (t.distance : ℝ) * portCoordinate axis v ∧
      ∃ y : V.Interior (fun x => (η x).2) core, y.val.val = t.site ∧
        (V.directed (fun x => (η x).2) core (V.orientationFromSigns (fun x => (η x).2) core s)).head e =
          .inl y ∧
        (V.reverseJump (fun x => (η x).2) core e.val).val.val = .inl (y.val, v.opposite) := by
  let ω := fun z => (η z).2
  let orient := V.orientationFromSigns ω core s
  obtain ⟨a,b,ha,hav,hb,hbv,j,_,hj⟩ := h
  have hport : a = (x,v) := Prod.ext (Subtype.ext (ha.trans hx.symm)) (hav.trans hv.symm)
  have hleft : (Sum.inl a : V.Dart) = e.val.val.val := (congrArg Sum.inl hport).trans he.symm
  rcases hj with hj | hj
  · have hje : j = e := Subtype.ext (Subtype.ext (Subtype.ext (hj.1.trans hleft)))
    subst j
    have hy : V.tail ω core (V.reverseJump ω core e.val) = .inl b.1 := congrArg V.endpoint hj.2.1
    let y : V.Interior ω core := ⟨b.1,⟨V.reverseJump ω core e.val,hy⟩⟩
    have hc : V.activeTail ω core (V.reverseJump ω core e.val) = .inl y := by
      unfold Moments.CutVolume.activeTail
      split
      · rename_i z hz
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (hz.symm.trans hy)))
      · rename_i z hz
        have hbad : (Sum.inr z : V.Vertex) = .inl b.1 := hz.symm.trans hy
        cases hbad
    exact ⟨by simpa only [hv] using hj.2.2,y,hb,hc,hj.2.1.trans (congrArg Sum.inl (Prod.ext rfl
      (hbv.trans (congrArg Port.opposite hv.symm))))⟩
  · have hje : V.reverseJump ω core j.val = e.val := Subtype.ext (Subtype.ext (hj.2.1.trans hleft))
    have hn := orient.reverse_forward j.val
    rw [hje,j.property,e.property] at hn
    contradiction

section LabelledScan

variable (η : Site d → Bool × Matching d) (core' : Finset (Site d))
    (s : V.PathSigns (fun x => (η x).2)) (axis : Fin d) (p : I)

set_option quotPrecheck false in
local notation "M" => (fun x => (η x).2)
local notation "N" => V.directed (M) core' (V.orientationFromSigns (M) core' s)
local notation "a" => increment V (M) core' s axis (p : ℝ)

/-- The last observed layer is checked directly by the accepted scan
on each port, using the same wait as the ideal sample. -/
theorem matchedDecorated_last_of_scans (x : V.Interior (M) core') (hx : x.val.val ∈ core')
    (ha : ∀ v : Port d, V.Active (M) (.inl (x.val,v))) (entry : Option (Port d))
    (tree : IdealDecoratedTree d 0)
    (hsel : ∀ v, v ∈ sceneOutPorts entry tree.1 ↔ physicalPortOut V (M) core' s x.val hx ha v = true)
    (hscan : ∀ v : ↥(sceneOutPorts entry tree.1), ∃ t : Raw.RayTask d,
      Raw.PhysicalTranscriptChild V η core' s axis (p : ℝ) t ∧
        t.anchor = x.val.val ∧ t.direction = v.val ∧ t.distance = tree.2 v.val + 1) :
    MatchedDecorated (N) (a) p axis 0 x entry tree := by
  let f := physical_sceneOut_equiv V (M) core' s x hx ha entry tree.1 hsel
  refine ⟨f.symm,fun e => ?_⟩
  let v := f.symm e
  obtain ⟨t,ht,hsite,hdir,hlen⟩ := hscan v
  have hdart : e.val.val.val.val = .inl (x.val,v.val) := by
    have h := physical_sceneOut_equiv_dart V (M) core' s x hx ha entry tree.1 hsel v
    change (f (f.symm e)).val.val.val.val = _ at h
    rwa [Equiv.apply_symm_apply] at h
  obtain ⟨he,_⟩ := physicalTranscriptChild_at_departure V η t core' s axis (p : ℝ)
    ht x.val hsite.symm v.val hdir.symm e.val hdart
  change a e.val = portCoordinate axis v.val * kineticLength p (tree.2 v.val)
  rw [he,hlen,Nat.cast_add,Nat.cast_one,kineticLength]
  ring

/-- An internal layer is checked by the actual child scan and the
matched subtree starting at that child with its genuine arriving port. -/
theorem matchedDecorated_succ_of_scans (n : ℕ) (x : V.Interior (M) core') (hx : x.val.val ∈ core')
    (ha : ∀ v : Port d, V.Active (M) (.inl (x.val,v))) (entry : Option (Port d))
    (tree : IdealDecoratedTree d (n+1))
    (hsel : ∀ v, v ∈ sceneOutPorts entry tree.1.1 ↔
      physicalPortOut V (M) core' s x.val hx ha v = true)
    (hscan : ∀ v : ↥(sceneOutPorts entry tree.1.1),
      ∃ t : Raw.RayTask d, ∃ y : V.Interior (M) core',
        Raw.PhysicalTranscriptChild V η core' s axis (p : ℝ) t ∧
        t.anchor = x.val.val ∧ t.direction = v.val ∧ t.distance = tree.1.2 v.val + 1 ∧
        t.site = y.val.val ∧ MatchedDecorated (N) (a) p axis n y (some v.val) (tree.2 v.val)) :
    MatchedDecorated (N) (a) p axis (n+1) x entry tree := by
  let f := physical_sceneOut_equiv V (M) core' s x hx ha entry tree.1.1 hsel
  refine ⟨f.symm,fun e => ?_⟩
  let v := f.symm e
  obtain ⟨t,y,ht,hsite,hdir,hlen,hy,hnext⟩ := hscan v
  have hdart : e.val.val.val.val = .inl (x.val,v.val) := by
    have h := physical_sceneOut_equiv_dart V (M) core' s x hx ha entry tree.1.1 hsel v
    change (f (f.symm e)).val.val.val.val = _ at h
    rwa [Equiv.apply_symm_apply] at h
  obtain ⟨he,z,hz,hhead,_⟩ := physicalTranscriptChild_at_departure V η t core' s axis (p : ℝ)
    ht x.val hsite.symm v.val hdir.symm e.val hdart
  have hz' : z = y := Subtype.ext (Subtype.ext (hz.trans hy))
  refine ⟨?_,y,hz' ▸ hhead,hnext⟩
  change a e.val = idealDecoratedIncrement p axis n tree v.val
  rw [he,hlen,Nat.cast_add,Nat.cast_one,idealDecoratedIncrement,kineticLength]
  ring

/-- The physical marked-root bulk score and residual on a matched
decorated sample are both the scores of the same ideal tree. -/
theorem bulkTrialAt_eq_decorated (n K : ℕ) (hK : K ≤ n+1) (x : V.Interior (M) core')
    (tree : IdealDecoratedTree d (n+1)) (h : MatchedDecorated (N) (a) p axis (n+1) x none tree) :
    bulkTrialAt V (M) core' s axis (p : ℝ) K x.val =
        idealDecoratedEnergy p axis n K hK tree ∧
      remaining (N) (a) K x = (d : ℝ) *
        idealRootScore p axis K (IdealDecoratedTree.level (n+1) K hK tree) := by
  have hreg (e : Outgoing (N) x) : e.val ∈ (N).regularEdges := by
    obtain ⟨φ,hφ⟩ := h
    obtain ⟨_,y,hy,_⟩ := hφ e
    simp [regularEdges,e.property,hy]
  rw [bulkTrialAt_eq_outgoing_root V (M) core' s axis (p : ℝ) K x hreg]
  exact rootEnergy_residual_eq_decorated_of_matched (N) (a) p axis n K hK x tree h

end LabelledScan

end CutVolume

end LorentzMirror.Affine
