module

public import Lorentz.Transport.ContactResponse

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

private theorem contactSpoke_successor (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (p : Pairing) (e : WireEnd inside (insert x active)) (d : Direction)
    (h : e.other ω = contactSpoke x hx d) :
    (contactSpoke (active := active) x hx (p.mate d)).dart = successor (switch ω x p) (e.lastDart ω) := by
  have ht : (e.lastDart ω).head = x :=
    congrArg (fun a : WireEnd inside (insert x active) ↦ a.dart.tail) h
  have hd : (e.lastDart ω).direction.opposite = d :=
    congrArg (fun a : WireEnd inside (insert x active) ↦ a.dart.direction) h
  apply Dart.ext ht.symm
  change p.mate d = (switch ω x p (e.lastDart ω).head).mate (e.lastDart ω).direction.opposite
  rw [ht, switch_at, hd]

private theorem portPartition (p : Pairing) (a c : Direction)
    (hne : a ≠ c) (hsep : p.mate a ≠ c) (d : Direction) :
    d = a ∨ d = p.mate a ∨ d = c ∨ d = p.mate c := by
  cases p <;> cases a <;> cases c <;> cases d <;>
    simp_all [Pairing.mate, Direction.opposite]

private theorem portSwitch_return (old p : Pairing) (d : Direction) (h : p.mate d ≠ old.mate d) :
    p.mate (old.mate (p.mate d)) = old.mate d := by
  cases old <;> cases p <;> cases d <;> simp_all [Pairing.mate, Direction.opposite]

/-- Once the two circuit spokes have outer ends, the other passage
either has two outer ends or is one closed wire in the temporary cut. -/
theorem contact_open_or_closed (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c)
    (ha : ((contactSpoke (active := active) x hx a).other ω).dart.tail ≠ x)
    (hb : ((contactSpoke (active := active) x hx ((ω x).mate a)).other ω).dart.tail ≠ x) :
    ContactOpenSpokes (active := active) ω x hx ∨
      (contactSpoke (active := active) x hx c).other ω = contactSpoke x hx ((ω x).mate c) := by
  let p := ω x
  let spoke := contactSpoke (active := active) x hx
  by_cases h : ContactOpenSpokes (active := active) ω x hx
  · exact Or.inl h
  · right
    unfold ContactOpenSpokes at h
    push_neg at h
    obtain ⟨d,hd⟩ := h
    let e := ((spoke d).other ω).dart.direction
    have hde : (spoke d).other ω = spoke e := (contactSpoke_of_tail x hx _ hd).symm
    have hed : (spoke e).other ω = spoke d :=
      (congrArg (fun f : WireEnd inside (insert x active) ↦ f.other ω) hde).symm.trans
        (WireEnd.other_other (spoke d) ω)
    have he : ((spoke e).other ω).dart.tail = x := congrArg
      (fun f : WireEnd inside (insert x active) ↦ f.dart.tail) hed
    have hne' : d ≠ e := fun hEq ↦ (spoke d).other_ne_self ω (hEq ▸ hde)
    have hremaining (f : Direction) (hf : ((spoke f).other ω).dart.tail = x) :
        f = c ∨ f = p.mate c := by
      rcases portPartition p a c hne hsep f with rfl | rfl | hl | hr
      · exact (ha hf).elim
      · exact (hb hf).elim
      · exact Or.inl hl
      · exact Or.inr hr
    rcases hremaining d hd with hd' | hd' <;> rcases hremaining e he with he' | he'
    · exact (hne' (hd'.trans he'.symm)).elim
    · simpa only [hd', he'] using hde
    · simpa only [hd', he'] using hed
    · exact (hne' (hd'.trans he'.symm)).elim

/-- With a closed zero-active second passage, either insertion preserves
every ordinary endpoint matching. The hypothesis names the closed cut
wire and the two stopped ends of the circuit passage. -/
theorem contactClosed_other_eq (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c)
    (ha : ((contactSpoke (active := active) x hx a).other ω).dart.tail ≠ x)
    (hb : ((contactSpoke (active := active) x hx ((ω x).mate a)).other ω).dart.tail ≠ x)
    (hclosed : (contactSpoke (active := active) x hx c).other ω = contactSpoke x hx ((ω x).mate c))
    (p : Pairing) (e : WireEnd inside active) : e.other (switch ω x p) = e.other ω := by
  let old := ω x
  let port := contactSpoke (active := active) x hx
  let start := cutContactEnd x e
  have hsurvive (d : Direction) (hd : d = a ∨ d = old.mate a) :
      ((port d).other ω).dart.tail ≠ x := by
    rcases hd with rfl | rfl
    · exact ha
    · exact hb
  have hclosed' : (port (old.mate c)).other ω = port c := by
    exact (congrArg (fun f : WireEnd inside (insert x active) ↦ f.other ω) hclosed).symm.trans
      (WireEnd.other_other (port c) ω)
  have hcutclosed (d : Direction) (hd : d ≠ a) (hd' : d ≠ old.mate a) :
      (port d).other ω = port (old.mate d) := by
    rcases portPartition old a c hne hsep d with h | h | rfl | rfl
    · exact (hd h).elim
    · exact (hd' h).elim
    · exact hclosed
    · simpa only [Pairing.mate_mate] using hclosed'
  have htail := cutContactEnd_tail_ne x hx hnot e
  by_cases hh : (start.lastDart ω).head = x
  · obtain ⟨d, hd⟩ := (cutContactEnd_hits_iff ω x hx e).mp hh
    have hd' : (port d).other ω = start := by
      exact (congrArg (fun f : WireEnd inside (insert x active) ↦ f.other ω) hd).symm.trans
        (WireEnd.other_other start ω)
    have hmain : d = a ∨ d = old.mate a := by
      by_contra! hfalse
      have hc := hcutclosed d hfalse.1 hfalse.2
      exact htail (congrArg (fun f : WireEnd inside (insert x active) ↦ f.dart.tail) (hd'.symm.trans hc))
    have hmate : old.mate d = a ∨ old.mate d = old.mate a := by
      rcases hmain with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (old.mate_mate a)
    have hmateSurv := hsurvive _ hmate
    have hexit (p' : Pairing) (hp' : p'.mate d = old.mate d) :
        e.other (switch ω x p') = uncutContactEnd x ((port (old.mate d)).other ω) hmateSurv := by
      have hsucc := contactSpoke_successor ω x hx p' start d hd
      rw [hp'] at hsucc
      have he := contactWire_reconnect ω x hx hnot p' start (port (old.mate d)) htail hh hsucc hmateSurv
      dsimp only at he
      rw [← uncutContactEnd_eq_cast x hnot, ← uncutContactEnd_eq_cast x hnot,
        uncutContactEnd_cut] at he
      exact he
    have hself : switch ω x old = ω := by
      funext y
      by_cases hy : y = x
      · subst y
        simp [switch,old]
      · simp [switch,hy]
    have hold := hexit old rfl
    rw [hself] at hold
    by_cases he : p.mate d = old.mate d
    · exact (hexit p he).trans hold.symm
    · have hnotd : p.mate d ≠ d := p.mate_ne d
      have hnePorts : p.mate d ≠ a ∧ p.mate d ≠ old.mate a := by
        rcases hmain with rfl | rfl
        · exact ⟨hnotd,he⟩
        · exact ⟨fun h ↦ he (h.trans (old.mate_mate a).symm),hnotd⟩
      have hloop := hcutclosed _ hnePorts.1 hnePorts.2
      have hloopTail : ((port (p.mate d)).lastDart ω).head = x :=
        congrArg (fun f : WireEnd inside (insert x active) ↦ f.dart.tail) hloop
      have hsucc₁ := contactSpoke_successor ω x hx p start d hd
      have hsucc₂ := contactSpoke_successor ω x hx p (port (p.mate d)) (old.mate (p.mate d)) hloop
      rw [portSwitch_return old p d he] at hsucc₂
      have hn := contactWire_reconnect_loop ω x hx hnot p start (port (p.mate d))
        (port (old.mate d)) htail hh hsucc₁ hloopTail hsucc₂ hmateSurv
      dsimp only at hn
      rw [← uncutContactEnd_eq_cast x hnot, ← uncutContactEnd_eq_cast x hnot,
        uncutContactEnd_cut] at hn
      exact hn.trans hold.symm
  · have h := contactWire_unchanged ω x hx hnot p start htail hh
    dsimp only at h
    rwa [← uncutContactEnd_eq_cast x hnot, uncutContactEnd_cut] at h

private abbrev EndIndex (inside active : Finset Vertex) := Fin (Nat.card (WireEnd inside active))

private theorem otherIndex_congr_matching {ω η : Config}
    (h : ∀ e : WireEnd inside active, e.other ω = e.other η) :
    otherIndex (inside := inside) (active := active) ω = otherIndex η := by
  funext i
  unfold otherIndex
  rw [h]

private theorem responseEnergy_congr_matching (geo : Geometry) (axis : Bool) (ω η : Config)
    (h : ∀ e : WireEnd inside active, e.other ω = e.other η)
    (u : ResponseVertex geo inside active → ℝ) :
    energy (responseGraph geo axis ω) u = energy (responseGraph geo axis η) u := by
  let en (o : EndIndex inside active → EndIndex inside active) : ℝ :=
    let loc (e : OrderedWire o) (b : Bool) :=
      endVertex ((endIndex inside active).symm (incidenceEnd o (e,b)))
    let block : Graph (ResponseVertex geo inside active) (OrderedWire o × Fin 3) :=
      fun (e,i) ↦ if i = 0 then Wire.unit (.inl (loc e false)) (.inl (loc e true))
        else if i = 1 then responsePenalty geo axis (loc e false) else responsePenalty geo axis (loc e true)
    energy ((block.join (responseGridWire geo axis)).join (responseConnection geo)) u
  change en (otherIndex ω) = en (otherIndex η)
  rw [otherIndex_congr_matching h]

private theorem activeStar_congr_matching (ω η : Config)
    (h : ∀ e : WireEnd inside active, e.other ω = e.other η)
    (u : LabelVertex inside active → ℝ) (k : Active inside active) :
    activeStar ω u k = activeStar η u k := by
  let star (o : EndIndex inside active → EndIndex inside active) : ℝ :=
    let loc (e : OrderedWire o) (b : Bool) :=
      endVertex ((endIndex inside active).symm (incidenceEnd o (e,b)))
    ∑ e : OrderedWire o, (
      (if loc e false = .inl k then (u (.inl (loc e false)) - u (.inl (loc e true))) ^ 2 else 0) +
      (if loc e true = .inl k then (u (.inl (loc e false)) - u (.inl (loc e true))) ^ 2 else 0))
  change star (otherIndex ω) = star (otherIndex η)
  rw [otherIndex_congr_matching h]

theorem physicalMinimizer_star_congr_matching (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak)
    (ω η : Config) (h : ∀ e : WireEnd inside active, e.other ω = e.other η)
    (k : Active inside active) :
    activeStar ω (minimizer geo axis ω) k = activeStar η (minimizer geo axis η) k := by
  let G := responseGraph (inside := inside) (active := active) geo axis ω
  let H := responseGraph (inside := inside) (active := active) geo axis η
  let u : ResponseVertex geo inside active → ℝ := minimizer geo axis ω ∘ responseVertexLabel geo
  let v : ResponseVertex geo inside active → ℝ := minimizer geo axis η ∘ responseVertexLabel geo
  have hu : IsHarmonic G u := responseGraph_minimizer_harmonic geo axis ω
  have hv : IsHarmonic H v := responseGraph_minimizer_harmonic geo axis η
  have henergy : energy G v = energy G u := by
    apply le_antisymm _ ((harmonic_iff_minimizes G u).mp hu v)
    rw [responseEnergy_congr_matching geo axis ω η h v, responseEnergy_congr_matching geo axis ω η h u]
    exact (harmonic_iff_minimizes H v).mp hv u
  have hzero := energy_sub_minimum G hu v
  rw [henergy, sub_self] at hzero
  have hu_eq_v := (responseGraph_isGrounded geo axis ω hweak) _ hzero.symm
  have hends (w : ExposedVertex inside active) :
      minimizer geo axis ω (.inl w) = minimizer geo axis η (.inl w) := by
    have hvw := congrFun hu_eq_v (.inl w)
    change minimizer geo axis η (.inl w) - minimizer geo axis ω (.inl w) = 0 at hvw
    exact (sub_eq_zero.mp hvw).symm
  rw [activeStar_congr_matching ω η h]
  unfold activeStar stepSq
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  rw [hends (headVertex η e), hends (tailVertex η e)]

/-- A zero-active closed second passage has precisely the same
minimizing stars after either physical splice. -/
theorem contactClosed_arc_stars (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c)
    (ha : ((contactSpoke (active := active) x hx a).other ω).dart.tail ≠ x)
    (hb : ((contactSpoke (active := active) x hx ((ω x).mate a)).other ω).dart.tail ≠ x)
    (hclosed : (contactSpoke (active := active) x hx c).other ω = contactSpoke x hx ((ω x).mate c))
    (p : Pairing) (P : Finset (Active inside active)) :
    (∑ k ∈ P, activeStar ω (minimizer geo axis ω) k) =
      ∑ k ∈ P, activeStar (switch ω x p) (minimizer geo axis (switch ω x p)) k := by
  exact Finset.sum_congr rfl fun k _ ↦ physicalMinimizer_star_congr_matching geo axis hweak ω _
    (fun e ↦ (contactClosed_other_eq ω x hx hnot a c hne hsep ha hb hclosed p e).symm) k

end Lorentz.Transport
