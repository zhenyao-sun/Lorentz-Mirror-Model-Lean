module

public import Lorentz.Transport.RemovalWire
public import Lorentz.NetworkPhysicalTrace

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network.ExposedWire

variable {inside active : Finset Vertex}

private theorem other_insert_contact (ω : Config) (x : Vertex) (p : Pairing)
    (a : WireEnd inside (insert x active)) : a.other ω = a.other (switch ω x p) := by
  apply other_agree_inactive a
  intro y hy
  have hne : y ≠ x := by
    intro he
    subst y
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_self _ _)
  exact (switch_eq_of_ne ω x y p hne).symm

private theorem last_insert_contact (ω : Config) (x : Vertex) (p : Pairing)
    (a : WireEnd inside (insert x active)) : a.lastDart ω = a.lastDart (switch ω x p) := by
  have h := congrArg (fun z : WireEnd inside (insert x active) ↦ z.dart.reverse)
    (other_insert_contact ω x p a)
  change (a.lastDart ω).reverse.reverse = (a.lastDart (switch ω x p)).reverse.reverse at h
  simpa only [Dart.reverse_reverse] using h

/-- A frozen incidence with a stopped tail and head away from the cut
contact is unchanged under any of the three pairings at the contact. -/
theorem contactWire_unchanged (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (p : Pairing)
    (a : WireEnd inside (insert x active)) (ha : a.dart.tail ≠ x)
    (hend : (a.lastDart ω).head ≠ x) :
    let hmask : (insert x active).erase x = active := Finset.erase_insert hnot
    let a' : WireEnd inside active := hmask ▸ survivingWireEnd x a ha
    a'.other (switch ω x p) = a'.other ω := by
  intro hmask a'
  let η := switch ω x p
  have hhead : (a.lastDart η).head ≠ x := by rwa [← last_insert_contact ω x p a]
  have hnew := survivingWireEnd_last_eq η x hx a ha hhead
  have hold := survivingWireEnd_last_eq ω x hx a ha hend
  have hlast {mask mask' : Finset Vertex} (he : mask = mask') (z : WireEnd inside mask)
      (ω' : Config) : (he ▸ z : WireEnd inside mask').lastDart ω' = z.lastDart ω' := by
    subst mask'
    rfl
  apply WireEnd.dart_injective
  change (a'.lastDart η).reverse = (a'.lastDart ω).reverse
  dsimp only [a']
  rw [hlast hmask, hlast hmask, hnew, hold, last_insert_contact ω x p a]

/-- Cutting at the inactive contact records its four directed spokes
without reading the local pairing. Erasing the temporary contact then
reconnects each surviving outer end according to the selected pairing. -/
theorem contactWire_reconnect (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (p : Pairing)
    (a b : WireEnd inside (insert x active)) (ha : a.dart.tail ≠ x)
    (hab : (a.lastDart ω).head = x)
    (hb : b.dart = successor (switch ω x p) (a.lastDart ω))
    (hend : (b.lastDart ω).head ≠ x) :
    let hmask : (insert x active).erase x = active := Finset.erase_insert hnot
    let toActive := fun (z : WireEnd inside (insert x active)) (hz : z.dart.tail ≠ x) ↦
      hmask ▸ survivingWireEnd x z hz
    (toActive a ha).other (switch ω x p) = toActive (b.other ω) hend := by
  intro hmask toActive
  let η := switch ω x p
  have hlast := last_insert_contact (inside := inside) (active := active) ω x p
  have haa : (a.lastDart η).head = x := by rwa [← hlast a]
  have hbb : b.dart = successor η (a.lastDart η) := by rwa [← hlast a]
  have hee : (b.lastDart η).head ≠ x := by rwa [← hlast b]
  have hs := survivingWireEnd_other_splice η x hx a b ha haa hbb hee
  apply WireEnd.dart_injective
  change ((toActive a ha).other η).dart = _
  have getDart {mask mask' : Finset Vertex} (he : mask = mask') (z : WireEnd inside mask) :
      (he ▸ z : WireEnd inside mask').dart = z.dart := by subst mask'; rfl
  have commute {mask mask' : Finset Vertex} (he : mask = mask') (z : WireEnd inside mask) :
      ((he ▸ z : WireEnd inside mask').other η).dart = (z.other η).dart := by subst mask'; rfl
  dsimp only [toActive]
  rw [commute hmask, getDart hmask, hs]
  change (b.other η).dart = (b.other ω).dart
  exact congrArg (fun z : WireEnd inside (insert x active) ↦ z.dart) (other_insert_contact ω x p b).symm

/-- When the second passage at the switch has no surviving ends, the
new wire may run around that loop. The ordinary endpoint map then joins
the same pair of surviving spokes without counting the hidden loop. -/
theorem contactWire_reconnect_loop (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (p : Pairing)
    (a b c : WireEnd inside (insert x active)) (ha : a.dart.tail ≠ x)
    (hab : (a.lastDart ω).head = x) (hb : b.dart = successor (switch ω x p) (a.lastDart ω))
    (hbc : (b.lastDart ω).head = x) (hc : c.dart = successor (switch ω x p) (b.lastDart ω))
    (hend : (c.lastDart ω).head ≠ x) :
    let hmask : (insert x active).erase x = active := Finset.erase_insert hnot
    let toActive := fun (z : WireEnd inside (insert x active)) (hz : z.dart.tail ≠ x) ↦
      hmask ▸ survivingWireEnd x z hz
    (toActive a ha).other (switch ω x p) = toActive (c.other ω) hend := by
  intro hmask toActive
  let η := switch ω x p
  have hlast := last_insert_contact (inside := inside) (active := active) ω x p
  have hab' : (a.lastDart η).head = x := by rwa [← hlast a]
  have hb' : b.dart = successor η (a.lastDart η) := by rwa [← hlast a]
  have hbc' : (b.lastDart η).head = x := by rwa [← hlast b]
  have hc' : c.dart = successor η (b.lastDart η) := by rwa [← hlast b]
  have hend' : (c.lastDart η).head ≠ x := by rwa [← hlast c]
  have hreconnect := survivingWireEnd_last_splice_loop η x hx a b c ha hab' hb' hbc' hc' hend'
  have hlastCast {mask mask' : Finset Vertex} (he : mask = mask') (z : WireEnd inside mask) :
      (he ▸ z : WireEnd inside mask').lastDart η = z.lastDart η := by subst mask'; rfl
  have hdartCast {mask mask' : Finset Vertex} (he : mask = mask') (z : WireEnd inside mask) :
      (he ▸ z : WireEnd inside mask').dart = z.dart := by subst mask'; rfl
  apply WireEnd.dart_injective
  change ((toActive a ha).lastDart η).reverse = _
  dsimp only [toActive]
  rw [hlastCast hmask, hreconnect, ← hlast c, hdartCast hmask]
  rfl

end Lorentz.Transport
