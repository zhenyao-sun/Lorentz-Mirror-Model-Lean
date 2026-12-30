module

public import Lorentz.Transport.RemovalTrialCosts

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

private theorem loopRemoval_partner_cases (p : Fin 3) (a b i j : Fin 4)
    (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j) :
    partner p a = b ∨ (partner p a = i ∧ partner p j = b) ∨
      (partner p a = j ∧ partner p i = b) := by
  revert p a b i j
  decide

/-- In the one-loop case, the physical surviving wire connects the two
nonloop spokes. If the pairing sends it along the loop first, the same
ordinary wire is recovered after that additional inactive excursion. -/
theorem removalLoop_splice_two_ends (ω : Config) (x : Active inside active)
    (a b i j : Fin 4) (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j)
    (ha : (exterior ω).arrive (spoke ω x a) ≠ .inl x)
    (hb : (exterior ω).arrive (spoke ω x b) ≠ .inl x)
    (hloop : (activeEnd x (directionIndex i)).other ω = activeEnd x (directionIndex j))
    (p : Fin 3) :
    let η := switch ω x.val (pairingColor p)
    (survivingWireEnd x.val ((activeEnd x (directionIndex a)).other ω)
        (removalSpokeEnd_survives ω x a ha)).other η =
      survivingWireEnd x.val ((activeEnd x (directionIndex b)).other ω)
        (removalSpokeEnd_survives ω x b hb) := by
  intro η
  let port (d : Fin 4) := activeEnd x (directionIndex d)
  let start := (port a).other ω
  let finish := port b
  have hsame (d : WireEnd inside active) : d.other η = d.other ω := by
    apply other_agree_inactive
    intro y hy
    have hne : y ≠ x.val := fun he ↦
      (Finset.mem_sdiff.mp hy).2 (he.symm ▸ (Finset.mem_inter.mp x.property).2)
    exact switch_eq_of_ne ω x.val y _ hne
  have hback : (port j).other ω = port i :=
    (congrArg (fun z : WireEnd inside active ↦ z.other ω) hloop).symm.trans (WireEnd.other_other _ _)
  have hstart : start.other η = port a :=
    (hsame start).trans (WireEnd.other_other (port a) ω)
  have hhead : (start.lastDart η).head = x.val :=
    congrArg (fun e : WireEnd inside active ↦ e.dart.tail) hstart
  have htail := removalSpokeEnd_survives ω x a ha
  have hfinish : (finish.lastDart η).head ≠ x.val := by
    change (finish.other η).dart.tail ≠ x.val
    rw [hsame finish]
    exact removalSpokeEnd_survives ω x b hb
  have hsucc (e : WireEnd inside active) (d : Fin 4) (he : e.other η = port d) :
      (port (partner p d)).dart = successor η (e.lastDart η) := by
    have hx' : (e.lastDart η).head = x.val :=
      congrArg (fun z : WireEnd inside active ↦ z.dart.tail) he
    have hdir : (e.lastDart η).direction.opposite = directionIndex d :=
      congrArg (fun z : WireEnd inside active ↦ z.dart.direction) he
    apply Dart.ext hx'.symm
    change directionIndex (partner p d) =
      (switch ω x.val (pairingColor p) (e.lastDart η).head).mate (e.lastDart η).direction.opposite
    rw [hdir,hx',switch_at,direction_partner]
  have hEnd (e : WireEnd inside active) (h : e.dart.tail ≠ x.val)
      (he : (survivingWireEnd x.val e h).other η = survivingWireEnd x.val (finish.other η) hfinish) :
      (survivingWireEnd x.val e h).other η =
        survivingWireEnd x.val (finish.other ω) (removalSpokeEnd_survives ω x b hb) := by
    rw [he]
    apply WireEnd.dart_injective
    change (finish.other η).dart = (finish.other ω).dart
    exact congrArg WireEnd.dart (hsame finish)
  have hxI : (port i).other η = port j := (hsame (port i)).trans hloop
  have hxJ : (port j).other η = port i := (hsame (port j)).trans hback
  obtain h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := loopRemoval_partner_cases p a b i j hab hai haj hbi hbj hij
  · have hA : finish.dart = successor η (start.lastDart η) := by
      have he := hsucc start a hstart
      rwa [h] at he
    exact hEnd start htail (survivingWireEnd_other_splice η _ (Finset.mem_inter.mp x.property).1
      start finish htail hhead hA hfinish)
  · have hI : (port i).dart = successor η (start.lastDart η) := h₁ ▸ hsucc start a hstart
    have hB : finish.dart = successor η ((port i).lastDart η) := by
      have he := hsucc (port i) j hxI
      rwa [h₂] at he
    have hXi : ((port i).lastDart η).head = x.val :=
      congrArg (fun e : WireEnd inside active ↦ e.dart.tail) hxI
    apply hEnd start htail
    apply WireEnd.dart_injective
    change ((survivingWireEnd x.val start htail).lastDart η).reverse = (finish.lastDart η).reverse
    exact congrArg Dart.reverse (survivingWireEnd_last_splice_loop η _ (Finset.mem_inter.mp x.property).1
      start (port i) finish htail hhead hI hXi hB hfinish)
  · have hJ : (port j).dart = successor η (start.lastDart η) := h₁ ▸ hsucc start a hstart
    have hB : finish.dart = successor η ((port j).lastDart η) := by
      have he := hsucc (port j) i hxJ
      rwa [h₂] at he
    have hXj : ((port j).lastDart η).head = x.val :=
      congrArg (fun e : WireEnd inside active ↦ e.dart.tail) hxJ
    apply hEnd start htail
    apply WireEnd.dart_injective
    change ((survivingWireEnd x.val start htail).lastDart η).reverse = (finish.lastDart η).reverse
    exact congrArg Dart.reverse (survivingWireEnd_last_splice_loop η _ (Finset.mem_inter.mp x.property).1
      start (port j) finish htail hhead hJ hXj hB hfinish)

end Lorentz.Transport
