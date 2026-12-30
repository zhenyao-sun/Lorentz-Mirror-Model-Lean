module

public import Lorentz.RootedClippedCount
public import Lorentz.RouteJoint

@[expose] public section

namespace Lorentz.Geometry

open Surgery Function
open scoped Classical

/-- The two window darts remain on the boundary of the rooted square
when a path is first produced in the union of its leg cuts. The lift
keeps the entire physical trace, including both boundary darts. -/
theorem rootedClippedRoute_lift {small : Finset Vertex} {r : ℕ}
    (hsmall : small ⊆ square 0 r) (ω : Config) (g : Fin 9)
    (a : CutStub small) (hu : a.dart.tail ∉ square 0 r)
    (hv : (reverseStub a ω).dart.tail ∉ square 0 r)
    (hL : rootedClippedTopWindow r g true a.dart)
    (hR : rootedClippedTopWindow r g false (reverseStub a ω).dart)
    (hTube : ∀ p ∈ LocalCounts.tracePoints (PackingExits.cutSquare 0 r) (a.trace ω),
      rootedUTube (Exposure.entranceGapCoordinate g)
        (rootedClipNormalize r p).1 (rootedClipNormalize r p).2) :
    RootedClippedRoute r ω g (liftCutStub hsmall a hu) := by
  let b := liftCutStub hsmall a hu
  let d := (reverseStub a ω).dart.reverse
  have hd : (a.trace ω).getLast? = some d := terminal_last?_eq_reverseStub ω a
  have hdo : d.head ∉ square 0 r := by simpa only [d,Dart.head_reverse] using hv
  have htrace : b.trace ω = a.trace ω := liftCutStub_trace_eq hsmall a hu ω d hd hdo
  have hrev : (reverseStub b ω).dart = (reverseStub a ω).dart := by
    have hb := terminal_last?_eq_reverseStub ω b
    rw [htrace,hd,Option.some.injEq] at hb
    simpa only [d,Dart.reverse_reverse] using congrArg Dart.reverse hb.symm
  refine ⟨hL,?_,?_⟩
  · simpa only [b,← hrev] using hR
  · simpa only [b,← htrace] using hTube

/-- No two starts of a producing subcut collapse when lifted to the
rooted square. The inherited clipped window test supplies one
orientation per physical path. -/
theorem rootedClippedPaths_card_ge_of_subcut {small : Finset Vertex} {r : ℕ}
    (hsmall : small ⊆ square 0 r) (ω : Config) (g : Fin 9) (P : Finset (CutStub small))
    (hWindows : ∀ a ∈ P,
      a.dart.tail ∉ square 0 r ∧ (reverseStub a ω).dart.tail ∉ square 0 r ∧
      rootedClippedTopWindow r g true a.dart ∧
      rootedClippedTopWindow r g false (reverseStub a ω).dart)
    (hTube : ∀ a ∈ P, ∀ p ∈ LocalCounts.tracePoints (PackingExits.cutSquare 0 r) (a.trace ω),
      rootedUTube (Exposure.entranceGapCoordinate g)
        (rootedClipNormalize r p).1 (rootedClipNormalize r p).2) :
    P.card ≤ (rootedClippedPaths r ω g).card := by
  let lift (a : P) := liftCutStub hsmall a.val (hWindows a.val a.property).1
  have hinj : Injective lift := by
    intro a b he
    apply Subtype.ext
    have hd := congrArg CutStub.dart he
    exact LocalCounts.stub_eq_of_dart_eq hd
  rw [rootedClippedPaths_card_eq_oriented]
  calc
    P.card = (P.attach.image lift).card := by
      rw [Finset.card_image_of_injective _ hinj,Finset.card_attach]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hu,hv,hL,hR⟩ := hWindows a.val a.property
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,rootedClippedRoute_lift hsmall ω g a.val hu hv hL hR (hTube a.val a.property)⟩

end Lorentz.Geometry
