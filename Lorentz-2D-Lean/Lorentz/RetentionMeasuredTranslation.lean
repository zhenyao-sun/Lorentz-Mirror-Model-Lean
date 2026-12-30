module

public import Lorentz.RetentionMeasuredBridge

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

private theorem translate_neg_cancel (v : Vertex) (e : Dart) :
    (e.translate v).translate (-v) = e := by
  apply Dart.ext
  · change e.tail + v + -v = e.tail
    abel
  · rfl

private theorem translate_neg_surjective (v : Vertex) :
    Surjective (Dart.translate v) := by
  intro e
  exact ⟨e.translate (-v),by simpa only [neg_neg] using translate_neg_cancel (-v) e⟩

private theorem sameTrajectory_translate_iff (ω : Config) (e d : Dart) (v : Vertex) :
    SameTrajectory ω (e.translate v) (d.translate v) ↔
      SameTrajectory (translateConfig v ω) e d := by
  simp only [sameTrajectory_iff_orbit, ← orbit_translate_commute,
    translated_dart_reverse, (translated_dart_injective v).eq_iff]

private theorem closedBondTrail_translate_bonds (C : ClosedBondTrail) (v : Vertex) :
    (C.translate v).bonds = C.bonds.image (Finset.image (Dart.translate v)) := by
  ext b
  change b ∈ ((C.darts.map (Dart.translate v)).map Dart.bond).toFinset ↔
    b ∈ (C.darts.map Dart.bond).toFinset.image (Finset.image (Dart.translate v))
  simp only [List.map_map, List.mem_toFinset,
    List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨d.bond,⟨d,hd,rfl⟩,?_⟩
    simp [Dart.bond,translated_dart_reverse]
  · rintro ⟨_,⟨d,hd,rfl⟩,rfl⟩
    exact ⟨d,hd,by simp [Dart.bond,translated_dart_reverse]⟩

private theorem translated_ofPeriodic_bonds (ω : Config) (v : Vertex) (e : Dart)
    (he : Periodic (translateConfig v ω) e) :
    ((ClosedBondTrail.ofPeriodic (translateConfig v ω) e he).translate v).bonds =
      (ClosedBondTrail.ofPeriodic ω (e.translate v) ((periodic_translate_iff ω e v).mp he)).bonds := by
  ext b
  have hr (d : Dart) :
      (d.translate v).bond ∈ ((ClosedBondTrail.ofPeriodic (translateConfig v ω) e he).translate v).bonds ↔
      d.bond ∈ (ClosedBondTrail.ofPeriodic (translateConfig v ω) e he).bonds := by
    simp only [closedBondTrail_translate_bonds,Finset.mem_image]
    constructor
    · rintro ⟨B,hB,h⟩
      have h' : Finset.image (Dart.translate v) d.bond = (d.translate v).bond := by
        simp [Dart.bond,translated_dart_reverse]
      rw [← h'] at h
      exact (Finset.image_injective (translated_dart_injective v) h) ▸ hB
    · intro hd
      exact ⟨d.bond,hd,by simp [Dart.bond,translated_dart_reverse]⟩
  by_cases hb : ∃ d : Dart, d.bond = b
  · obtain ⟨d,rfl⟩ := hb
    obtain ⟨a,rfl⟩ := translate_neg_surjective v d
    rw [hr, physicalContour_bonds_iff he, physicalContour_bonds_iff,
      sameTrajectory_translate_iff]
  · have hn (T : ClosedBondTrail) : b ∉ T.bonds := by
      intro hm
      obtain ⟨d,_,hd⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact hb ⟨d,hd⟩
    simp [hn]

private noncomputable def translateContour (ω : Config) (v : Vertex)
    (C : PhysicalContour (translateConfig v ω)) : PhysicalContour ω :=
  ⟨C.val.image (Finset.image (Dart.translate v)), by
    obtain ⟨e,he,hC⟩ := C.property
    exact ⟨e.translate v, (periodic_translate_iff ω e v).mp he, by
      rw [← translated_ofPeriodic_bonds ω v e he, closedBondTrail_translate_bonds, hC]⟩⟩

private theorem translateContour_bijective (ω : Config) (v : Vertex) :
    Bijective (translateContour ω v) := by
  constructor
  · intro C D h
    apply Subtype.ext
    apply Finset.image_injective
      (Finset.image_injective (translated_dart_injective v))
    exact congrArg Subtype.val h
  · intro C
    obtain ⟨e,he,hC⟩ := C.property
    obtain ⟨d,rfl⟩ := translate_neg_surjective v e
    have hd := (periodic_translate_iff ω d v).mpr he
    refine ⟨⟨_,d,hd,rfl⟩,Subtype.ext ?_⟩
    change (ClosedBondTrail.ofPeriodic (translateConfig v ω) d hd).bonds.image
      (Finset.image (Dart.translate v)) = C.val
    rw [← closedBondTrail_translate_bonds, translated_ofPeriodic_bonds,hC]

theorem physicalContour_index_translate (ω : Config) (v : Vertex) (f : Vertex) :
    (∑ᶠ C : PhysicalContour ω, C.trail.index (f+v)) =
      ∑ᶠ C : PhysicalContour (translateConfig v ω), C.trail.index f := by
  symm
  apply finsum_eq_of_bijective (translateContour ω v) (translateContour_bijective ω v)
  intro C
  rw [← ClosedBondTrail.index_translate v C.trail f]
  apply closedTrail_index_congr_bonds
  rw [closedBondTrail_translate_bonds,C.trail_bonds,PhysicalContour.trail_bonds]
  rfl

/-- Carry the same retained times to the original coordinate frame. -/
def translateRetention (ω : Config) (v : Vertex) (e : Dart)
    (P : PastRetention (translateConfig v ω) e) : PastRetention ω (e.translate v) where
  time := P.time
  zero := P.zero
  decreasing := P.decreasing
  joined n := by
    rw [← orbit_translate_commute, ← orbit_translate_commute,translated_dart_head,P.joined]
    rfl

private theorem gapDarts_translate (ω : Config) (v : Vertex) (e : Dart)
    (P : PastRetention (translateConfig v ω) e) (j : ℕ) :
    (translateRetention ω v e P).gapDarts j = (P.gapDarts j).map (Dart.translate v) := by
  unfold PastRetention.gapDarts orbitIntervalDarts
  rw [List.map_ofFn]
  congr 1
  funext k
  exact (orbit_translate_commute ω e v _).symm

theorem gapIndex_translate (ω : Config) (v : Vertex) (e : Dart)
    (P : PastRetention (translateConfig v ω) e)
    (hb : Injective fun i : ℤ => (orbit (translateConfig v ω) e i).bond)
    (hb' : Injective fun i : ℤ => (orbit ω (e.translate v) i).bond)
    (f : Vertex) (j : ℕ) :
    ((translateRetention ω v e P).gapTrail hb' j).index (f+v) = (P.gapTrail hb j).index f := by
  rw [← ClosedBondTrail.index_translate v (P.gapTrail hb j) f]
  change trailFaceIndex ((translateRetention ω v e P).gapDarts j) (f+v) =
    trailFaceIndex ((P.gapDarts j).map (Dart.translate v)) (f+v)
  rw [gapDarts_translate]

def translateCuts (ω : Config) (v : Vertex) (e : Dart)
    (R : CutRetentions (translateConfig v ω) e) : CutRetentions ω (e.translate v) :=
  ⟨translateRetention ω v e R.past,
    translated_dart_reverse v e ▸ translateRetention ω v e.reverse R.future⟩

end Lorentz.UniqueRay
