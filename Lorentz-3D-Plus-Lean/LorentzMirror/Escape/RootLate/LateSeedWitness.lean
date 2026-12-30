import LorentzMirror.Escape.RootLate.PhysicalLateRoot
import LorentzMirror.Escape.RootLate.RootScheduledBound
import LorentzMirror.Escape.RootLate.ShortRootPhysicalBlock

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

/-- A certified eligible seed in the uninterrupted final interior
interval supplies the actual witness for the two-hit estimate. -/
theorem lateSeedWitness (Q : LongRootBox d B) (hd : 3 ≤ d) (η : MarkedEnvironment d)
    (hv : ValidMarks η) (p : ℝ) (seed finish markCap M K : ℕ)
    (hexterior : ∀ z ∉ gridRegion Q.low Q.sign B, Q.exterior z = matchingField η z)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ Q.hi-Q.lo)
    (hel : η ∈ linkedSeedEligible Q.links Q.start seed)
    (hsuccess : η ∈ certifiedTrialSuccessAt _ (by omega : 2 ≤ d)
      Q.exterior Q.keep Q.start seed Q.lo Q.hi p)
    (hfinish : 0 < finish) (hM : seed+finish < M)
    (hinside : let T := linkedPhysicalClock (gridRegion Q.low Q.sign B) η Q.exterior Q.keep Q.start
      ∀ t ≤ finish, (nextIncoming (matchingField η) Q.root (T seed+t)).1 ∈ gridRegion Q.low Q.sign B)
    (hroot : let T := linkedPhysicalClock (gridRegion Q.low Q.sign B) η Q.exterior Q.keep Q.start
      (stateAt (matchingField η) Q.root (T seed+finish+1)).1 = 0)
    (hlive : ∀ t ≤ finish, η ∈ cappedRootLive _ Q.links Q.start (seed+t) markCap)
    (hcap : ((Finset.range M).filter fun j => η ∈ cappedRootLive _ Q.links Q.start j markCap ∩
      linkedCoincidence Q.links Q.start markCap j).card ≤ K) :
    η ∈ successfulInteriorRootWindow Q.links Q.start hd markCap M K
      (fun j => cappedRootLive _ Q.links Q.start j markCap) := by
  let region := gridRegion Q.low Q.sign B
  let T := linkedPhysicalClock region η Q.exterior Q.keep Q.start
  let ω := matchingField η
  have hs : outState region Q.start = nextIncoming ω Q.root 0 := by
    simpa [nextIncoming] using Q.rootBond
  have hc := (certifiedTrialSuccessAt_iff region (by omega : 2 ≤ d) Q.exterior Q.keep
    Q.keepsInterior Q.start Q.root seed Q.lo Q.hi p Q.coordinateBox Q.rootBond hwidth η hv).mp hsuccess
  obtain ⟨a,b,axis,len,hpos,ha,haxis,_,_,_,hlen,htrial,_,_,_⟩ :=
    linkedTrialSuccessAt_physical region (by omega : 2 ≤ d) η hv Q.exterior Q.keep Q.keepsInterior
      Q.start Q.root seed Q.lo Q.hi p Q.coordinateBox hexterior hs hwidth hc
  let first : Fin d := ⟨0,by omega⟩
  let x := a.1.val
  let forward := fartherAxisSigns axis Q.lo Q.hi x
  let v := trialPort axis forward first
  let old := insert x (insert (0 : Site d) (linkedKnownMarks Q.links Q.start η seed))
  have haxis' : axis first ≠ a.2.1 := by
    intro he
    apply (show first ≠ (⟨d-1,by omega⟩ : Fin d) from fun h => by
      have hz := congrArg Fin.val h
      change 0 = d-1 at hz
      omega)
    apply axis.injective
    rw [he,haxis,Equiv.swap_apply_left]
  obtain ⟨c,hc',_,_,_,hel'⟩ := hel
  have hca : c = a := Option.some.inj (hc'.symm.trans ha)
  subst c
  have hline : ∀ z ∈ old, (∀ i ≠ axis first, z i = x i) → z = x := by
    intro z hz hcol
    rcases Finset.mem_insert.mp hz with h | h
    · exact h
    exfalso
    apply hel' z h (axis first) haxis'
    intro i hi
    change i ≠ axis first at hi
    have he := hcol i hi
    change x i = Function.update z (axis first) 0 i
    rw [Function.update_of_ne hi]
    exact he.symm
  have hcoord : ∀ z ∈ old, z (axis first) ≠ seedEndpoint x axis forward len (axis first) := by
    intro z hz he
    have hl := (Finset.mem_filter.mp (hlen first)).2
    change x (axis first) + signedOffset (forward first) (len first) ∉
      forbiddenCoordinates _ _ _ _ at hl
    have hf : seedEndpoint x axis forward len (axis first) =
        x (axis first) + signedOffset (forward first) (len first) := by
      simp [seedEndpoint,signedOffset]
    apply hl
    rw [← hf,← he]
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ h))
  let pre := reverseState (outState region a)
  have hpre : pre = stateAt ω Q.root (T seed) := by
    have he := (linkedPhysicalClock_spec region η Q.exterior Q.keep Q.start Q.root hexterior hs seed a ha).1
    exact (congrArg reverseState he).trans (reverseState_reverseState _)
  have him (t : ℕ) (ht : t ≤ finish) : (nextIncoming ω pre t).1 ∈ region := by
    rw [hpre,nextIncoming,← Retention.stateAt_add]
    exact hinside t ht
  have hport : (η x).2 a.2 = v := by
    have h := htrial.1.2
    rwa [Port.opposite_opposite] at h
  have htrace := linked_interior_from_seed region η Q.exterior hexterior Q.keep Q.keepsInterior
    Q.start a seed finish ha him
  change ∀ t ≤ finish, ∃ z, linkedState Q.links Q.start η (seed+t) = some z ∧
    z.1.val = (walk (x,(η x).2 a.2) η t).1 ∧
      (0 < t → z.2.1 = (walk (x,(η x).2 a.2) η (t-1)).2.1) at htrace
  rw [hport] at htrace
  have hout : stateAt ω pre 1 = (x,v) := by
    change ((reverseState pre).1,(η (reverseState pre).1).2 (reverseState pre).2) = _
    rw [show reverseState pre = outState region a from reverseState_reverseState _]
    exact Prod.ext rfl hport
  have hclose : (walk (x,v) η finish).1 = 0 := by
    change (stateAt ω (x,v) finish).1 = 0
    rw [← hout,← Retention.stateAt_add,hpre,← Retention.stateAt_add]
    change (stateAt ω Q.root (T seed+finish+1)).1 = 0 at hroot
    rw [show T seed + (1 + finish) = T seed + finish + 1 by omega]
    exact hroot
  exact ⟨hv,hcap,a,axis,forward,len,hpos,seed,finish,hfinish,hM,htrial,hline,hcoord,
    htrace,hclose,fun t ht => (hlive t ht).2.2,hlive⟩

end LorentzMirror.Escape.RootLate
