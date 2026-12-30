module

public import Lorentz.Transport.RealizedCircuit
public import Lorentz.RootedAnnularReplay
public import Lorentz.UniqueRay.ReleaseBoundary

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Function Surgery UniqueRay
open scoped Classical

theorem circuitTrace_signed_mem {ω : Config} {e d : Dart} (hp : Periodic ω e) :
    d ∈ circuitTrace ω e ↔ ∃ i : ℤ, orbit ω e i = d := by
  rw [mem_circuitTrace_iff hp]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by simpa only [orbit,zpow_natCast,Equiv.Perm.coe_pow] using hn⟩
  · rintro ⟨i,hi⟩
    obtain ⟨n,hn⟩ := exists_forward_time_of_periodic_orbit hp i
    exact ⟨n,hn.symm.trans hi⟩

private theorem circuitTrace_active_inj {ω : Config} {e : Dart} {active : Finset Vertex}
    (hn : (circuitActiveHeads active (circuitTrace ω e)).Nodup) :
    Set.InjOn Dart.head {d | d ∈ circuitTrace ω e ∧ d.head ∈ active} := by
  have hL : circuitActiveHeads active (circuitTrace ω e) =
      ((circuitTrace ω e).filter (fun d ↦ decide (d.head ∈ active))).map Dart.head := by
    simp [circuitActiveHeads,List.filter_map,Function.comp_def]
  rw [hL,List.nodup_map_iff_inj_on ((circuitTrace_bond_nodup ω e).of_map.filter _)] at hn
  intro d hd e he h
  exact hn _ (List.mem_filter.mpr ⟨hd.1,decide_eq_true_eq.mpr hd.2⟩)
    _ (List.mem_filter.mpr ⟨he.1,decide_eq_true_eq.mpr he.2⟩) h

private theorem circuitActiveHeads_toFinset {ω : Config} {e : Dart} {active : Finset Vertex} :
    (circuitActiveHeads active (circuitTrace ω e)).toFinset = cycleSites ω e ∩ active := by
  ext x
  simp only [List.mem_toFinset,mem_circuitActiveHeads,Finset.mem_inter,cycleSites,Finset.mem_image,
    circuitTrace,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨ha,d,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨⟨n,Finset.mem_range.mpr hn,rfl⟩,ha⟩
  · rintro ⟨⟨n,hn,rfl⟩,ha⟩
    exact ⟨ha,_,⟨n,Finset.mem_range.mp hn,rfl⟩,rfl⟩

private theorem activeHeads_unchanged_orbit {ω : Config} {e : Dart} (hp : Periodic ω e) (i : ℤ) :
    cycleSites ω (orbit ω e i) = cycleSites ω e := by
  have ho := (periodic_orbit_iff ω e i).mpr hp
  ext x
  rw [cycleSites_mem_iff_signed_tail ho,cycleSites_mem_iff_signed_tail hp]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨i+j,by simpa only [orbit_from_orbit] using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j-i,by rwa [orbit_from_orbit,show i + (j-i) = j by ring]⟩

/-- Repointing a physical cycle at its canonical representative
preserves the simple active projection and its exact length. -/
theorem transportCircuit_canonical_of_realized {ω : Config} {e : Dart} {inside active : Finset Vertex}
    (code : Dart ↪ ℕ) (cap : ℕ) (hp : Periodic ω e)
    (hcut : ∀ d ∈ circuitTrace ω e, d ∈ windowDarts inside)
    (hn : (circuitActiveHeads active (circuitTrace ω e)).Nodup)
    (hlen : 0 < (circuitActiveHeads active (circuitTrace ω e)).length)
    (hcap : (circuitActiveHeads active (circuitTrace ω e)).length ≤ cap) :
    ∃ tag ∈ transportCircuits code inside active ω cap, SameRay ω e tag ∧
      (circuitActiveHeads active (circuitTrace ω tag)).toFinset =
        (circuitActiveHeads active (circuitTrace ω e)).toFinset := by
  classical
  have hex : ∃ n : ℕ, ∃ tag : Dart, SameRay ω e tag ∧ code tag = n :=
    ⟨code e,e,⟨0,Or.inl (by simp [orbit])⟩,rfl⟩
  obtain ⟨tag,hr,hcode⟩ := Nat.find_spec hex
  have himin : ∀ d : Dart, SameRay ω tag d → code tag ≤ code d := by
    intro d hd
    rw [hcode]
    exact Nat.find_min' hex ⟨d,hr.trans hd,rfl⟩
  have htag : Periodic ω tag := by
    obtain ⟨i,hi | hi⟩ := hr
    · exact hi ▸ (periodic_orbit_iff ω e i).mpr hp
    · exact (periodic_reverse ω tag).mp (hi ▸ (periodic_orbit_iff ω e i).mpr hp)
  have hrep : CircuitRepresentative code ω tag := ⟨htag,himin⟩
  have hsites : cycleSites ω tag = cycleSites ω e := by
    obtain ⟨i,hi | hi⟩ := hr
    · rw [← hi]
      exact activeHeads_unchanged_orbit hp i
    · rw [← cycleSites_reverse ω tag htag,← hi]
      exact activeHeads_unchanged_orbit hp i
  have hsame : (circuitActiveHeads active (circuitTrace ω tag)).toFinset =
      (circuitActiveHeads active (circuitTrace ω e)).toFinset := by
    rw [circuitActiveHeads_toFinset,circuitActiveHeads_toFinset,hsites]
  have horiented : (∀ d ∈ circuitTrace ω tag, d ∈ circuitTrace ω e) ∨
      (∀ d ∈ circuitTrace ω tag, d.reverse ∈ circuitTrace ω e) := by
    obtain ⟨i,hi | hi⟩ := hr
    · left
      intro d hd
      obtain ⟨j,hj⟩ := (circuitTrace_signed_mem htag).mp hd
      exact (circuitTrace_signed_mem hp).mpr ⟨i+j,by rwa [← orbit_from_orbit,hi]⟩
    · right
      intro d hd
      obtain ⟨j,hj⟩ := (circuitTrace_signed_mem htag).mp hd
      have hj' := congrArg Dart.reverse hj
      rw [orbit_reverse_geometry,← hi,orbit_from_orbit] at hj'
      exact (circuitTrace_signed_mem hp).mpr ⟨i + -j,hj'⟩
  have htcut (d : Dart) (hd : d ∈ circuitTrace ω tag) : d ∈ windowDarts inside := by
    rcases horiented with h | h
    · exact hcut _ (h d hd)
    · have hc := (mem_windowDarts _ _).mp (hcut _ (h d hd))
      exact (mem_windowDarts _ _).mpr ⟨by simpa only [Dart.head_reverse] using hc.2,hc.1⟩
  have hnewInj : Set.InjOn Dart.head {d | d ∈ circuitTrace ω tag ∧ d.head ∈ active} := by
    intro d hd q hq hdq
    rcases horiented with h | h
    · exact circuitTrace_active_inj hn ⟨h d hd.1,hd.2⟩ ⟨h q hq.1,hq.2⟩ hdq
    · let prior (x : Dart) := (successor ω).symm x.reverse
      have hprior (x : Dart) (hx : x ∈ circuitTrace ω tag) :
          prior x ∈ circuitTrace ω e ∧ (prior x).head = x.head := by
        have hd := (circuitTrace_signed_mem hp).mp (h x hx)
        obtain ⟨j,hj⟩ := hd
        have hstep : successor ω (orbit ω e (j-1)) = x.reverse := by
          rw [← orbit_add_one,sub_add_cancel,hj]
        have heq : prior x = orbit ω e (j-1) := by
          apply (successor ω).injective
          simpa [prior] using hstep.symm
        exact ⟨(circuitTrace_signed_mem hp).mpr ⟨j-1,heq.symm⟩,
          by rw [← successor_tail ω]; simp [prior,Dart.reverse]⟩
      have hpd := hprior d hd.1
      have hpq := hprior q hq.1
      have he := circuitTrace_active_inj hn ⟨hpd.1,hpd.2.symm ▸ hd.2⟩
        ⟨hpq.1,hpq.2.symm ▸ hq.2⟩ (by rw [hpd.2,hpq.2,hdq])
      have he' := congrArg (fun x ↦ (successor ω x).reverse) he
      simpa [prior] using he'
  have hnNew : (circuitActiveHeads active (circuitTrace ω tag)).Nodup := by
    rw [show circuitActiveHeads active (circuitTrace ω tag) =
      ((circuitTrace ω tag).filter (fun d ↦ decide (d.head ∈ active))).map Dart.head by
        simp [circuitActiveHeads,List.filter_map,Function.comp_def],
      List.nodup_map_iff_inj_on ((circuitTrace_bond_nodup ω tag).of_map.filter _)]
    intro d hd e he heq
    have hcond f (hf : f ∈ (circuitTrace ω tag).filter (fun d ↦ decide (d.head ∈ active))) :
        f ∈ circuitTrace ω tag ∧ f.head ∈ active := by simpa only [List.mem_filter,decide_eq_true_eq] using hf
    exact hnewInj (hcond d hd) (hcond e he) heq
  have hlenNew : (circuitActiveHeads active (circuitTrace ω tag)).length =
      (circuitActiveHeads active (circuitTrace ω e)).length := by
    rw [← List.toFinset_card_of_nodup hnNew,← List.toFinset_card_of_nodup hn,hsame]
  have htmem : tag ∈ circuitTrace ω tag := (mem_circuitTrace_iff htag).mpr ⟨0,rfl⟩
  exact ⟨tag,Finset.mem_filter.mpr ⟨htcut _ htmem,hrep,htcut,hnNew,hlenNew.symm ▸ hlen,
    hlenNew.symm ▸ hcap⟩,hr,hsame⟩

end Lorentz.Transport
