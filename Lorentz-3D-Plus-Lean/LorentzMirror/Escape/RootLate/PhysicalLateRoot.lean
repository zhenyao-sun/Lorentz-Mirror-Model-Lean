import LorentzMirror.Escape.RootLate.LinkedPhysicalCover
import LorentzMirror.Escape.RootLate.RootLateScales
import LorentzMirror.Escape.RootLate.LastWindow

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

/-- A first physical root circuit kept in the enclosing box occurs at a
positive linked index. The last physical R decisions are contiguous
linked decisions in a central cell containing the radius-R cube. -/
theorem physicalLateRoot_linked (Q : LongRootBox d B) (η : MarkedEnvironment d) (hd : 0 < d)
    (hroot : Q.root = root hd)
    (hexterior : ∀ z ∉ gridRegion Q.low Q.sign B, Q.exterior z = matchingField η z)
    (N R : ℕ) (hR : 0 < R) (hRN : R < N)
    (hradius : ∀ x : Site d, (∀ i, |x i| ≤ (R : ℤ)) → x ∈ gridRegion Q.low Q.sign B)
    (hreturn : stateAt (matchingField η) Q.root N = Q.root)
    (hfirst : ∀ t, 0 < t → t < N → stateAt (matchingField η) Q.root t ≠ Q.root)
    (hkeep : ∀ t ≤ N, (stateAt (matchingField η) Q.root t).1 ∈ Q.keep) :
    let region := gridRegion Q.low Q.sign B
    let T := linkedPhysicalClock region η Q.exterior Q.keep Q.start
    ∃ n, R ≤ n ∧ linkedState Q.links Q.start η n = some Q.start ∧
      (∀ j, 0 < j → j < n → linkedState Q.links Q.start η j ≠ some Q.start) ∧
      T n = N ∧ ∀ k ≤ R, T (n-k) = N-k := by
  intro region T
  let ω := matchingField η
  have hs : outState region Q.start = nextIncoming ω Q.root 0 := by
    simpa [nextIncoming] using Q.rootBond
  have hin : nextIncoming ω Q.root N = outState region Q.start := by
    rw [nextIncoming,hreturn,Q.rootBond]
  have hk (t : ℕ) (ht : t ≤ N) : (nextIncoming ω Q.root t).1 ∈ Q.keep := by
    rcases ht.lt_or_eq with ht | rfl
    · rw [nextIncoming_physical_site]
      exact hkeep _ (by omega)
    · rw [hin]
      exact Q.keepsInterior _ Q.start.1.property
  obtain ⟨n,_,a,ha,hT⟩ := linkedPhysicalClock_cover region η Q.exterior Q.keep Q.start Q.root
    N hexterior hs (by rw [hin]; exact Q.start.1.property) hk
  change T n = N at hT
  have hpos := (linkedPhysicalClock_spec region η Q.exterior Q.keep Q.start Q.root hexterior hs n a ha).1
  change outState region a = nextIncoming ω Q.root (T n) at hpos
  rw [hT,hin] at hpos
  have hea : a = Q.start := Prod.ext (Subtype.ext (congrArg Prod.fst hpos)) (congrArg (fun q : State d => q.2) hpos)
  subst a
  have hI (t : ℕ) (ht : N-R ≤ t) (htN : t ≤ N) : (nextIncoming ω Q.root t).1 ∈ region := by
    rcases htN.lt_or_eq with htN | rfl
    · rw [nextIncoming_physical_site]
      apply hradius
      intro i
      have hf := returning_position_abs_le hd ω
        (show stateAt ω (root hd) N = root hd by rwa [←hroot])
        (show t+1 ≤ N by omega) i
      rw [← hroot] at hf
      exact hf.trans (by exact_mod_cast (show N-(t+1) ≤ R by omega))
    · rw [hin]
      exact Q.start.1.property
  have hwindow := linkedPhysicalClock_final_interval region η Q.exterior Q.keep Q.start Q.start
    Q.root n R hexterior hs ha (by change R ≤ T n; omega)
    (fun t ht htN => hI t (by change T n-R ≤ t at ht; omega) (by change t ≤ T n at htN; omega))
  change R ≤ n ∧ ∀ k ≤ R, T (n-k) = T n-k at hwindow
  refine ⟨n,hwindow.1,ha,?_,hT,fun k hk => (hwindow.2 k hk).trans (by rw [hT])⟩
  intro j hj hjn hret
  have hl : (linkedState Q.links Q.start η n).isSome = true := Option.isSome_iff_exists.mpr ⟨Q.start,ha⟩
  have hlt : T j < T n :=
    linkedPhysicalClock_strict_before_live region η Q.exterior Q.keep Q.start n hl hjn le_rfl
  have hpos : 0 < T j :=
    linkedPhysicalClock_strict_before_live region η Q.exterior Q.keep Q.start n hl hj hjn.le
  obtain ⟨t,ht,htj,hret'⟩ :=
    (linkedRootReturn_iff_physical region η Q.exterior Q.keep Q.start Q.start
      Q.root j hexterior hs hret).mp ⟨j,hj,le_rfl,hret⟩
  exact hfirst t ht (by change t ≤ T j at htj; omega) hret'

end LorentzMirror.Escape.RootLate
