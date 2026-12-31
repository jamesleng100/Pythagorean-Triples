import Pythagorean.OrdinaryPart
import Pythagorean.DefectRange

/-!
# Making a family of principal units multiplicative on a nonzero multiple
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {I : Ideal R} {a d : R} {f : D → Rˣ}

theorem kill_one (hd : d ∉ I) {n : ℕ} (h : a^n * d ∈ I) :
    ∃ c, c*d ∉ I ∧ a*(c*d) ∈ I := by
  induction n with
  | zero => simp [hd] at h
  | succ n ih =>
    by_cases hn : a^n * d ∈ I
    · exact ih hn
    exact ⟨a^n,hn,by rwa [← mul_assoc,← pow_succ']⟩

theorem kill_finite (hi : I ≠ ⊤) (s : Finset R) (hs : ∀ r ∈ s, r ∈ I.radical) :
    ∃ c, c ∉ I ∧ ∀ r ∈ s, r*c ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,fun h => hi (I.eq_top_of_isUnit_mem isUnit_one h),by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,h⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (hs a (Finset.mem_insert_self _ _))
    obtain ⟨c,hc,hac⟩ := kill_one hd (I.mul_mem_right d hn)
    refine ⟨c*d,hc,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact hac
    rw [mul_left_comm]
    exact I.mul_mem_left c (h r hr)

def Principal (f : D → Rˣ) (I : Ideal R) : Prop :=
  ∀ q : D, (f q:R) - 1 ∈ I.radical

def Genuine (f : D → Rˣ) (I : Ideal R) : Prop :=
  ∀ q r : D, (f (q*r):R) - (f q:R) * f r ∈ I

theorem kill_errors (hi : I ≠ ⊤) (hd : FiniteDefect f) (hp : Principal f I) :
    ∃ c : R, c ∉ I ∧ ∀ q r, ((f (q*r):R) - (f q:R) * f r)*c ∈ I := by
  classical
  let b := fun e : Rˣ => (e:R) - 1
  have hf := (finiteDefect_iff.mp hd).image b
  have hm (q r) : ((f q:R) * f r) * b (errorValue f (q,r)) =
      (f (q*r):R) - (f q:R) * f r := by
    unfold b errorValue
    dsimp only
    rw [mul_sub,mul_one,← Units.val_mul,← Units.val_mul,mul_inv_cancel_left]
  have he (e : Rˣ) (u : D × D) (hu : errorValue f u = e) : b e ∈ I.radical := by
    subst e
    let φ := Units.map (Ideal.Quotient.mk I.radical).toMonoidHom
    have hφ (q) : φ (f q) = 1 := by
      apply Units.ext
      exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (hp q)
    have hh : φ (errorValue f u) = 1 := by
      simp only [errorValue,map_mul,map_inv,hφ,mul_one,inv_one]
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (congrArg Units.val hh)
  obtain ⟨c,hc,hh⟩ := kill_finite hi hf.toFinset (by
    intro a ha
    obtain ⟨e,⟨u,hu⟩,rfl⟩ := hf.mem_toFinset.mp ha
    exact he e u hu)
  refine ⟨c,hc,fun q r => ?_⟩
  rw [← hm,mul_assoc]
  exact I.mul_mem_left _ (hh _ (hf.mem_toFinset.mpr ⟨_,⟨(q,r),rfl⟩,rfl⟩))

end Pythagorean.Commuting

