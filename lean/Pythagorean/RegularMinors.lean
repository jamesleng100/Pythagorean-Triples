import Pythagorean.PinnedProfile

/-!
# The three minors are units modulo the common annihilator
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {R M ι : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {I : Ideal R} {a b c : R} {g : D → Rˣ} {E : Set Param} {x z t : M}
  {u : ι → Weights} {P : Ultrafilter ι}

omit [Algebra ℚ R] in
theorem regular_iff (v : Rˣ)
    (h : ∀ J : Ideal R, J.IsPrime → I ≤ J → a * (v:R) + c ∈ J) :
    RegularMod I a ↔ RegularMod I c := by
  constructor
  · intro ha J hJ hle hc
    have hh : a * (v:R) ∈ J := by simpa using J.sub_mem (h J hJ hle) hc
    have hn : (v:R) ∉ J := fun hv => hJ.ne_top (J.eq_top_of_isUnit_mem hv v.isUnit)
    exact ha J hJ hle ((hJ.mem_or_mem hh).resolve_right hn)
  · intro hc J hJ hle ha
    apply hc J hJ hle
    simpa using J.sub_mem (h J hJ hle) (J.mul_mem_right v.val ha)

structure Prepared (I : Ideal R) (g : D → Rˣ) (E : Set Param)
    (x z t : M) (a b c : R) : Prop where
  unitA : RegularMod I a
  unitB : RegularMod I b
  unitC : RegularMod I c
  first : a • z = b • x
  third : a • t = c • x
  row : ModRow g I E a b c
  align : ∀ p ∈ E, ∀ J ∈ I.minimalPrimes,
    a * lhs (deform g square) p + c ∈ J ∧ b * rhs (deform g square) p + c ∈ J

theorem Evidence.prepare (h : Evidence g I E x z t)
    (ht : RotationTest u P) (he : ¬ Rare u P E) (hf : Pinned g I E) :
    ∃ a b c, Prepared I g E x z t a b c := by
  have hn : ∃ p ∈ E, ∃ r ∈ E, legOne p ≠ legOne r := by
    by_contra! hh
    exact he (rare_slope ht hh)
  obtain ⟨p,hp,r,hr,hpr⟩ := hn
  let a := rhs g r - rhs g p
  let b := lhs g p - lhs g r
  let c := lhs g r * rhs g p - lhs g p * rhs g r
  have hz : a • z = b • x := (difference (h.holds p hp) (h.holds r hr)).symm
  have hv : a • t = c • x := (minor (h.holds p hp) (h.holds r hr)).symm
  have hh : ModRow g I E a b c :=
    fun s hs => (h.first.iff_zero _).mpr (eliminate (h.holds s hs) hz hv)
  have hb : RegularMod I b := hf.distinct hp hr hpr
  have hc : RegularMod I c := (regular_iff (deform g square (legTwo p))
    (fun _ hj hle => (hf.aligned ht he hh hj hle hp).2)).mp hb
  have ha : RegularMod I a := (regular_iff (deform g square (legOne p))
    (fun _ hj hle => (hf.aligned ht he hh hj hle hp).1)).mpr hc
  exact ⟨a,b,c,ha,hb,hc,hz,hv,hh,
    fun _ hs _ hJ => hf.aligned ht he hh hJ.1.1 hJ.1.2 hs⟩

end Pythagorean.Commuting

