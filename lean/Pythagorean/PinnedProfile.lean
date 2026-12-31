import Pythagorean.ResidueCriterion
import Pythagorean.EffectiveUnit

/-!
# Specializing a fixed pair of normalized residue profiles
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Labels

variable {R ι : Type} [CommRing R] [Algebra ℚ R] {u : ι → Weights} {P : Ultrafilter ι}
  {g : D → Rˣ} {I J : Ideal R} {E : Set Param} {a b c : R}

def Pinned (g : D → Rˣ) (I : Ideal R) (E : Set Param) : Prop :=
  let f := residues I (deform g square)
  ∀ p ∈ E, ∀ r ∈ E, f (legOne p) = f (legOne r) ∧ f (legTwo p) = f (legTwo r)

theorem Pinned.choose (he : ¬ Rare u P E) (hf : (range (residues I (deform g square))).Finite) :
    ∃ A ⊆ E, (¬ Rare u P A) ∧ Pinned g I A := by
  obtain ⟨_,_,hh⟩ := fix_pair he hf
  refine ⟨_,fun _ hp => hp.1,hh,fun _ hp _ hr => ?_⟩
  exact ⟨hp.2.1.trans hr.2.1.symm,hp.2.2.trans hr.2.2.symm⟩

theorem Pinned.over (h : Pinned g I E) (hj : J.IsPrime) (hle : I ≤ J)
    {p r : Param} (hp : p ∈ E) (hr : r ∈ E) :
    let f := deform (reduced J g) square
    f (legOne p) = f (legOne r) ∧ f (legTwo p) = f (legTwo r) := by
  let _ : J.IsPrime := hj
  obtain ⟨L,hL,hj'⟩ := Ideal.exists_minimalPrimes_le hle
  have hh := h p hp r hr
  have he (q) : reduced J (deform g square) q = deform (reduced J g) square q :=
    reduce_deform _ _ _ _
  dsimp only
  rw [← he,← he,← he,← he]
  exact ⟨forward (congrFun hh.1 ⟨L,hL⟩) hj', forward (congrFun hh.2 ⟨L,hL⟩) hj'⟩

theorem Pinned.distinct (h : Pinned g I E) {p r : Param}
    (hp : p ∈ E) (hr : r ∈ E) (hne : legOne p ≠ legOne r) :
    RegularMod I (lhs g p - lhs g r) := by
  intro J hJ hle hm
  let _ : J.IsPrime := hJ
  have ht : reduced J g (legOne p) = reduced J g (legOne r) :=
    Units.ext (Ideal.Quotient.eq.mpr hm)
  have hh := (h.over hJ hle hp hr).1
  unfold deform at hh
  rw [ht,div_eq_mul_inv,div_eq_mul_inv] at hh
  exact hne (square_law.separate_over (R := R ⧸ J)
    (congrArg Units.val (inv_injective (mul_left_cancel hh))))

def ModRow (g : D → Rˣ) (I : Ideal R) (E : Set Param) (a b c : R) :=
  ∀ p ∈ E, a * lhs g p + b * rhs g p + c ∈ I

omit [Algebra ℚ R] in
theorem ModRow.over (h : ModRow g I E a b c) (hle : I ≤ J) :
    Row (reduced J g) E (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b)
      (Ideal.Quotient.mk J c) := by
  intro p hp
  let φ := Ideal.Quotient.mk J
  change φ a * φ (lhs g p) + φ b * φ (rhs g p) + φ c = 0
  rw [← map_mul,← map_mul,← map_add,← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (h p hp))

theorem Pinned.aligned (h : Pinned g I E) (ht : RotationTest u P) (he : ¬ Rare u P E)
    (hh : ModRow g I E a b c) (hj : J.IsPrime) (hle : I ≤ J) {p : Param} (hp : p ∈ E) :
    a * lhs (deform g square) p + c ∈ J ∧ b * rhs (deform g square) p + c ∈ J := by
  let _ : J.IsPrime := hj
  let φ := Ideal.Quotient.mk J
  let f := deform (reduced J g) square
  have hm (r) (hr : r ∈ E) :
      (φ a * f (legOne p)) * lhs (scalar (R ⧸ J) square) r +
      (φ b * f (legTwo p)) * rhs (scalar (R ⧸ J) square) r + φ c = 0 :=
    (hh.over hle).scaled square hr (h.over hj hle hr hp).1 (h.over hj hle hr hp).2
  obtain ⟨h₁,h₂⟩ := slope_aligned square_law ht hm he
  have hf (q) : φ (deform g square q : R) = (f q : R ⧸ J) :=
    congrArg Units.val (reduce_deform J g square q)
  simp only [← Ideal.Quotient.eq_zero_iff_mem (I := J),map_add,map_mul,lhs,rhs]
  change φ a * φ (deform g square (legOne p) : R) + φ c = 0 ∧
    φ b * φ (deform g square (legTwo p) : R) + φ c = 0
  rw [hf,hf,h₁,h₂,neg_add_cancel]
  exact ⟨rfl,rfl⟩

end Pythagorean.Commuting

