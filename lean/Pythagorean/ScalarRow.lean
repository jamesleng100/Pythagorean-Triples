import Pythagorean.FixedSlope
import Pythagorean.PositivePart
import Pythagorean.ProjectionBound

/-!
# The scalar input and its two consequences for a row of the equation
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set Bohr

variable {K R M ι : Type} [Field K] [CommRing R] [AddCommGroup M] [Module R M]
  {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}
  {g : D → Rˣ} {a b c : R} {I J : Ideal R} {x z t : M}

def Row (g : D → Rˣ) (E : Set Param) (a b c : R) : Prop :=
  ∀ p ∈ E, a * lhs g p + b * rhs g p + c = 0

def reduced (J : Ideal R) (g : D → Rˣ) (q : D) := residue J (g q)

theorem Row.reduce (h : Evidence g I E x z t) (hJ : J ∈ I.minimalPrimes)
    {p r : Param} (hp : p ∈ E) (hr : r ∈ E)
    (hne : reduced J g (legOne p) ≠ reduced J g (legOne r)) :
    ∃ A B C, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ Row (reduced J g) E A B C := by
  let φ := Ideal.Quotient.mk J
  have hd : lhs g p - lhs g r ∉ J := by
    intro he
    apply hne
    apply Units.ext
    change φ (lhs g p) = φ (lhs g r)
    exact Ideal.Quotient.eq.mpr he
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := h.row hJ hp hr hd
  refine ⟨φ A,φ B,φ C,mt Ideal.Quotient.eq_zero_iff_mem.mp hA,
    mt Ideal.Quotient.eq_zero_iff_mem.mp hB,mt Ideal.Quotient.eq_zero_iff_mem.mp hC,?_⟩
  intro i hi
  change φ A * φ (lhs g i) + φ B * φ (rhs g i) + φ C = 0
  rw [← map_mul,← map_mul,← map_add,← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.1.2 (he i hi))

theorem Row.determines [IsDomain R] (h : Row g E a b c) (ha : a ≠ 0) :
    Determines g E := by
  intro p hp r hr he
  have hh : a * lhs g p + b * rhs g p + c = a * lhs g r + b * rhs g r + c :=
    (h p hp).trans (h r hr).symm
  rw [show rhs g p = rhs g r from congrArg Units.val he] at hh
  exact Units.ext (mul_left_cancel₀ ha (add_right_cancel (add_right_cancel hh)))

variable [Algebra K R] {w : D →* Kˣ}

theorem Row.scaled (h : Row g E a b c) (w : D →* Kˣ) {d e : Rˣ} {p : Param}
    (hp : p ∈ E) (hd : deform g w (legOne p) = d) (he : deform g w (legTwo p) = e) :
    (a*d) * lhs (scalar R w) p + (b*e) * rhs (scalar R w) p + c = 0 := by
  rw [← hd,← he,lhs,rhs,mul_assoc,mul_assoc b,deform_mul,deform_mul]
  exact h p hp

theorem Row.alignment [IsDomain R] (h : Row g E a b c) (ht : RotationTest u P)
    (hw : SquareLaw w) (hf : (range (deform g w)).Finite) :
    Rare u P (E \ {p | a * lhs (deform g w) p = -c ∧ b * rhs (deform g w) p = -c}) := by
  refine fix_unaligned hf ?_
  intro d e hn p _ hd he
  change a * (deform g w (legOne p) : R) = -c ∧ b * (deform g w (legTwo p) : R) = -c
  rw [hd,he]
  exact slope_aligned hw ht (fun _ h' => h.scaled w h'.1 h'.2.1 h'.2.2) hn

/-- The domain version of the three-term scalar estimate. -/
def ScalarProblem (w : D →* Kˣ) (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {S : Type} [CommRing S] [IsDomain S] [Algebra K S] (f : D → Sˣ), FiniteDefect f →
    ∀ (a b c : S), a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ E, Row f E a b c → (¬ Rare u P E) →
      (range f).Finite ∨ (SquareLaw w ∧ (range (deform f w)).Finite)

end Pythagorean.Commuting

