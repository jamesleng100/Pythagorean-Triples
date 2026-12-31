import Pythagorean.PowerRigidity
import Pythagorean.TargetLimits
import Pythagorean.CountableData
import Pythagorean.IndependentSamples

/-!
# Scalar classification in characteristic zero

The two inputs are the rotation test in the first coordinate and
the cancellation estimate already needed for the second-coordinate
spectral projection.
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Bohr Sieve Labels Commuting Successive

variable {P : Ultrafilter Five} {f : D → ℂˣ} {a c : ℂ}
  {G : Type} [CommGroup G] {g : D → G} {E : Set Param}

theorem finite_first (ht : RotationTest weights P) (hf : FiniteDefect g)
    (he : ¬ Rare weights P E) (hd : Determines g E)
    {B : Set G} (hb : B.Finite) (hh : Rare weights P {p | g (legTwo p) ∉ B}) :
    (range g).Finite := by
  classical
  obtain ⟨F,hF⟩ := rule_of_determines hd
  have h := hb.image F
  have ht' : CompactTest weights P legOne := ht.first
  apply ht'.finite_atom hf h.toFinset
  intro hr
  apply he
  apply (hh.union hr).mono
  intro p hp
  by_cases hx : g (legTwo p) ∈ B
  · exact Or.inr (h.mem_toFinset.mpr ⟨_,hx,(hF p hp).symm⟩)
  exact Or.inl hx

theorem finite_aligned (ht : RotationTest weights P) (hf : FiniteDefect f)
    (ha : a ≠ 0) (he : ¬ Rare weights P (aligned f a c)) :
    (range (deform f square)).Finite := by
  have hn : (aligned f a c).Nonempty := by
    by_contra hn
    exact he ((Rare.empty _ _).mono fun p hp => (hn ⟨p,hp⟩).elim)
  obtain ⟨p,hp⟩ := hn
  have ht' : CompactTest weights P legOne := ht.first
  apply ht'.finite_defect (finite_change hf square) (deform f square (legOne p))
  intro hr
  apply he
  refine hr.mono fun r h => Units.ext (mul_left_cancel₀ ha ?_)
  exact (show a * lhs (deform f square) r = -c from h).trans (Eq.symm hp)

theorem classify_complex (hp : (P : Filter Five) ≤ five)
    (hcan : Cancellation) (ht : RotationTest weights P) : ComplexScalar weights P := by
  intro f hf a b c ha hb hc E h he
  by_cases hi : (range f).Finite
  · exact Or.inl hi
  have hl := h.limits ha hb hc hp hcan ht hf he hi
  obtain ⟨γ,hw⟩ := hl.power_form hf
  rcases hw.alternative h hc hf hp he with h₀ | ⟨_,hs⟩
  · subst γ
    obtain ⟨B,hB,hh⟩ := hw.second
    exact Or.inl (finite_first ht hf he (h.determines ha) hB (hh.refine hp))
  exact Or.inr (finite_aligned ht hf ha hs)

theorem rational_scalar (hp : (P : Filter Five) ≤ five)
    (hcan : Cancellation) (ht : RotationTest weights P) : ScalarProblem square weights P :=
  complex_scalar (classify_complex hp hcan ht)

end Pythagorean.Local

