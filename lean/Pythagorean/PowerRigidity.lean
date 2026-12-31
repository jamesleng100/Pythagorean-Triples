import Pythagorean.GridExceptions
import Pythagorean.ShapesNear
import Pythagorean.RareSupport

/-!
# Almost all solutions to a local power equation are aligned
-/

noncomputable section

namespace Pythagorean.Local

open Set Commuting Labels Filter Sieve Successive

variable {f : D → ℂˣ} {γ a b c : ℂ} {E : Set Param}

theorem PowerForm.negligible (hw : PowerForm f γ)
    (h : Row f E a b c) (hc : c ≠ 0) (hf : FiniteDefect f) :
    Rare weights five (bad f a c γ E) := by
  obtain ⟨B,hB,he⟩ := hw
  let A := {q | correction f γ q ∈ B}
  have ha : A ∈ near := he
  obtain ⟨d,hd,δ,hδ,ht⟩ := ha
  have hh : (correction f γ '' cell d δ).Finite := hB.subset (image_subset_iff.mpr ht)
  have ht' := local_on_support (A := A) he
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp ht'] with l hl
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp hl,eventually_ge_atTop d] with r hr hr'
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp hr] with k hk
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp hk] with y hy
  obtain ⟨S,hS,hs⟩ := finite_bad_box h hc hf hd hδ hh hB l r k y hr'
  apply (finite_levels hS (fixed_box l r k y).respects).of_support
  filter_upwards [hy] with n hn p hp hbad
  exact hs n p hp hbad (hn p hp).1 (hn p hp).2

theorem PowerForm.second (hw : PowerForm f 0) :
    ∃ B : Set ℂˣ, B.Finite ∧ Rare weights five {p | f (legTwo p) ∉ B} := by
  obtain ⟨B,hB,he⟩ := hw
  simp only [power_zero,MonoidHom.one_apply,div_one] at he
  refine ⟨B,hB,(Rare.empty weights five).of_support ?_⟩
  filter_upwards [local_on_support (A := {q | f q ∈ B}) he] with i hi p hp hn
  exact hn (hi p hp).1

def aligned (f : D → ℂˣ) (a c : ℂ) :=
  {p | a * lhs (deform f square) p = -c}

theorem PowerForm.alternative {P : Ultrafilter Five} (hw : PowerForm f γ)
    (h : Row f E a b c) (hc : c ≠ 0) (hf : FiniteDefect f)
    (hp : (P : Filter Five) ≤ five) (he : ¬ Rare weights P E) :
    γ = 0 ∨ (γ = 2 ∧ ¬ Rare weights P (aligned f a c)) := by
  have hb := (hw.negligible h hc hf).refine hp
  by_cases hz : γ = 0
  · exact Or.inl hz
  right
  have h₂ : γ = 2 := by
    by_contra hn
    exact he (hb.mono fun p h' => ⟨h',fun ht => ht.elim hz fun hu => hn hu.1⟩)
  refine ⟨h₂,fun hr => he ((hb.union hr).mono ?_)⟩
  intro p h'
  by_cases hh : p ∈ aligned f a c
  · exact Or.inr hh
  left
  refine ⟨h',fun hu => hu.elim hz fun hx => hh ?_⟩
  have ht := hx.2
  rw [hx.1,correction,power_two] at ht
  exact ht

end Pythagorean.Local

