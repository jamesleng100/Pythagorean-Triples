import Pythagorean.LocalEscape
import Pythagorean.LocalRows
import Pythagorean.TorsionCorrection

/-!
# Scalar classification over domains of prime characteristic
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Sieve Labels Commuting Successive Gaussian

variable {P : Ultrafilter Five} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {a b c : K} {f : D → Kˣ} {E : Set Param}

theorem reverse_rule (h : Row f E a b c) (hb : b ≠ 0) :
    ∃ F : Kˣ → Kˣ, ∀ x ∈ E, f (legTwo x) = F (f (legOne x)) := by
  classical
  let good := fun v => ∃ x ∈ E, f (legOne x) = v
  let F := fun v => if hv : good v then f (legTwo hv.choose) else 1
  refine ⟨F,fun x hx => ?_⟩
  have hv : good (f (legOne x)) := ⟨x,hx,rfl⟩
  rw [show F (f (legOne x)) = f (legTwo hv.choose) by unfold F; rw [dif_pos hv]]
  have hh := (h x hx).trans (h hv.choose hv.choose_spec.1).symm
  rw [show lhs f hv.choose = lhs f x from congrArg Units.val hv.choose_spec.2] at hh
  exact Units.ext (mul_left_cancel₀ hb (add_left_cancel (add_right_cancel hh)))

theorem prime_closed [Algebra (ZMod p) K] [IsAlgClosed K]
    (hp : (P : Filter Five) ≤ five) (hcan : Cancellation) (ht : RotationTest weights P)
    (hl : FieldLines p) (hf : FiniteDefect f) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Row f E a b c) (he : ¬ Rare weights P E) : (range f).Finite := by
  have hv := local_valuations ht hp hcan hf he ha hb hc h
  obtain ⟨η,hη⟩ := hv.genuine p hf
  have h' := finite_values_of_lines hp hl h ha hb he hf hη
  obtain ⟨F,hF⟩ := reverse_rule h hb
  exact finite_from_local hp ht hf he (h.determines ha)
    (reverse_finite hp hcan hf he hη h' F hF)

theorem prime_scalar (hp : (P : Filter Five) ≤ five)
    (hcan : Cancellation) (ht : RotationTest weights P) (hl : FieldLines p) :
    ScalarProblem (1 : D →* (ZMod p)ˣ) weights P := by
  intro S _ _ _ g hg x y z hx hy hz A h he
  let L := FractionRing S
  let M := AlgebraicClosure L
  let φ := (algebraMap L M).comp (algebraMap S L)
  have hi : Function.Injective φ :=
    (algebraMap L M).injective.comp (IsFractionRing.injective S L)
  let _ : Algebra (ZMod p) M := (φ.comp (algebraMap (ZMod p) S)).toAlgebra
  have hn (v : S) (hv : v ≠ 0) : φ v ≠ 0 := fun h => hv (hi (h.trans (map_zero φ).symm))
  have hh := prime_closed hp hcan ht hl ((place_defect hi).mpr hg) (hn x hx) (hn y hy)
    (hn z hz) ((map_row hi).mpr h) he
  rw [range_comp] at hh
  exact Or.inl ((Set.finite_image_iff (place_injective hi).injOn).mp hh)

end Pythagorean.Local

