import Pythagorean.PrincipalLines

/-!
# Genuine scalar equations of positive ordinary density
-/

noncomputable section

namespace Pythagorean.Gaussian

open Commuting Sieve Turn Filter Set

def FieldLines (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod p) K] [IsAlgClosed K] (η : D →* Kˣ),
    ∀ (L : Eight → Lattice), Separate L → ∀ (c : Four → Kˣ) (v : Four → K),
    (∀ i, v i ≠ 0) → (¬ FinitePrimeValues η) →
    vanishes (fun N z => Inside L N z ∧ equation η L c v z)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
  {a b c : K} {η : D →* Kˣ} {E : Set Param}

theorem field_of_lines (h : FieldLines p) (he : PositiveArea E)
    (ha : a ≠ 0) (hb : b ≠ 0) (hh : Row η E a b c) : FinitePrimeValues η := by
  by_contra hf
  obtain ⟨r,q,t,u,hrq,hpos⟩ := pair_of_density (E := fun _ => E) he
  have hl (i : Four) : limb a b i.2 ≠ 0 := by
    unfold limb
    split
    · exact hb
    exact ha
  have hw (x : Param) (hx : x ∈ E) : FullEquation η a b c x := by
    apply full_equation
    simpa only [smul_eq_mul,mul_comm] using hh x hx
  apply hpos
  refine (h K η (forms t u) (independent t u hrq) (scalars r q η) _ hl hf).mono ?_
  rintro N z ⟨⟨x,hx,hE,h₁⟩,⟨y,hy,hE',h₂⟩⟩
  exact ⟨inside_forms t u (t.shape_sector hx h₁) (u.shape_sector hy h₂),
    four_terms t u η (t.cancel_radius u η h₁ h₂ (hw x hE) (hw y hE'))⟩

theorem negligible_row {ι : Type} {w : ι → Weights} {F : Filter ι}
    (hw : RespectsTriangles w F) (h : FieldLines p) (hf : ¬ FinitePrimeValues η)
    (ha : a ≠ 0) (hb : b ≠ 0) (hh : Row η E a b c) : Rare w F E := by
  apply hw _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  by_contra he
  exact hf (field_of_lines (K := K) (η := η) (E := E) h he ha hb hh)

end Pythagorean.Gaussian

