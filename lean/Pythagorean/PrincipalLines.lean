import Pythagorean.PairedForms
import Pythagorean.RotationDensity

/-!
# The principal-unit input on eight pairwise nonproportional lines
-/

noncomputable section

namespace Pythagorean.Gaussian

open Commuting Sieve Turn Filter

theorem vanishes.mono {E A : ℕ → Lattice → Prop} (h : vanishes E)
    (hle : ∀ n z, A n z → E n z) : vanishes A := by
  unfold vanishes at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => (Concentration.flag_bounds _).1)
      (scale_pos _).le
  intro n
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) (scale_pos _).le
  by_cases ha : A n z
  · simp [Concentration.flag,ha,hle n z ha]
  rw [Concentration.flag,if_neg ha]
  exact (Concentration.flag_bounds _).1

def PrincipalLines (K : Type) [Field K] : Prop :=
  ∀ {R M : Type} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    (η : D →* Rˣ), (∀ q, IsNilpotent ((η q:R)-1)) →
    ∀ (L : Eight → Lattice), Separate L → ∀ (c : Four → Rˣ) (v : Four → M),
    (∀ i, Faithful R (v i)) → (¬ FinitePrimeValues η) →
    vanishes (fun N z => Inside L N z ∧ equation η L c v z)

theorem ordinary_of_lines {K : Type} [Field K] (h : PrincipalLines K) : OrdinaryProblem K := by
  intro R M _ _ _ _ η hn v w r hv hw E he hh
  by_contra hf
  obtain ⟨p,q,t,u,hpq,hpos⟩ := pair_of_density (E := fun _ => E) he
  have hl (i : Four) : Faithful R (limb v w i.2) := by
    unfold limb
    split
    · exact hw
    exact hv
  apply hpos
  refine (h η hn (forms t u) (independent t u hpq) (scalars p q η) _ hl hf).mono ?_
  rintro N z ⟨⟨a,ha,hE,h₁⟩,⟨b,hb,hE',h₂⟩⟩
  exact ⟨inside_forms t u (t.shape_sector ha h₁) (u.shape_sector hb h₂),
    four_terms t u η (t.cancel_radius u η h₁ h₂ (hh a hE) (hh b hE'))⟩

end Pythagorean.Gaussian

