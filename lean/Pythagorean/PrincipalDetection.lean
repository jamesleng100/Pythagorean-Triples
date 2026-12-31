import Pythagorean.PrincipalWave

/-!
# A large coset average forces a large sum of collision counts

The only analytic premise is detection by a fixed finite family of
one-dimensional tests, chosen independently of the character.
-/

noncomputable section

namespace Pythagorean.Principal

open DiscreteDual MeasureTheory Concentration Finset

variable {X Y G : Type} [CommGroup G] {d : ℕ} {s : Finset X} {f : X → G}
    {t : Fin d → Finset Y} {g : Y → G} {B δ κ : ℝ}

def energy (t : Fin d → Finset Y) (g : Y → G) (ω : Ω G) :=
  ∑ r, ‖wave (t r) g ω‖^2

def collisions (t : Fin d → Finset Y) (g : Y → G) :=
  ∑ r, ∑ x ∈ t r, ∑ y ∈ t r, flag (g x = g y)

theorem wave_energy_integral (t : Fin d → Finset Y) (g : Y → G) :
    Integrable (energy t g) (haar G) ∧ (∫ ω, energy t g ω ∂haar G) = collisions t g := by
  have hi (r : Fin d) : Integrable (fun ω => ‖wave (t r) g ω‖^2) (haar G) :=
    ((wave_continuous _ _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold energy
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [wave_square_integral,collisions]

theorem large_energy {ω : Ω G} (hk : 0 ≤ κ)
    (h : ∃ r, κ ≤ ‖wave (t r) g ω‖) : κ^2 ≤ energy t g ω := by
  obtain ⟨r,hr⟩ := h
  exact (pow_le_pow_left₀ hk hr 2).trans (single_le_sum
    (f := fun i => ‖wave (t i) g ω‖^2) (fun _ _ => sq_nonneg _) (mem_univ r))

theorem wave_detect (hb : 0 < B) (hd : 0 < δ) (hk : 0 ≤ κ) (hs : (s.card : ℝ) ≤ 4*B)
    (hf : δ*B ≤ ∑ x ∈ s, flag (f x = 1))
    (h : ∀ ω : Ω G, δ/2*B ≤ ‖wave s f ω‖ → ∃ r, κ ≤ ‖wave (t r) g ω‖) :
    κ^2 * (δ/2) ≤ 4 * collisions t g := by
  obtain ⟨hi,he⟩ := wave_energy_integral t g
  have hbound (ω : Ω G) : κ^2 * (wave s f ω).re ≤
      κ^2 * (δ/2*B) + 4*B * energy t g ω := by
    have hr := Complex.re_le_norm (wave s f ω)
    by_cases hh : δ/2*B ≤ ‖wave s f ω‖
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_comm (4*B)]
      exact mul_le_mul_of_nonneg_left (hr.trans ((wave_norm _ _ _).trans hs)) (sq_nonneg κ)
        |>.trans (mul_le_mul_of_nonneg_right (large_energy hk (h ω hh)) (by positivity))
    have hn : 0 ≤ energy t g ω := sum_nonneg fun _ _ => sq_nonneg _
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hr.trans (not_le.mp hh).le) (sq_nonneg κ))
      (mul_nonneg (by positivity) hn)
  have hh := integral_mono ((wave_re_integrable s f).const_mul (κ^2))
    ((integrable_const _).add (hi.const_mul (4*B))) hbound
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,he,wave_re_integral] at hh
  apply le_of_mul_le_mul_right _ hb
  linarith only [hh,mul_le_mul_of_nonneg_left hf (sq_nonneg κ)]

end Pythagorean.Principal

