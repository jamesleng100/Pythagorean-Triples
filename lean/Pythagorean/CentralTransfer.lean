import Pythagorean.GeneratedLifts

/-!
# Transferring centrality to a subquotient
-/

noncomputable section

namespace Pythagorean.Labels

variable {H G G' : Type} [Group H] [Group G] [Group G']
  {R : H →* G} {ρ : H →* G'} {m : D → H}

def Respects (R : H →* G) (ρ : H →* G') : Prop := ∀ a b, R a = R b → ρ a = ρ b

theorem Respects.commutes (h : Respects R ρ) {a b} (hc : Commute (R a) (R b)) :
    Commute (ρ a) (ρ b) := by
  change ρ a * ρ b = ρ b * ρ a
  rw [← map_mul,← map_mul]
  exact h _ _ (by rw [map_mul,map_mul,hc.eq])

theorem Generates.commutes (h : Generates m) (ρ : H →* G') (a : H)
    (hc : ∀ q, Commute (ρ a) (ρ (m q))) : ∀ g, Commute (ρ a) (ρ g) := by
  let J : Subgroup H := {
    carrier := {g | Commute (ρ a) (ρ g)}
    one_mem' := by
      change Commute (ρ a) (ρ 1)
      rw [map_one]
      exact Commute.one_right _
    mul_mem' := by
      intro x y hx hy
      change Commute (ρ a) (ρ (x*y))
      rw [map_mul]
      exact Commute.mul_right hx hy
    inv_mem' := by
      intro x hx
      change Commute (ρ a) (ρ (x⁻¹))
      rw [map_inv]
      exact Commute.inv_right hx
  }
  exact h J hc

variable {A Λ : Type} [AddCommGroup A] [CommGroup Λ] {σ : H →* Λ} {T : H →* AddAut A}

theorem Respects.powers (h : Respects T ρ) (hc : CentralKernel σ T) :
    ∃ e : ℕ, 0 < e ∧ ∀ a g, Commute (ρ (a^e)) (ρ g) := by
  obtain ⟨e,he,h₀⟩ := hc.powers
  exact ⟨e,he,fun a g => (h.commutes (h₀ a g)).symm⟩

end Pythagorean.Labels
