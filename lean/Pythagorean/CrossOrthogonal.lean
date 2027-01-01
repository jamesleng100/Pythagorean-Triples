import Pythagorean.CrossExchange
import Pythagorean.CrossEvent

/-!
# Exchanging a fixed phase through the triple law

The adjoint of each integral operator in the other ordering
takes the eigenvector into the line of the phase.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open ContinuousLinearMap Lines

theorem exchange_phase (p : Pairs π₀ b) (a : Components.Order) {u : Space (b a.j)}
    {w : Space (b a.k)} {χ : X → Circle} (hχ : Measurable χ)
    (h : ∀ᵐ x ∂b a.i, ((transition π₀ b a x)†) u = (χ x:ℂ) • w)
    (S : Events X) :
    ((((expansion p a.outside).block S)†) u : Space (b a.i)) =
      ⟪event (b a.k) S.property,w⟫_ℂ • circ (b a.i) hχ := by
  apply detect
  intro R
  rw [adjoint_inner_right ((expansion p a.outside).block S),← inner_conj_symm,← exchange p a u R S,← integral_conj,
    inner_smul_right,event_integral R.property (circ (b a.i) hχ),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_of_ae (circ_apply (μ := b a.i) hχ)]
    with x hx hy
  rw [← adjoint_inner_left,hx,inner_conj_symm,inner_smul_right,hy,mul_comm]

theorem exchange_orthogonal (p : Pairs π₀ b) (a : Components.Order) {u : Space (b a.j)}
    {w : Space (b a.k)} {χ : X → Circle} (hχ : Measurable χ)
    (h : ∀ᵐ x ∂b a.i, ((transition π₀ b a x)†) u = (χ x:ℂ) • w)
    {v : Space (b a.i)} (hv : ⟪circ (b a.i) hχ,v⟫_ℂ = 0) :
    ∀ᵐ y ∂b a.k, ⟪u,transition π₀ b a.outside y v⟫_ℂ = 0 := by
  apply (expansion p a.outside).zero
  intro S
  rw [← adjoint_inner_left ((expansion p a.outside).block S),exchange_phase p a hχ h S,inner_smul_left,hv,mul_zero]

theorem silent_exchange (p : Pairs π₀ b) (a : Components.Order)
    {u : Space (b a.j)} (h : u ∈ silent (b a.i) (transition π₀ b a)) :
    u ∈ silent (b a.k) (transition π₀ b a.outside) := by
  apply ((expansion p a.outside).block_zero_iff u).mp
  intro S
  apply detect
  intro R
  rw [adjoint_inner_right ((expansion p a.outside).block S),← inner_conj_symm,← exchange p a u R S,
    inner_zero_right]
  change ∀ᵐ x ∂b a.i, ((transition π₀ b a x)†) u = 0 at h
  suffices (∫ x in R.val, ⟪u,transition π₀ b a x (event (b a.k) S.property)⟫_ℂ ∂b a.i)
      = 0 by rw [this,map_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [← adjoint_inner_left,hx,inner_zero_left,Pi.zero_apply]

theorem active_exchange (p : Pairs π₀ b) (a : Components.Order) :
    active (b a.i) (transition π₀ b a) =
      active (b a.k) (transition π₀ b a.outside) := by
  have he : silent (b a.i) (transition π₀ b a) =
      silent (b a.k) (transition π₀ b a.outside) :=
    le_antisymm (fun _ => silent_exchange p a) (fun _ => silent_exchange p a.outside)
  exact congrArg (fun V : Submodule ℂ (Space (b a.j)) => Vᗮ) he

end Pythagorean.Cross

