import Pythagorean.IntegralOrbit

/-!
# Normalizing the label transport

In the rational span of an integral group of labels the forward map at
time q is q² times the inverse of the pullback. Its inverse orbit is
precisely the set of normalized labels in the finite-orbit statement.
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {Y E : Type} [AddCommGroup E] [Module ℚ E]
  {h : D → Y → E ≃ₗ[ℚ] E}

def forward (h : D → Y → E ≃ₗ[ℚ] E) (q : D) (y : Y) : Equiv.Perm E where
  toFun z := q.val^2 • (h q y).symm z
  invFun z := (q.val^2)⁻¹ • h q y z
  left_inv z := by
    dsimp only
    rw [map_smul,LinearEquiv.apply_symm_apply,inv_smul_smul₀ (pow_ne_zero _ q.2.ne')]
  right_inv z := by
    dsimp only
    rw [map_smul,LinearEquiv.symm_apply_apply,smul_inv_smul₀ (pow_ne_zero _ q.2.ne')]

theorem forward_integer (h : D → Y → E ≃ₗ[ℚ] E) {n : ℕ} (hn : 0 < n) (y : Y) (z : E) :
    forward h (posNat n) y z = (n^2) • (h (posNat n) y).symm z := by
  change (posNat n).val^2 • (h (posNat n) y).symm z = _
  rw [posNat_val hn, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem forward_mul {q r : D} {y t : Y}
    (he : ∀ z, h (q*r) y z = h r y (h q t z)) (z : E) :
    forward h (q*r) y z = forward h q t (forward h r y z) := by
  have he' : (h (q*r) y).symm z = (h q t).symm ((h r y).symm z) := by
    apply (h (q*r) y).injective
    rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change (q.val*r.val)^2 • (h (q*r) y).symm z =
    q.val^2 • (h q t).symm (r.val^2 • (h r y).symm z)
  rw [he',map_smul,smul_smul,mul_pow]

variable {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
  {μ : Measure Y} {T : Action μ}

theorem forward_transport
    (hm : ∀ q z, Measurable[U,inferInstance] (fun y => h q y z))
    (h1 : ∀ᵐ y ∂μ, ∀ z, h 1 y z = z)
    (hmul : ∀ q r, ∀ᵐ y ∂μ, ∀ z, h (q*r) y z = h r y (h q (T.T r y) z)) :
    Transport T (forward h) U := by
  refine ⟨?_,?_,?_⟩
  · intro q z
    let _ : MeasurableSpace Y := U
    have hi : Measurable (fun y => (h q y).symm z) := by
      apply measurable_to_countable'
      intro i
      have he : (fun y => (h q y).symm z) ⁻¹' {i} = {y | z = h q y i} := by
        ext y
        simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,LinearEquiv.symm_apply_eq]
      rw [he]
      exact measurableSet_eq_fun measurable_const (hm _ _)
    exact (measurable_of_countable (fun x : E => q.val^2 • x)).comp hi
  · filter_upwards [h1] with y hy z
    change (1:ℚ)^2 • (h 1 y).symm z = z
    rw [one_pow,one_smul,LinearEquiv.symm_apply_eq,hy]
  · intro q r
    filter_upwards [hmul q r] with y hy
    exact forward_mul hy

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
theorem forward_integral (M : AddSubgroup E)
    (hi : ∀ q, ∀ᵐ y ∂μ, ∀ z ∈ M, (h q y).symm z ∈ M) :
    IntegralLabels μ (forward h) (M : Set E) := by
  intro n hn
  filter_upwards [hi (posNat n)] with y hy z hz
  rw [forward_integer h hn]
  exact M.nsmul_mem (hy z hz) _

end Pythagorean.Labels
