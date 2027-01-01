import Pythagorean.FejerKernel
import Pythagorean.CyclicOnly

/-!
# The Fejér remainder in the structure theorem of Frantzikinakis and Host
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

/-- All lengths use the same two integer parameters once the accuracy, scale
ratio bound and degree are fixed. The index d of moment corresponds to U^(d+1).
See Frantzikinakis and Host, arXiv:1403.0945, Theorem 8.1 and (3.8). -/
def Uniform : Prop :=
  ∀ B d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
    ∃ Q W : ℕ, 0 < Q ∧ 0 < W ∧
      ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, ∀ [Fact M.Prime], N < M → M ≤ B*N →
        ∀ χ : D →* Circle,
          moment d (pad N M χ - smooth N (weight Q W) (phaseAt χ)) ≤ ε^(2^(d+1))

theorem structure_of_uniform (h : Uniform) : Structure := by
  intro B d hd ε he
  obtain ⟨Q,W,hQ,hW,hu⟩ := h B d hd ε he
  refine ⟨Q,cost W,hQ,cost_pos hW,?_⟩
  filter_upwards [hu,eventually_ge_atTop Q] with N hn hN M hM hnm hm
  have hnz : (Q:ZMod M) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => (hN.trans_lt hnm).not_ge (Nat.le_of_dvd hQ hh)
  exact ⟨weight Q W,kernel hnz hW,hn M hnm hm⟩

theorem partitionRegular (h : Uniform) : PartitionRegular :=
  partitionRegular_of_structure (structure_of_uniform h)

theorem positiveForm (h : Uniform) : PositiveForm :=
  positiveForm_of_structure (structure_of_uniform h)

end Fejer
end Pythagorean.Cube

