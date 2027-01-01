import Pythagorean.FHParameters

/-!
# Frantzikinakis–Host structure theorem I on prime cycles
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

theorem structure_of_available {d : ℕ} {ε : ℝ} (ha : Available d ε) :
    ∃ Q R : ℕ, 0 < Q ∧ 0 < R ∧ ∀ M : ℕ, ∀ [Fact M.Prime], 2*R ≤ M →
      ∃ K : ZMod M → ℂ, (∀ x, K x = (‖K x‖:ℂ)) ∧ cmean K = 1 ∧ Kernel Q R K ∧
        ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
          Plan.Structured Q R (smooth N K f) ∧
          moment d (cut N M f - smooth N K f) ≤ ε^(2^(d+1)) := by
  obtain ⟨P,_,hg⟩ := Plan.first.ofAvailable ha
  refine ⟨P.Q,P.R,P.period,P.R_pos,?_⟩
  intro M hM h
  have hm : P.Fits M := (Nat.mul_le_mul_left 2 P.size_le).trans h
  have hk : Kernel P.Q (Fejer.cost P.W) (P.K M) := kernel (P.nz hm) P.pos
  exact ⟨P.K M,(P.prob hm).1,(P.prob hm).2,
    ⟨fun x => (hk.bounded x).trans P.le_R,fun x => (hk.slow x).trans P.le_R⟩,
    fun N hn f hf => ⟨P.structured hm hn hf,hg M hm N hn f hf⟩⟩

/-- The two-component theorem. One period, one complexity bound and one
common kernel for all multiplicative functions. The same kernel works
simultaneously for every prefix of the cycle. The Gowers order is d+1. -/
theorem structure_I (hi : Scale.Inverse) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ Q R : ℕ, 0 < Q ∧ 0 < R ∧ ∀ M : ℕ, ∀ [Fact M.Prime], 2*R ≤ M →
      ∃ K : ZMod M → ℂ, (∀ x, K x = (‖K x‖:ℂ)) ∧ cmean K = 1 ∧ Kernel Q R K ∧
        ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
          Plan.Structured Q R (smooth N K f) ∧
          moment d (cut N M f - smooth N K f) ≤ ε^(2^(d+1)) :=
  structure_of_available (threshold hi d he)

/-- Unconditional U² case, including coprime multiplicativity and zeros. -/
theorem structure_two {ε : ℝ} (he : 0 < ε) :
    ∃ Q R : ℕ, 0 < Q ∧ 0 < R ∧ ∀ M : ℕ, ∀ [Fact M.Prime], 2*R ≤ M →
      ∃ K : ZMod M → ℂ, (∀ x, K x = (‖K x‖:ℂ)) ∧ cmean K = 1 ∧ Kernel Q R K ∧
        ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
          Plan.Structured Q R (smooth N K f) ∧
          moment 1 (cut N M f - smooth N K f) ≤ ε^4 :=
  structure_of_available (threshold_two he)

/-- The explicitly dilated Fejér kernel, with its exact multiplier and
simultaneous uniformity. The starting plan may be prescribed. -/
theorem structure_I_explicit (hi : Scale.Inverse) (d : ℕ) {ε : ℝ} (he : 0 < ε) (B : Plan) :
    ∃ P : Plan, B.Refines P ∧ ∀ M : ℕ, ∀ [Fact M.Prime], P.Fits M →
      (∀ x, P.K M x = (‖P.K M x‖:ℂ)) ∧ cmean (P.K M) = 1 ∧
      (∀ a : ZMod M, Fejer.fourier (P.K M) a =
        ((P.W-Fejer.length ((P.Q:ZMod M)*a):ℕ):ℂ) / P.W) ∧
      ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
        Plan.Structured P.Q P.R (smooth N (P.K M) f) ∧
        moment d (cut N M f - smooth N (P.K M) f) ≤ ε^(2^(d+1)) := by
  obtain ⟨P,hb,hg⟩ := B.stronger hi d he
  exact ⟨P,hb,fun M _ hm => ⟨(P.prob hm).1,(P.prob hm).2,multiplier (P.nz hm) hm,
    fun N hn f hf => ⟨P.structured hm hn hf,hg M hm N hn f hf⟩⟩⟩

end Pythagorean.Cube.FH

