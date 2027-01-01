import Pythagorean.FHCyclic
import Pythagorean.FHSpace
import Pythagorean.FHGowers
import Pythagorean.FHSpecified
import Pythagorean.FHMaximal
import Pythagorean.FHSupport

/-!
# Frantzikinakis–Host structure theorems in the usual Gowers norm notation
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

/-- Theorem 1.1 of arXiv:1403.0945. This holds for all sufficiently large
lengths, including composite lengths. The order s is the Gowers order. -/
theorem theorem_1_1 (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q R L : ℕ, 0 < Q ∧ 0 < R ∧ 0 < L ∧ ∀ N : ℕ, ∀ [NeZero N], L ≤ N →
      ∀ f : ℕ → ℂ, Multiplicative f → ∃ g : ℕ → ℂ, ∃ u : ZMod N → ℂ,
        (∀ n ∈ Icc 1 N, f n = g n + u n) ∧
        (∀ n, ‖g n‖ ≤ 1) ∧
        (∀ n, ‖g (n+Q) - g n‖ ≤ (R:ℝ)/N) ∧
        gowers s u ≤ ε := by
  obtain ⟨Q,R,L,hq,hr,hl,ht⟩ := structure_all_lengths (of_inverse hi (s-1)) hs he
  refine ⟨Q,R,L,hq,hr,hl,?_⟩
  intro N hN hn f hf
  obtain ⟨g,u,ha,hb,hc,hd⟩ := ht N hn f hf
  exact ⟨g,u,ha,hb,hc,(gowers_le_iff _ _ he.le).mpr hd⟩

/-- The common-kernel version on prime cycles. See structure_I_explicit
for the exact multiplier and threshold for the choice of the parameters. -/
theorem prime_cycle (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∃ Q R : ℕ, 0 < Q ∧ 0 < R ∧ ∀ M : ℕ, ∀ [Fact M.Prime], 2*R ≤ M →
      ∃ K : ZMod M → ℂ, PositiveKernel K ∧ Kernel Q R K ∧
        ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
          ∃ g u : ZMod M → ℂ, cut N M f = g + u ∧ g = smooth N K f ∧
            (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖g (x+Q) - g x‖ ≤ (R:ℝ)/M) ∧
            (∀ a, Fejer.fourier g a ≠ 0 → Arc Q R a) ∧
            (∀ x, ‖u x‖ ≤ 2) ∧ gowers s u ≤ ε := by
  obtain ⟨Q,R,hq,hr,ht⟩ := structure_I hi (s-1) he
  refine ⟨Q,R,hq,hr,?_⟩
  intro M hM hm
  obtain ⟨K,hk,hk',hker,h⟩ := ht M hm
  refine ⟨K,⟨hk,hk'⟩,hker,?_⟩
  intro N hn f hf
  obtain ⟨⟨hb,hl,ha⟩,hu⟩ := h N hn f hf
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hu
  refine ⟨smooth N K f,cut N M f - smooth N K f,by abel,rfl,hb,hl,ha,?_,
    (gowers_le_iff _ _ he.le).mpr hu⟩
  intro x
  exact (norm_sub_le _ _).trans ((add_le_add (cut_bound hf.disk x) (hb x)).trans_eq (by norm_num))

/-- Theorem 2.1 with Q and R fixed before the length, as in the theorem statement.
The choice depends on the probability law, but its bound does not. Both kernels on a
given cycle are common to all sufficiently long prefixes and all functions. -/
theorem theorem_2_1 (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
      ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∀ M : ℕ, ∀ [Fact M.Prime], 2*B ≤ M →
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          ∀ N : ℕ, 2*B ≤ N → N ≤ M →
          (∀ f, Multiplicative f →
            cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
            smooth N K f + Error N K L f = smooth N L f ∧
            Plan.Structured Q R (smooth N K f) ∧
            gowers s (Noise N L f) ≤ 1/G Q R ε) ∧
          avg (fun x => ∫ f : functions, ‖Error N K L f.val x‖ ∂ν) ≤ ε :=
  fixed_gowers (of_inverse hi (s-1)) hs he G hg

/-- The fixed-parameter statement for U² is unconditional. -/
theorem theorem_2_1_two {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
      ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∀ M : ℕ, ∀ [Fact M.Prime], 2*B ≤ M →
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          ∀ N : ℕ, 2*B ≤ N → N ≤ M →
          (∀ f, Multiplicative f →
            cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
            smooth N K f + Error N K L f = smooth N L f ∧
            Plan.Structured Q R (smooth N K f) ∧
            gowers 2 (Noise N L f) ≤ 1/G Q R ε) ∧
          avg (fun x => ∫ f : functions, ‖Error N K L f.val x‖ ∂ν) ≤ ε :=
  fixed_gowers (s := 2) order_two le_rfl he G hg

/-- Theorem 2.1 with the quantifier order in the proof in §8.10.
The bound B is chosen before the cycle length, the prefix and the law.
The two kernels are chosen before the individual function. -/
theorem theorem_2_1_by_length (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ M → N ≤ M →
      ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
        ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          (∀ f, Multiplicative f →
            cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
            smooth N K f + Error N K L f = smooth N L f ∧
            Plan.Structured Q R (smooth N K f) ∧
            gowers s (Noise N L f) ≤ 1/G Q R ε) ∧
          avg (fun x => ∫ f : functions, ‖Error N K L f.val x‖ ∂ν) ≤ ε := by
  obtain ⟨B,hb,ht⟩ := structure_law (of_inverse hi (s-1)) he G hg
  refine ⟨B,hb,?_⟩
  intro M N hM hm hn ν hν
  obtain ⟨Q,R,hq,hq',hr,hr',K,L,hk,hl,h,ha⟩ := ht M N hm hn ν
  refine ⟨Q,R,hq,hq',hr,hr',K,L,hk,hl,?_,ha⟩
  intro f hf
  obtain ⟨⟨h₁,h₂⟩,hst,_,_,_,hu⟩ := h f hf
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hu
  exact ⟨h₁,h₂,hst,(gowers_le_iff _ _ (one_div_pos.mpr (hg Q R hq hr)).le).mpr hu⟩

/-- Unconditional U² case on the original cycle. -/
theorem theorem_1_1_two {ε : ℝ} (he : 0 < ε) :
    ∃ Q R L : ℕ, 0 < Q ∧ 0 < R ∧ 0 < L ∧ ∀ N : ℕ, ∀ [NeZero N], L ≤ N →
      ∀ f : ℕ → ℂ, Multiplicative f → ∃ g : ℕ → ℂ, ∃ u : ZMod N → ℂ,
        (∀ n ∈ Icc 1 N, f n = g n + u n) ∧
        (∀ n, ‖g n‖ ≤ 1) ∧
        (∀ n, ‖g (n+Q) - g n‖ ≤ (R:ℝ)/N) ∧
        gowers 2 u ≤ ε := by
  obtain ⟨Q,R,L,hq,hr,hl,ht⟩ := structure_all_lengths (s := 2) order_two le_rfl he
  refine ⟨Q,R,L,hq,hr,hl,?_⟩
  intro N hN hn f hf
  obtain ⟨g,u,ha,hb,hc,hd⟩ := ht N hn f hf
  exact ⟨g,u,ha,hb,hc,(gowers_le_iff _ _ he.le).mpr hd⟩

/-- Unconditional U² case with the prefix allowed to be arbitrarily short. -/
theorem theorem_2_1_two_by_length {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ M → N ≤ M →
      ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
        ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          (∀ f, Multiplicative f →
            cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
            smooth N K f + Error N K L f = smooth N L f ∧
            Plan.Structured Q R (smooth N K f) ∧
            gowers 2 (Noise N L f) ≤ 1/G Q R ε) ∧
          avg (fun x => ∫ f : functions, ‖Error N K L f.val x‖ ∂ν) ≤ ε := by
  obtain ⟨B,hb,ht⟩ := structure_law order_two he G hg
  refine ⟨B,hb,?_⟩
  intro M N hM hm hn ν hν
  obtain ⟨Q,R,hq,hq',hr,hr',K,L,hk,hl,h,ha⟩ := ht M N hm hn ν
  refine ⟨Q,R,hq,hq',hr,hr',K,L,hk,hl,?_,ha⟩
  intro f hf
  obtain ⟨⟨h₁,h₂⟩,hst,_,_,_,hu⟩ := h f hf
  exact ⟨h₁,h₂,hst,(gowers_le_iff _ _ (one_div_pos.mpr (hg Q R hq hr)).le).mpr hu⟩

end Pythagorean.Cube.FH

