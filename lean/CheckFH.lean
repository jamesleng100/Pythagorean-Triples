import Pythagorean.FrantzikinakisHost

/-!
# Standalone checks for the Frantzikinakis–Host theorems

Run after building just Pythagorean.FrantzikinakisHost. The two examples
spell out the conclusions using Mathlib arithmetic functions and cyclic
convolutions, respectively. The project-wide audit lives in Check.lean.
-/

open Finset MeasureTheory Pythagorean.Cube Pythagorean.Concentration

#print Scale.Inverse
#print Scale.Character
#print Scale.Lower
#print FH.Multiplicative
#print FH.gowers
#check FH.theorem_1_1
#check FH.theorem_2_1
#check FH.theorem_3_3
#check FH.theorem_8_1
#check FH.maximal_law
#check FH.theorem_1_1_two
#check FH.theorem_2_1_two

#print axioms FH.theorem_1_1
#print axioms FH.theorem_2_1
#print axioms FH.theorem_3_3
#print axioms FH.theorem_8_1
#print axioms FH.maximal_law
#print axioms FH.theorem_1_1_two
#print axioms FH.theorem_2_1_two

-- Theorem 1.1 on the actual cycle of length N, including composite N.
example (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∃ Q R N₀ : ℕ, 0 < Q ∧ 0 < R ∧ 0 < N₀ ∧
      ∀ N : ℕ, ∀ [NeZero N], N₀ ≤ N →
        ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
          ∃ g : ℕ → ℂ, ∃ u : ZMod N → ℂ,
            (∀ n ∈ Icc 1 N, f n = g n + u n) ∧
            (∀ n ∈ Icc 1 N, ‖g n‖ ≤ 1) ∧
            (∀ n ∈ Icc 1 (N-Q), ‖g (n+Q) - g n‖ ≤ (R:ℝ)/N) ∧
            FH.gowers s u ≤ ε := by
  obtain ⟨Q,R,N₀,hq,hr,h₀,h⟩ := FH.theorem_1_1 hi hs he
  refine ⟨Q,R,N₀,hq,hr,h₀,?_⟩
  intro N _ hn f hf hb
  obtain ⟨g,u,ha,hg,hl,hu⟩ := h N hn _ (FH.of_arithmetic hf hb)
  exact ⟨g,u,ha,fun n _ => hg n,fun n _ => hl n,hu⟩

-- Theorem 2.1. The period is chosen before the two lengths. The
-- structured part and the structured part plus error are convolutions.
example (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (ν : Measure FH.functions) [IsProbabilityMeasure ν],
      ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∀ N M : ℕ, ∀ [Fact M.Prime], 2*B ≤ N → N ≤ M →
          ∃ K L : ZMod M → ℂ, FH.PositiveKernel K ∧ FH.PositiveKernel L ∧
            (∀ f : FH.functions, ∃ g u e : ZMod M → ℂ,
              FH.cut N M f.val = g + u + e ∧
              g = FH.conv K (FH.cut N M f.val) ∧
              g + e = FH.conv L (FH.cut N M f.val) ∧
              (∀ x, ‖g (x+Q) - g x‖ ≤ (R:ℝ)/M) ∧
              (∀ a, Fejer.fourier g a ≠ 0 →
                ∃ p : ℕ, p < Q ∧ ∃ z : ℤ, |(a.val:ℝ)/M - (p:ℝ)/Q - z| ≤ (R:ℝ)/M) ∧
              FH.gowers s u ≤ 1/G Q R ε) ∧
            avg (fun x => ∫ f : FH.functions, ‖(FH.conv L (FH.cut N M f.val) -
              FH.conv K (FH.cut N M f.val)) x‖ ∂ν) ≤ ε := by
  obtain ⟨B,hb,h⟩ := FH.theorem_2_1 hi hs he G hg
  refine ⟨B,hb,?_⟩
  intro ν _
  obtain ⟨Q,R,hq,hq',hr,hr',ha⟩ := h ν
  refine ⟨Q,R,hq,hq',hr,hr',?_⟩
  intro N M _ hn hm
  obtain ⟨K,L,hk,hl,ht⟩ := ha M (hn.trans hm)
  obtain ⟨hv,hw⟩ := ht N hn hm
  simp only [FH.conv_cut hm]
  refine ⟨K,L,hk,hl,?_,hw⟩
  intro f
  obtain ⟨h₁,h₂,⟨_,h₃,h₄⟩,h₅⟩ := hv f.val f.property.1
  exact ⟨smooth N K f.val,FH.Noise N L f.val,FH.Error N K L f.val,h₁,rfl,h₂,h₃,h₄,h₅⟩
