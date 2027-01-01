import Pythagorean.FHThreshold
import Pythagorean.FHArc

/-!
# Common positive kernels with controllable period and bandwidth
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

structure Plan where
  Q : ℕ
  L : ℕ
  period : 0 < Q
  width : 0 < L

namespace Plan

variable (P : Plan)

def W := P.Q * P.L
def R := ⌈Fejer.cost P.W⌉₊
def Fits (M : ℕ) := 2*P.W ≤ M
def Refines (P' : Plan) := P.Q ∣ P'.Q ∧ P.L ≤ P'.L
def Good (d : ℕ) (ε : ℝ) := ∀ M : ℕ, ∀ [Fact M.Prime], P.Fits M →
  ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f → Small d ε P.Q P.W M N f

theorem period_le : P.Q ≤ P.W := Nat.le_mul_of_pos_right _ P.width

theorem pos : 0 < P.W := P.period.trans_le P.period_le

theorem le_R : Fejer.cost P.W ≤ (P.R:ℝ) := Nat.le_ceil _

theorem size_le : P.W ≤ P.R := by
  apply (Nat.cast_le (α := ℝ)).mp
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*Real.pi*(P.W:ℝ)^2)).trans P.le_R

theorem R_pos : 0 < P.R := P.pos.trans_le P.size_le

variable {M : ℕ} [Fact M.Prime]

def K (M : ℕ) [Fact M.Prime] : ZMod M → ℂ := weight P.Q P.W

theorem nz (hm : P.Fits M) : (P.Q:ZMod M) ≠ 0 := by
  have hl := P.period_le
  have hp := P.pos
  unfold Fits at hm
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => (show P.Q < M by omega).not_ge (Nat.le_of_dvd P.period h)

theorem prob (hm : P.Fits M) :
    (∀ x, P.K M x = (‖P.K M x‖:ℂ)) ∧ cmean (P.K M) = 1 :=
  ⟨weight_real _ _,unit_mean (P.nz hm) hm P.pos⟩

def Structured (Q R : ℕ) (v : ZMod M → ℂ) : Prop :=
  (∀ x, ‖v x‖ ≤ 1) ∧
  (∀ x, ‖v (x+Q) - v x‖ ≤ (R:ℝ)/M) ∧
  (∀ a, Fejer.fourier v a ≠ 0 → Arc Q R a)

theorem structured (hm : P.Fits M) {N : ℕ} (hN : N ≤ M) {f : ℕ → ℂ} (hf : Multiplicative f) :
    Structured P.Q P.R (smooth N (P.K M) f) := by
  rw [← conv_cut hN]
  have hb : ∀ x, ‖cut N M f x‖ ≤ 1 := cut_bound hf.disk
  refine ⟨conv_disk (unit_norm (P.nz hm) hm P.pos) hb,fun x => ?_,fun a ha => ?_⟩
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Fact.out : M.Prime).pos : (0:ℝ) < M)]
    exact (conv_slow (kernel (P.nz hm) P.pos) hb x).trans P.le_R
  apply spectral_arc P.period (P.nz hm) hm P.size_le a
  rw [conv_fourier] at ha
  exact left_ne_zero_of_mul ha

theorem ofAvailable {d : ℕ} {ε : ℝ} (ha : Available d ε) :
    ∃ P' : Plan, P.Refines P' ∧ P'.Good d ε := by
  obtain ⟨r,hr,hs⟩ := ha
  let B : Plan := ⟨P.Q*r.factorial,r+P.L,Nat.mul_pos P.period (Nat.factorial_pos _),by omega⟩
  refine ⟨B,⟨dvd_mul_right _ _,Nat.le_add_left _ _⟩,?_⟩
  intro M hM hm
  apply hs _ _ M (dvd_mul_left _ _) B.period _ hm
  rw [W,mul_comm r]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem stronger (hi : Scale.Inverse) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ P' : Plan, P.Refines P' ∧ P'.Good d ε :=
  P.ofAvailable (threshold hi d he)

def first : Plan := ⟨1,1,one_pos,one_pos⟩

end Plan

end Pythagorean.Cube.FH

