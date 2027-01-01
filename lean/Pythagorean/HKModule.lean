import Pythagorean.HKBase

/-!
# The version with a coefficient from the lower factor
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

/-- A bounded coefficient in the preceding factor, expressed by orthogonality
to bounded arrays whose U^(d+1) norm tends to zero. -/
def InFactor (d : ℕ) (b : S.Arr) : Prop :=
  ∀ f : S.Arr, Disk f → Null d f → Silent (f*b)

/-- Detection in one rank-one module. The coefficient need not be a phase.
This is the part of the higher-order Fourier decomposition used here. -/
def ModuleInverse : Prop :=
  ∀ S : Scale, ∀ d : ℕ, 0 < d → ∀ f : S.Arr, Disk f → ¬Null (d+1) f →
    ∃ p : S.Ph, Character d p ∧ ∃ b : S.Arr, Disk b ∧ InFactor d b ∧
      ¬ Silent (f * val p * b)

/-- Demodulation by a character leaves a nonzero lower-factor projection. -/
def RankOne : Prop :=
  ∀ S : Scale, ∀ d : ℕ, 0 < d → ∀ f : S.Arr, Disk f → ¬Null (d+1) f →
    ∃ p : S.Ph, Character d p ∧ ¬Null d (f * val p)

theorem ModuleInverse.rank_one (h : ModuleInverse) : RankOne := by
  intro S d hd f hf hn
  obtain ⟨p,hp,b,_,hb,hs⟩ := h S d hd f hf hn
  exact ⟨p,hp,fun hz => hs (hb _ (hf.twist p) hz)⟩

theorem RankOne.tower (h : RankOne) (S : Scale) (n : ℕ) : Algebra S n ∧ Detect S n := by
  induction n with
  | zero => exact ⟨algebra_zero,base⟩
  | succ n ih =>
    have ha := lift_one ih.1 ih.2
    refine ⟨ha,?_⟩
    intro f hf hn
    obtain ⟨p,hp,hu⟩ := h S (n+1) (Nat.succ_pos n) f hf hn
    obtain ⟨q,hq,hs⟩ := ih.2 _ (hf.twist p) hu
    exact ⟨p*q,hp.mul hq.next ha,by rw [val_mul,← mul_assoc]; exact hs⟩

theorem ModuleInverse.tower (h : ModuleInverse) (S : Scale) (n : ℕ) : Algebra S n ∧ Detect S n :=
  h.rank_one.tower S n

theorem RankOne.inverse (h : RankOne) : Inverse :=
  fun S d _ f hf _ hn => (h.tower S d).2 f hf hn

theorem Inverse.with_coefficient (h : Inverse) : ModuleInverse := by
  intro S d hd f hf hn
  obtain ⟨p,hp,hs⟩ := (h.factors S d).2 f hf hn
  refine ⟨p,hp,1,fun i x => by simp,?_,by simpa only [mul_one] using hs⟩
  intro g _ hg
  rw [mul_one]
  exact hg.mean

theorem module_iff : ModuleInverse ↔ Inverse :=
  ⟨fun h => h.rank_one.inverse,Inverse.with_coefficient⟩

theorem rank_one_iff : RankOne ↔ Inverse :=
  ⟨RankOne.inverse,fun h => h.with_coefficient.rank_one⟩

end Pythagorean.Cube.Scale
