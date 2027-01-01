import Pythagorean.HKConjugate
import Pythagorean.HKChoose

/-!
# Higher characters preserve nullity by the derivative identity
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

def Stable (d : ℕ) (p : S.Ph) :=
  ∀ f : S.Arr, Disk f → Null d f → Null d (f * val p)

def Algebra (S : Scale) (d : ℕ) :=
  ∀ p : S.Ph, Lower d p → Stable d p

def Detect (S : Scale) (d : ℕ) :=
  ∀ f : S.Arr, Disk f → ¬ Null (d+1) f →
    ∃ p : S.Ph, Character d p ∧ ¬ Silent (f * val p)

variable {d : ℕ} {p q : S.Ph}

theorem Stable.lower (h : Stable d p) : Lower d p :=
  fun _ hf hn => (h _ hf hn).mean

theorem Stable.mul (h : Stable d p) (hq : Stable d q) : Stable d (p*q) := by
  intro f hf hn
  rw [val_mul,← mul_assoc]
  exact hq _ (hf.twist p) (h _ hf hn)

theorem stable_char (ha : Algebra S d) (hp : Character d p) : Stable (d+1) p := by
  intro f hf hn
  have he (g : S.Arr) : Null (d+1) g ↔
      Tendsto (fun i => avg fun t => moment d (diff t (g i))) S.U (𝓝 0) := by
    simp only [Null,moment]
  rw [he] at hn ⊢
  refine pass_mean (S := S) (X := S.G) _ _ (fun i t => moment_nn _ _)
    (fun i t => moment_nn _ _) (fun i t => moment_bound _ (fun x => ?_)) hn ?_
  · rw [diff,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hf.twist p _ _) (norm_nonneg _) (hf.twist p _ _)
  intro t ht
  have hg := ha _ (hp t) _ (hf.derivative t) ht
  have hm : deriv t f * val (delta t p) = deriv t (f * val p) := by
    rw [val_delta]
    funext i
    exact (diff_mul (f i) (val p i) (t i)).symm
  rw [hm] at hg
  exact hg

theorem Character.next (h : Character d p) : Character (d+1) p := fun t => (h t).next

theorem Character.one : Character d (1 : S.Ph) := by
  intro t
  have he : delta t 1 = 1 := by funext i x; simp [delta]
  rw [he]
  exact Lower.one

theorem lift_one (ha : Algebra S d) (hi : Detect S d) : Algebra S (d+1) := by
  intro p hp f hf hn
  by_contra hu
  obtain ⟨q,hq,hc⟩ := hi _ (hf.twist p) hu
  apply hc
  rw [mul_right_comm]
  exact hp _ (hf.twist q) (stable_char ha hq f hf hn)

theorem algebra_zero : Algebra S 0 :=
  fun _ hp f hf hn => null_iff.mpr (hp f hf hn)

end Pythagorean.Cube.Scale

