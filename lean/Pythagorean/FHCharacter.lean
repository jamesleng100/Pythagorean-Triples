import Pythagorean.FHKatai
import Pythagorean.FHInterval
import Pythagorean.HKBase
import Pythagorean.HKSeparate

/-!
# Multiplicative functions are orthogonal to genuinely higher characters
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Scale

variable {S : Scale} {d : ℕ} {p : S.Ph} {f : ℕ → ℕ → ℂ} {N : ℕ → ℕ}

def segment (S : Scale) (N : ℕ → ℕ) (f : ℕ → ℕ → ℂ) : S.Arr :=
  fun i => cut (N i) (S.M i) (f i)

def sample (p : S.Ph) (i n : ℕ) := Scale.val p i n

theorem sample_bound (p : S.Ph) (i : ℕ) : Bounded (sample p i) :=
  fun _ _ => (val_norm p i _).le

theorem prefix_silent (hN : ∀ i, N i ≤ S.M i) (f : ℕ → ℕ → ℂ) (p : S.Ph) :
    Silent (segment S N f * Scale.val p) ↔
    Tendsto (fun i => part (S.M i) (N i) (fun n => f i n * sample p i n)) S.U (𝓝 0) := by
  simp only [Silent,segment,Pi.mul_apply,cut_sum (hN _),part,sample]

theorem descend {a : S.Arr} (h : Null (d+1) a) : Null 1 a := by
  induction d with
  | zero => exact h
  | succ n ih => exact ih h.prev

theorem character_separated (hi : Inverse) (hp : Character (d+1) p)
    (hl : ¬ Lower (d+1) p) (hN : ∀ i, N i ≤ S.M i) : Separated S N (sample p) := by
  intro a b _ _ hab
  have hu := descend (hp.uncorrelated (hi.factors S) hl hab)
  have he (i : ℕ) (n : ℕ) : Scale.val (stretch a p / stretch b p) i n =
      sample p i (a*n) * conj (sample p i (b*n)) := by
    simp only [sample,Scale.val,Scale.stretch,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply,
      Circle.coe_mul,Circle.coe_inv_eq_conj,Nat.cast_mul]
  have ht := interval_cancel (disk_val _) hu (H := fun i => N i / b)
    (fun i => (Nat.div_le_self _ _).trans (hN i))
  simp only [he] at ht
  exact ht

theorem higher_orthogonal (hi : Inverse) (hp : Character (d+1) p) (hl : ¬ Lower (d+1) p)
    (hN : ∀ i, N i ≤ S.M i) (hf : ∀ i, Multiplicative (f i)) :
    Silent (segment S N f * Scale.val p) :=
  (prefix_silent hN f p).mpr (katai hN hf (sample_bound p) (character_separated hi hp hl hN))

theorem shift_orthogonal (hi : Inverse) (hp : Character (d+1) p) (hl : ¬ Lower (d+1) p)
    (hN : ∀ i, N i ≤ S.M i) (hf : ∀ i, Multiplicative (f i)) (a : S.Vec) :
    Silent (segment S N f * Scale.val (translatePh a p)) := by
  have ha := (hi.factors S (d+1)).1
  refine higher_orthogonal hi (hp.shift a ha) (fun h => hl ?_) hN hf
  have he : (delta a p)⁻¹ * translatePh a p = p := by
    funext i x
    simp only [delta,translatePh,Pi.mul_apply,Pi.inv_apply,inv_div,div_mul_cancel]
  exact he ▸ (hp a).inv.mul h ha

end Pythagorean.Cube.FH

