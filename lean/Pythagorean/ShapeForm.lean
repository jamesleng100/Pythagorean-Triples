import Pythagorean.ProductDensity

/-!
# A common interface for concentration on the three entries
-/

noncomputable section

namespace Pythagorean.Concentration

inductive ShapeForm
  | first
  | quad (f : Form)

namespace ShapeForm

abbrev split := quad .split
abbrev norm := quad .norm

variable {N p q : ℕ} (f : ShapeForm)

def value : Param → ℕ := match f with
  | .first => Param.first
  | .quad h => h.value

def zero {d : ℕ} (t : Pair d) : Prop := match f with
  | .first => productRoot t
  | .quad h => h.zero t

theorem value_pos (a : Param) : 0 < f.value a := by
  cases f with
  | first => exact a.first_pos
  | quad h => exact h.value_pos a

theorem value_le (a : Param) : f.value a ≤ 2 * a.m^2 := by
  cases f with
  | first =>
    change 2 * a.m * a.n ≤ _
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_left _ a.hnm.le
  | quad h => exact h.value_le a

theorem zero_iff (g : Grid) (d : ℕ) (x : Grid.Square N) :
    f.zero (reduction g d x) ↔ d ∣ f.value (g.shape x) := by
  cases f with
  | first =>
    rw [← ZMod.natCast_eq_zero_iff]
    change 2 * (g.m x : ZMod d) * (g.n x : ZMod d) = 0 ↔
      (↑(2 * g.m x * g.n x) : ZMod d) = 0
    simp only [Nat.cast_mul,Nat.cast_two]
  | quad h => exact h.zero_iff g d x

def indicator (g : Grid) (p : ℕ) (x : Grid.Square N) := flag (p ∣ f.value (g.shape x))

def density (p : ℕ) [NeZero p] := avg (fun t : Pair p => flag (f.zero t))

theorem density_bounds (p : ℕ) [NeZero p] : 0 ≤ f.density p ∧ f.density p ≤ 1 :=
  ⟨avg_nonneg fun _ => (flag_bounds _).1,avg_le fun _ => (flag_bounds _).2⟩

theorem pair_law [NeZero p] (g : Grid) (hp : p.Coprime g.Q) (hd : p ≤ N+1) :
    |avg (fun x : Grid.Square N => f.indicator g p x) - f.density p| ≤ 3 * (p:ℝ) / (N+1) := by
  simpa only [indicator,density,f.zero_iff] using residue_estimate g hp hd f.zero

theorem joint_law [NeZero p] [NeZero q] (g : Grid) (h : p.Coprime q)
    (hc : (p*q).Coprime g.Q) (hd : p*q ≤ N+1) :
    |avg (fun x : Grid.Square N => f.indicator g p x * f.indicator g q x) -
      f.density p * f.density q| ≤ 3 * (↑(p*q) : ℝ) / (N+1) := by
  simpa only [indicator,density,f.zero_iff] using joint_estimate g h hc hd f.zero f.zero

variable [Fact p.Prime]

theorem prime_density : f.density p ≤ 2 / (p:ℝ) := by
  cases f with
  | first => exact cross_density
  | quad h => exact h.prime_density

theorem square_density (hp : 2 < p) : f.density (p^2) ≤ 3 / (p:ℝ)^2 := by
  cases f with
  | first => exact cross_square hp
  | quad h => exact h.square_density hp

theorem large_prime_bound (g : Grid) (hu : p.Coprime g.Q) :
    avg (fun x : Grid.Square N => f.indicator g p x) ≤ packing g.size / p := by
  cases f with
  | first =>
    by_cases hp : 2 < p
    · exact first_bound hp g hu
    have he : p = 2 := le_antisymm (le_of_not_gt hp) (Fact.out : p.Prime).two_le
    refine (avg_le (fun x : Grid.Square N =>
      (flag_bounds (p ∣ (g.shape x).first)).2)).trans ?_
    rw [he,packing]
    norm_num
    nlinarith [sq_nonneg (g.size:ℝ)]
  | quad h => exact h.large_prime_bound g hu

end ShapeForm

end Pythagorean.Concentration

