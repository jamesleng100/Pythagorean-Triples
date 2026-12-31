import Pythagorean.ResidueMass

/-!
# Moving the signed interval into a positive interval

Translate by the first multiple of the prime product strictly
above the radius. The length bound is independent of the primes
as soon as the sampling scale exceeds that fixed product.
-/

noncomputable section

namespace Pythagorean.Faces.SieveBox

open Finset Filter Concentration

def offset (B C N : ℕ) := B * (C*N / B + 1)

theorem offset_bounds {B C N : ℕ} (hB : 0 < B) (hn : B ≤ N) :
    C*N < offset B C N ∧ offset B C N ≤ C*N + N := by
  have hx := Nat.mod_add_div (C*N) B
  have hr := Nat.mod_lt (C*N) hB
  rw [offset,mul_add,mul_one]
  omega

def times (s : Finset ℕ) (x : ℤ) := ∑ p ∈ s, flag ((p:ℤ) ∣ x)
def fluctuation (s : Finset ℕ) (x : ℤ) := (times s x - mass s)^2

theorem translated {s : Finset ℕ} {b : ℕ} (h : ∀ p ∈ s, p ∣ b) (x : ℤ)
    (hx : 0 ≤ x + b) : cost s (x+b).toNat = fluctuation s x := by
  have he (p : ℕ) (hp : p ∈ s) : p ∣ (x+b).toNat ↔ (p:ℤ) ∣ x := by
    have hb : (p:ℤ) ∣ b := by exact_mod_cast h p hp
    have hi : p ∣ (x+b).toNat ↔ (p:ℤ) ∣ ((x+b).toNat:ℤ) := by norm_cast
    rw [hi,Int.toNat_of_nonneg hx]
    exact ⟨fun h' => by simpa using dvd_sub h' hb,fun h' => dvd_add h' hb⟩
  have ht : count s (x+b).toNat = times s x :=
    sum_congr rfl fun p hp => congrArg flag (propext (he p hp))
  rw [cost,ht,fluctuation]

def radius (C N : ℕ) := Icc (-(↑(C*N:ℕ):ℤ)) (C*N:ℕ)

theorem signed_cost {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) (hm : 0 < mass s) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∑ x ∈ radius C N, fluctuation s x) ≤
      2 * mass s * ((2*(C:ℝ)+1)*((N:ℝ)+1)) := by
  let B := ∏ p ∈ s, p
  have hB : 0 < B := prod_pos fun p hp => (hs p hp).pos
  let L := fun N : ℕ => (2*C+1)*N
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by omega : 0 < 2*C+1)) tendsto_id
  filter_upwards [eventually_ge_atTop B,ht.eventually (cost_bound hs hm)] with N hn hh
  let b := offset B C N
  let f := fun x : ℤ => (x + b).toNat
  have hb (p) (hp : p ∈ s) : p ∣ b :=
    (dvd_prod_of_mem (fun n => n) hp).trans (dvd_mul_right _ _)
  have h₀ : C*N < b ∧ b ≤ C*N+N := offset_bounds hB hn
  have hx (x : ℤ) (hx : x ∈ radius C N) : 0 < x + b ∧ f x ∈ Icc 1 (L N) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    rw [mem_Icc]
    unfold f L
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hi : Set.InjOn f (radius C N) := by
    intro x hx' y hy' he
    have hv := (hx x hx').1
    have hw := (hx y hy').1
    unfold f at he
    omega
  have hr : (∑ x ∈ radius C N, fluctuation s x) ≤ ∑ n ∈ Icc 1 (L N), cost s n := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show (radius C N).image f ⊆ Icc 1 (L N) from by
        intro y hy
        obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
        exact (hx x hx').2) (fun _ _ _ => sq_nonneg _))
    rw [sum_image hi]
    exact (sum_congr rfl fun x hx' => (translated hb x (hx x hx').1.le).symm).le
  refine (hr.trans hh).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold L
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Pythagorean.Faces.SieveBox

