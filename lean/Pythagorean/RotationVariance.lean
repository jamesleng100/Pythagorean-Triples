import Pythagorean.GaussianResidue

/-!
# The number of chosen split prime divisors has bounded variance
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Finset Filter
open scoped Topology

abbrev Family (s : Finset ℕ) := (i : s) → Turn i.val

def mass (s : Finset ℕ) := ∑ i : s, 1/(i.val:ℝ)

theorem family_exists (M : ℝ) :
    ∃ (s : Finset ℕ) (_ : Family s), M < mass s := by
  obtain ⟨s,hs,h⟩ := large_family M
  have ht (i : s) := Turn.create (hs _ i.property).1 (hs _ i.property).2
  refine ⟨s,fun i => Classical.choice (ht i),?_⟩
  rwa [mass,Finset.sum_coe_sort s (fun i => 1/(i:ℝ))]

variable {s : Finset ℕ} (T : Family s) {N : ℕ}

def count (x : Grid.Square N) := ∑ i : s, (T i).dividesAt x

theorem mass_bounds (i : s) (h : Turn i.val) :
    0 ≤ 1/(i.val:ℝ) ∧ 1/(i.val:ℝ) ≤ 1 := by
  have hi : (1:ℝ) ≤ i.val := by exact_mod_cast h.prime.pos
  exact ⟨by positivity,div_le_self zero_le_one hi⟩

theorem bound_error (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, d ≤ n+1 ∧ 3*(d:ℝ) / (n+1) ≤ ε := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := 3*(d:ℝ))).div_atTop ht
  filter_upwards [eventually_ge_atTop d,hh.eventually (gt_mem_nhds hε)] with n hn he
  exact ⟨hn.trans (Nat.le_succ _),he.le⟩

theorem variance :
    ∀ᶠ N : ℕ in atTop, avg (fun x : Grid.Square N => (count T x - mass s)^2) ≤
      2 * mass s + 1 := by
  let ε := 1 / (3*(Fintype.card ↥s:ℝ)^2+1)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_all.mpr (fun i : s => bound_error i.val hε),
    eventually_all.mpr (fun i : s => eventually_all.mpr
      (fun j : s => bound_error (i.val * j.val) hε))] with N h₁ h₂
  let c := fun i : s => 1/(i.val:ℝ)
  let f := fun i : s => fun x : Grid.Square N => (T i).dividesAt x
  have he (i) : |avg (f i) - c i| ≤ ε :=
    ((T i).single (h₁ i).1).trans (h₁ i).2
  have hu (i) : |c i| ≤ 1 := by
    have h := mass_bounds i (T i)
    rw [abs_of_nonneg h.1]
    exact h.2
  have hv := centered_small_bound (univ : Finset ↥s) (fun i x => f i x - c i)
    (fun _ => 1) (fun i => 2*c i) 1 ε (by simp) hε.le
    (fun i _ => (square_flag_estimate (mass_bounds i (T i)).1
      (mass_bounds i (T i)).2 (he i) (fun _ => flag_bounds _)).trans (by linarith))
    (fun i _ j _ hij => covariance_error (hu i) (hu j) (he i) (he j)
      (((T i).joint (T j) (fun h => hij (Subtype.ext h)) (h₂ i j).1).trans (h₂ i j).2))
  simp only [one_mul,one_pow,sum_sub_distrib,← mul_sum,card_univ] at hv
  refine hv.trans (add_le_add le_rfl ?_)
  have hp : 0 ≤ (Fintype.card ↥s:ℝ)^2 := sq_nonneg _
  unfold ε
  field_simp
  linarith

end Pythagorean.Gaussian

