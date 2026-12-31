import Pythagorean.AbsoluteAtoms

/-!
# Freezing auxiliary parameters by averaging

The map reconstructing the old variables need only be surjective
onto the original box. It may be defined arbitrarily off a sublattice.
-/

noncomputable section

namespace Pythagorean.Faces

open Finset Filter Concentration
open scoped Classical Topology

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]

theorem cube_estimate (R : Type) [Fintype R] (D N : ℕ) :
    ((cube R D N).card : ℝ) ≤ (2*(D:ℝ)+1)^Fintype.card R * total R N := by
  have hc : (Icc (-(↑(D*N:ℕ):ℤ)) (D*N:ℕ)).card = 2*(D*N)+1 := by
    rw [Int.card_Icc]
    omega
  rw [cube,Fintype.card_piFinset,prod_const,card_univ,hc]
  unfold total
  push_cast
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) N]

theorem cube_nonempty (R : Type) [Fintype R] (D N : ℕ) : (cube R D N).Nonempty :=
  ⟨0,mem_cube.mpr fun i => by simp only [Pi.zero_apply,abs_zero]; positivity⟩

def Covers (C D L : ℕ) (ρ : Tuple R → Tuple J → Tuple I) :=
  ∀ N x, x ∈ cube I C N → ∃ r ∈ cube R D N, ∃ y ∈ cube J L N, ρ r y = x

def unpack (ρ : Tuple R → Tuple J → Tuple I) (r : ℕ → Tuple R) (u : Sample J) :
    Sample I := (u.1,ρ (r u.1) u.2)

theorem freeze_to {C D L : ℕ} {E : Set (Sample I)} (he : ¬ Thin C E)
    (U : Tuple R → Set (Sample J)) (ρ : Tuple R → Tuple J → Tuple I)
    (h : ∀ N x, x ∈ cube I C N → (N,x) ∈ E →
      ∃ r ∈ cube R D N, ∃ y ∈ cube J L N, ρ r y = x ∧ (N,y) ∈ U r)
    (hd : Fintype.card I = Fintype.card R + Fintype.card J) :
    ∃ r : ℕ → Tuple R, ¬ Thin L {u | u ∈ U (r u.1)} := by
  let g := fun (n : ℕ) (x : Tuple I) => flag ((n,x) ∈ E)
  let f := fun n (t : Tuple R) => ∑ y ∈ cube J L n, flag ((n,y) ∈ U t)
  choose r _ hr using fun n => exists_max_image (cube R D n) (f n) (cube_nonempty R D n)
  refine ⟨r,fun ht => he ?_⟩
  let M := (2*(D:ℝ)+1)^Fintype.card R
  have hb (n : ℕ) : (∑ x ∈ cube I C n, g n x) ≤ M * total R n * f n (r n) := by
    let b := cube R D n ×ˢ cube J L n
    let u := Function.uncurry ρ
    let c := b.filter fun p => (n,p.2) ∈ U p.1
    have hh : ((cube I C n).filter fun x => (n,x) ∈ E) ⊆ c.image u := by
      intro x hx
      obtain ⟨hb,he'⟩ := mem_filter.mp hx
      obtain ⟨t,ht,y,hy,hy',hm⟩ := h n x hb he'
      exact mem_image.mpr ⟨(t,y),mem_filter.mpr ⟨mem_product.mpr ⟨ht,hy⟩,hm⟩,hy'⟩
    have hh' : (∑ x ∈ cube I C n, g n x) ≤ ∑ p ∈ b, flag ((n,p.2) ∈ U p.1) := by
      dsimp only [g]
      rw [fiber_card,fiber_card]
      exact Nat.cast_le.mpr ((card_le_card hh).trans card_image_le)
    refine hh'.trans ?_
    rw [show b = cube R D n ×ˢ cube J L n from rfl,sum_product]
    change (∑ t ∈ cube R D n, f n t) ≤ _
    refine (sum_le_sum (hr n)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cube_estimate R D n)
      (sum_nonneg fun _ _ => (flag_bounds _).1)
  change Tendsto (fun n => f n (r n) / total J n) atTop (𝓝 0) at ht
  have hl := ht.const_mul M
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (total_pos _ _).le) ?_
  intro n
  have hh : total I n = total R n * total J n := by rw [total,hd,pow_add]; rfl
  refine (div_le_div_of_nonneg_right (hb n) (total_pos I n).le).trans_eq ?_
  dsimp only
  rw [hh,mul_right_comm M,mul_comm (total R n),mul_div_mul_right _ _ (total_pos R n).ne',
    mul_div_assoc]

theorem freeze {C D L : ℕ} {E : Set (Sample I)} (he : ¬ Thin C E)
    (ρ : Tuple R → Tuple J → Tuple I) (h : Covers C D L ρ)
    (hd : Fintype.card I = Fintype.card R + Fintype.card J) :
    ∃ r : ℕ → Tuple R, ¬ Thin L (unpack ρ r ⁻¹' E) := by
  exact freeze_to he (fun t => {u | (u.1,ρ t u.2) ∈ E}) ρ (D := D) (by
    intro N x hx hx'
    obtain ⟨t,ht,y,hy,hy'⟩ := h N x hx
    exact ⟨t,ht,y,hy,hy',by change (N,ρ t y) ∈ E; rwa [hy']⟩) hd

end Pythagorean.Faces

