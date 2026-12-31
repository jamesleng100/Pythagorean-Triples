import Pythagorean.GaussianKatai

/-!
# The positive-density form of the rotation criterion
-/

noncomputable section

namespace Pythagorean.Gaussian

open Filter Finset Set Concentration
open scoped Classical Topology

def location (p : Param) : Lattice := (p.m,p.n)

theorem location_inj : Function.Injective location := by
  intro p q he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact param_injective (Prod.ext (Int.ofNat_injective h₁) (Int.ofNat_injective h₂))

def occurs (E : ℕ → Set Param) (N : ℕ) (z : Lattice) :=
  ∃ p ∈ triangle N, p ∈ E N ∧ location p = z

def mark (E : ℕ → Set Param) (N : ℕ) (z : Lattice) : ℂ :=
  if occurs E N z then 1 else 0

def negligible (E : ℕ → Set Param) :=
  Tendsto (fun N => area ((E N).indicator fun _ => (1:ℝ)) N) atTop (𝓝 0)

def vanishes (E : ℕ → Lattice → Prop) :=
  Tendsto (fun N => (∑ z ∈ box N, flag (E N z)) / scale N) atTop (𝓝 0)

def paired {p q : ℕ} (t : Turn p) (u : Turn q) (E : ℕ → Set Param)
    (N : ℕ) (z : Lattice) :=
  occurs E N (t.apply z) ∧ occurs E N (u.apply z)

theorem point_of_mem {N : ℕ} {a : Param} (h : a ∈ triangle N) :
    ∃ x : Grid.Square N, point x = location a := by
  have ha := (mem_triangle _ _).mp h
  exact ⟨(⟨_,Nat.lt_succ_of_le ha⟩,⟨_,a.hnm.trans_le (Nat.le_succ_of_le ha)⟩),rfl⟩

theorem mark_support (E : ℕ → Set Param) (N : ℕ) : Supported N (mark E N) := by
  intro z hz
  have hh : occurs E N z := by by_contra he; simp [mark,he] at hz
  obtain ⟨p,hp,_,rfl⟩ := hh
  exact point_of_mem hp

theorem mark_total (E : ℕ → Set Param) (N : ℕ) :
    (total N (mark E N)).re =
      ∑ p ∈ triangle N, (E N).indicator (fun _ => (1:ℝ)) p := by
  let f := fun (x : Grid.Square N) (p : Param) => if p ∈ E N ∧ location p = point x then (1:ℝ) else 0
  have h₁ (x : Grid.Square N) :
      (mark E N (point x)).re = ∑ p ∈ triangle N, f x p := by
    by_cases he : occurs E N (point x)
    · obtain ⟨p,hp,hE,he'⟩ := he
      rw [sum_eq_single_of_mem p hp]
      · simp [mark,show occurs E N (point x) from ⟨p,hp,hE,he'⟩,f,hE,he']
      · intro q _ hne
        exact if_neg fun h => hne (location_inj (h.2.trans he'.symm))
    · rw [mark,if_neg he,Complex.zero_re]
      exact (sum_eq_zero (fun p hp => if_neg fun h => he ⟨p,hp,h⟩)).symm
  rw [total,Complex.re_sum]
  simp only [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨x,hx⟩ := point_of_mem hp
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · by_cases he : p ∈ E N <;> simp [f,hx,he]
  · intro y _ hne
    exact if_neg fun h => hne (point_inj (h.2.symm.trans hx.symm))

theorem neglect_of_pairs (E : ℕ → Set Param)
    (h : ∀ {p q} (t : Turn p) (u : Turn q), p ≠ q → vanishes (paired t u E)) :
    negligible E := by
  have hd : Decorrelation (mark E) := by
    intro p q t u hn
    have he (N : ℕ) (z : Lattice) :
        cross (mark E N (t.apply z)) (mark E N (u.apply z)) = flag (paired t u E N z) := by
      by_cases ha : occurs E N (t.apply z) <;> by_cases hb : occurs E N (u.apply z) <;>
        simp [cross,mark,flag,paired,ha,hb]
    simpa only [mixed,he] using (show Tendsto
      (fun N => (∑ z ∈ box N, flag (paired t u E N z)) / scale N) atTop (𝓝 0) from h t u hn)
  have ht := katai_real (mark_support E) (fun n z => by unfold mark; split <;> simp) hd
  have hu := ht.const_mul 4
  rw [mul_zero] at hu
  unfold negligible
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with N
    exact div_nonneg (sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [mark_total,area,← mul_div_assoc,div_le_div_iff₀ (by positivity) (scale_pos N)]
  rw [mul_comm (4:ℝ),mul_assoc]
  have hs : scale N ≤ 4 * (N:ℝ)^2 := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
    unfold scale
    nlinarith
  exact mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _)

theorem pair_of_density {E : ℕ → Set Param} (h : ¬ negligible E) :
    ∃ (p q : ℕ) (t : Turn p) (u : Turn q), p ≠ q ∧ ¬ vanishes (paired t u E) := by
  by_contra! hn
  exact h (neglect_of_pairs E (fun t u hne => hn _ _ t u hne))

end Pythagorean.Gaussian

