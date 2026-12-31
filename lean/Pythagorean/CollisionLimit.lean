import Pythagorean.IndependentCharacters

/-!
# Vanishing of the common collision probability

For n characters the mean excess over the deterministic minimum
is linear in n. A simultaneous collision costs a quadratic excess.
-/

noncomputable section

namespace Pythagorean.Recovery

open Filter Set Finset
open scoped Topology

variable {H ι : Type} [Fintype H] {n : ℕ} {u : ι → Weights} {P : Ultrafilter ι}
  {E : Set Param}

theorem collision_limit (x : Param → Fin n → H)
    (h : ∀ i j, i ≠ j → Tendsto (fun l => (u l).mean fun p =>
      sameValue (x p i) (x p j)) P (𝓝 (1/(Fintype.card H:ℝ)))) :
    Tendsto (fun l => (u l).mean fun p => collisions (x p)) P
      (𝓝 ((n:ℝ)^2/Fintype.card H + n*(1-1/(Fintype.card H:ℝ)))) := by
  classical
  let d := 1/(Fintype.card H:ℝ)
  let L := fun i j : Fin n => d + if i = j then 1-d else 0
  have hl (i j) : Tendsto (fun l => (u l).mean fun p => sameValue (x p i) (x p j)) P
      (𝓝 (L i j)) := by
    by_cases he : i = j
    · subst j
      have he' : L i i = 1 := by unfold L; rw [if_pos rfl]; ring
      rw [he']
      simp only [sameValue,if_true,Weights.mean_const]
      exact tendsto_const_nhds
    · simpa [L,he,d] using h i j he
  have ht := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => hl i j
  have hh : (∑ i, ∑ j, L i j) = (n:ℝ)^2/Fintype.card H + n*(1-1/(Fintype.card H:ℝ)) := by
    simp [L,sum_add_distrib,d,div_eq_mul_inv]
    ring
  rw [hh] at ht
  apply ht.congr'
  filter_upwards with l
  simp only [collisions,Weights.mean_sum]

theorem collision_rare [Nontrivial H] (E : Set Param)
    (h : ∀ n : ℕ, ∃ x : Param → Fin n → H,
      (∀ p ∈ E, ∃ a, ∀ i, x p i = a) ∧
      ∀ i j, i ≠ j → Tendsto (fun l => (u l).mean fun p =>
        sameValue (x p i) (x p j)) P (𝓝 (1/(Fintype.card H:ℝ)))) :
    Rare u P E := by
  by_contra he
  obtain ⟨ε,hε,hl⟩ := not_rare_lower he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  let k := (Fintype.card H:ℝ)
  let d := 1-1/k
  have hk : 1 < k := by unfold k; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card H)
  have hd : 0 < d := sub_pos.mpr ((div_lt_one (by linarith : 0 < k)).mpr hk)
  let b := (n:ℝ)^2 / k
  have hpos : 0 < (n:ℝ)^2*d := by positivity
  have ht : b + n*d < b + (n:ℝ)^2*d*ε := by
    have hw := mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hn) (mul_pos hn' hd)
    linarith
  obtain ⟨x,hx,hh⟩ := h n
  apply hl
  filter_upwards [(collision_limit x hh).eventually (gt_mem_nhds ht)] with i hi
  let f := E.indicator fun _ => (1:ℝ)
  have hm (p) : b + (n:ℝ)^2*d*f p ≤ collisions (x p) := by
    by_cases hp : p ∈ E
    · obtain ⟨a,ha⟩ := hx p hp
      unfold f
      rw [indicator_of_mem hp,collision_hit _ a ha]
      unfold b d
      apply le_of_eq
      ring
    · unfold f
      rw [indicator_of_notMem hp,mul_zero,add_zero]
      exact collision_lower _
  have hj := ((u i).mean_mono hm).trans_lt hi
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_mul] at hj
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hj) hpos.le

end Pythagorean.Recovery
