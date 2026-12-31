import Pythagorean.AbsoluteAtoms
import Pythagorean.GermWitness

/-!
# The face obstruction in dimension one
-/

noncomputable section

namespace Pythagorean.Faces

open PrimeScale Filter Finset Concentration
open scoped Topology Classical

variable {K : Type} [Field K] {η : D →* Kˣ}

theorem absolute_limit (hd : Diffuse η) (C : ℕ) (b : ℕ → K) :
    Tendsto (fun N : ℕ => ((integerHits η (b N) (C*N)).card:ℝ) / (N+1))
      atTop (𝓝 0) := by
  let m := fun N => (C+1)*(N+1)
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono
    (fun n => (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos C))) tendsto_id
  have hh : Tendsto (fun N => ((positiveHits η (b N) (m N)).card:ℝ) / m N) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro r hr
      filter_upwards with n
      exact hr.trans_le (by positivity)
    intro r hr
    filter_upwards [ht.eventually (hd r hr)] with n hn
    rw [relative_card]
    exact hn (target (b n))
  have hs := tendsto_one_div_add_atTop_nhds_zero_nat.add (hh.const_mul (2*((C:ℝ)+1)))
  rw [mul_zero,add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => ?_) ?_
  · exact div_nonneg (by positivity) (by positivity)
  intro n
  have ha : integerHits η (b n) (C*n) ⊆ integerHits η (b n) (m n) := by
    have hl : C*n ≤ m n := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    exact filter_subset_filter _ (Icc_subset_Icc (by omega) (by omega))
  have hb := (card_le_card ha).trans (count_absolute η (b n) (m n))
  have hb' : ((integerHits η (b n) (C*n)).card:ℝ) ≤
      1 + 2*((positiveHits η (b n) (m n)).card:ℝ) := by exact_mod_cast hb
  refine (div_le_div_of_nonneg_right hb' (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq ?_
  dsimp only
  rw [show (m n:ℝ) = ((C:ℝ)+1)*(n+1) by unfold m; push_cast; rfl]
  field_simp
  <;> ring

theorem one_axis {I : Type} [Fintype I] [Unique I] {C : ℕ}
    {P : Ultrafilter (Sample I)} (hp : (P : Filter (Sample I)) ≤ typical I C)
    (hd : Diffuse η) : ¬ IsAlgebraic (fieldOfFaces P K) (read P (sumValue η)) := by
  intro h
  obtain ⟨b,hb⟩ := coordinate_closed h (face_le P K)
  let A : Set (Sample I) := {u | b u.1 = sumValue η u}
  have ha : A ∈ P := read_eq.mp hb
  have ht : Thin C A := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (absolute_limit hd C b) ?_ ?_
    · exact fun _ => div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (total_pos _ _).le
    intro n
    dsimp only
    rw [total,Fintype.card_unique,pow_one,fiber_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    let f := fun x : Tuple I => x default
    have hi : Function.Injective f := by
      intro x y he
      funext i
      rw [Subsingleton.elim i default]
      exact he
    rw [← card_image_of_injective _ hi]
    apply card_le_card
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hb'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (mem_cube.mp hx default)),?_⟩
    change b n = atInteger η (∑ i, x i) at hb'
    simpa only [Fintype.sum_unique] using hb'.symm
  have hm : Aᶜ ∈ (typical I C) := by
    change Thin C Aᶜᶜ
    rwa [compl_compl]
  exact (Ultrafilter.compl_mem_iff_notMem.mp (hp hm)) ha

end Pythagorean.Faces

