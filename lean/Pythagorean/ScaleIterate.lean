import Pythagorean.ScaleMesh

/-!
# Approximating any later mass by an earlier one
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Set

variable {ι G : Type} [CommGroup G] (d : Data ι G) {u w a τ : ℝ}

theorem iterate (ha : 0 < a) (r : ι → G)
    (h : ∀ t ∈ Icc u w, ∀ v, |d.atom (t+a) v - d.atom t (v*r)| ≤ τ)
    (n : ℕ) (hn : u+n*a ≤ w) (v : ι → G) :
    ∃ z, |d.atom (u+n*a) v - d.atom u z| ≤ n * τ := by
  induction n generalizing v with
  | zero => exact ⟨v,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hn
    obtain ⟨z,hz⟩ := ih (by linarith) (v*r)
    have hh := h (u+n*a) ⟨le_add_of_nonneg_right (by positivity),by linarith⟩ v
    refine ⟨z,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_mul,one_mul,add_comm (_ * τ)]
    exact (abs_sub_le _ _ _).trans (add_le_add hh hz)

theorem approximate (hw : u ≤ w) (v : ι → G) {ε : ℝ} (he : 0 < ε) :
    ∃ z, |d.atom w v - d.atom u z| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := d.translate u w (half_pos he)
  let τ := (ε/2)*δ/(w-u+δ)
  have ht : 0 < w-u+δ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw) hδ
  obtain ⟨a,ha,ha',r,hr⟩ := h τ (by unfold τ; positivity)
  have h₀ := hδ.trans_le ha
  let n := ⌊(w-u)/a⌋₊
  have hn : (n:ℝ)*a ≤ w-u := (le_div_iff₀ h₀).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hw) h₀.le))
  have hn' : w-u < ((n:ℝ)+1)*a := (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one _)
  obtain ⟨z,hz⟩ := d.iterate h₀ r hr n (by linarith) v
  have hh : (n:ℝ)*τ ≤ ε/2 := by
    have hd : (n:ℝ)*δ ≤ w-u+δ := by
      linarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]
    unfold τ
    rw [← mul_div_assoc,div_le_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_left hd (half_pos he).le]
  have hv := d.distance w (u+n*a) v
  rw [abs_of_nonneg (show 0 ≤ w-(u+n*a) by linarith)] at hv
  refine ⟨z,(abs_sub_le _ (d.atom (u+n*a) v) _).trans ?_⟩
  exact (add_le_add hv hz).trans (by linarith)

end Pythagorean.PrimeScale.Data

