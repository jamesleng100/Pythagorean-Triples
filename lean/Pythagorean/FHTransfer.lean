import Pythagorean.FHCompare
import Pythagorean.FHNull

/-!
# Smallness survives restriction to a comparable cyclic interval
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

theorem disk_transfer (d : ℕ) {E : ℝ} (he : 0 < E) :
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N M : ℕ, ∀ [NeZero N] [NeZero M],
    L ≤ N → N ≤ M → M ≤ 2*N → ∀ f : ZMod M → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → moment (d+1) f ≤ δ^(2^(d+2)) → moment (d+1) (trim N N f) ≤ E := by
  obtain ⟨L,C,hc,ht⟩ := comparison d (half_pos he)
  let δ := min 1 (E/2/C)
  have hd : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨L,δ,hd,?_⟩
  intro N M hN hM hl hn hm f hf h
  have hu : δ^(2^(d+2)) ≤ δ := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^(d+2) ≠ 0)
    rw [hk,pow_succ]
    exact mul_le_of_le_one_left hd.le (pow_le_one₀ hd.le (min_le_left _ _))
  have hv := (le_div_iff₀' hc).mp ((h.trans hu).trans (min_le_right _ _))
  exact (ht N M hl hn hm N le_rfl f hf).trans ((add_le_add_right hv _).trans_eq (add_halves E))

theorem transfer (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N M : ℕ, ∀ [NeZero N] [NeZero M],
    L ≤ N → N ≤ M → M ≤ 2*N → ∀ f : ZMod M → ℂ,
    (∀ x, ‖f x‖ ≤ 2) → moment (d+1) f ≤ δ^(2^(d+2)) →
      moment (d+1) (trim N N f) ≤ ε^(2^(d+2)) := by
  let k : ℕ := 2^(d+2)
  obtain ⟨L,δ,hd,ht⟩ := disk_transfer d (by positivity : 0 < ε^k/(2:ℝ)^k)
  refine ⟨L,δ,hd,?_⟩
  intro N M hN hM hl hn hm f hf h
  let g (x : ZMod M) := (2:ℂ)⁻¹ * f x
  have hg (x : ZMod M) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith [hf x]
  have hg' : moment (d+1) g ≤ δ^k := by
    unfold g
    rw [moment_mul,norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact (mul_le_of_le_one_left (Scale.moment_nn _ _)
      (pow_le_one₀ (by positivity) (by norm_num))).trans h
  have hu := ht N M hl hn hm g hg hg'
  have heq : trim N N f = (fun x => (2:ℂ) * trim N N g x) := by
    funext x
    have hx := (mem_Icc.mp (place_mem x)).2
    simp only [trim,cut,if_pos hx,g,mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [heq,moment_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (le_div_iff₀' (by positivity : (0:ℝ) < 2^k)).mp hu

end Pythagorean.Cube.FH
