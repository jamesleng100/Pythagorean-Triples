import Pythagorean.ScaleMesh

/-!
# Approximate periods of a scalar function stable under prime dilations
-/

noncomputable section

namespace Pythagorean.Signal

open Real Set PrimeScale Concentration

structure Stable (f : ℝ → ℂ) : Prop where
  distance : ∀ s t : ℝ, ‖f s - f t‖ ≤ 8*|s-t|
  sparse : ∀ t : ℝ, ∀ τ : ℝ, 0 < τ → Sparse {p : ℕ | τ ≤ ‖f t - f (t-log p)‖}

namespace Stable

variable {f : ℝ → ℂ} (h : Stable f) {τ a u w : ℝ}

include h in
theorem mesh (u w : ℝ) (ht : 0 < τ) :
    ∃ B : Set ℕ, Sparse B ∧ ∀ p ∉ B, ∀ t ∈ Icc u w, ‖f t - f (t-log p)‖ ≤ τ := by
  classical
  obtain ⟨s,_,hs,he⟩ := finite_cover_balls_of_compact
    (show IsCompact (Icc u w) from isCompact_Icc) (show 0 < τ/32 by positivity)
  let B := ⋃ t ∈ hs.toFinset, {p : ℕ | τ/2 ≤ ‖f t - f (t-log p)‖}
  refine ⟨B,Sparse.biUnion fun t _ => h.sparse _ _ (half_pos ht),?_⟩
  intro p hp t ht'
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (he ht')
  have h₁ : ‖f x - f (x-log p)‖ < τ/2 := by
    by_contra! hh
    exact hp (mem_iUnion₂.mpr ⟨x,hs.mem_toFinset.mpr hx,hh⟩)
  have h₂ : |t-x| < τ/32 := by rw [← Real.dist_eq]; exact hx'
  have h₃ := h.distance (x-log p) (t-log p)
  rw [sub_sub_sub_cancel_right,abs_sub_comm x t] at h₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans ?_
  refine (add_le_add (h.distance t x)
    (norm_sub_le_norm_sub_add_norm_sub _ (f (x-log p)) _)).trans ?_
  linarith

include h in
theorem translate (u w : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → ∃ a : ℝ, δ ≤ a ∧ a ≤ ε ∧
      ∀ t ∈ Icc u w, ‖f (t+a) - f t‖ ≤ τ := by
  obtain ⟨δ,hδ,hg⟩ := prime_gap he
  refine ⟨δ,hδ,fun τ ht => ?_⟩
  obtain ⟨B,hB,hb⟩ := h.mesh u (w+ε) (half_pos ht)
  obtain ⟨p,q,_,_,hp,hq,ha,ha'⟩ := hg B hB
  let a := log (q:ℝ) - log p
  have h₀ : 0 < a := hδ.trans_le ha
  refine ⟨a,ha,ha',?_⟩
  intro t ht'
  have h₁ := hb p hp t ⟨ht'.1,by linarith [ht'.2]⟩
  have h₂ := hb q hq (t+a) ⟨by linarith [ht'.1],add_le_add ht'.2 ha'⟩
  rw [show t+a-log q = t-log p by unfold a; ring] at h₂
  rw [norm_sub_rev] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f (t-log p)) _).trans
    ((add_le_add h₂ h₁).trans_eq (add_halves τ))

theorem iterate (ha : 0 < a)
    (hh : ∀ t ∈ Icc u w, ‖f (t+a) - f t‖ ≤ τ)
    (n : ℕ) (hn : u+n*a ≤ w) : ‖f (u+n*a) - f u‖ ≤ n * τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hn
    have hi := ih (by linarith)
    have ht := hh (u+n*a) ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_mul,one_mul,add_comm (_ * τ)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (u+n*a)) _).trans (add_le_add ht hi)

end Stable

end Pythagorean.Signal

