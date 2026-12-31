import Pythagorean.LocalCells

/-!
# A bounded local additive map is linear in the real coordinate

Subtract the slope at one positive step. Walk by a second step,
subtracting the first whenever the walk crosses the origin.
All the partial sums stay inside the domain of the local law.
-/

noncomputable section

namespace Pythagorean.Local

structure BoundedLog (d : ℕ) (δ : ℝ) (g : D → ℂ) : Prop where
  pos : 0 < δ
  add : ∀ q ∈ cell d δ, ∀ r ∈ cell d δ, q*r ∈ cell d δ → g (q*r) = g q + g r
  bound : ∃ C : ℝ, ∀ q ∈ cell d δ, ‖g q‖ ≤ C

variable {d : ℕ} {δ : ℝ} {g : D → ℂ} {x y q : D}

theorem BoundedLog.one (h : BoundedLog d δ g) : g 1 = 0 := by
  have he := cell_one d h.pos
  have ha := h.add 1 he 1 he (by rwa [one_mul])
  rw [one_mul] at ha
  exact (add_left_cancel (show g 1 + 0 = g 1 + g 1 by rwa [add_zero])).symm

theorem BoundedLog.inv (h : BoundedLog d δ g) (hq : q ∈ cell d δ) : g q⁻¹ = -g q := by
  rw [← add_eq_zero_iff_eq_neg,← h.add _ (cell_inv hq) _ hq (by
    rw [inv_mul_cancel]; exact cell_one d h.pos),inv_mul_cancel,h.one]

theorem BoundedLog.step (h : BoundedLog d δ g)
    (hx : x ∈ cell d δ) (hx' : 0 < arch x) (hz : g x = 0)
    (hq : q ∈ modulus d) (hb : |arch q| ≤ arch x) :
    ∃ r ∈ modulus d, -arch x ≤ arch r ∧ arch r ≤ 0 ∧ g r = g q := by
  by_cases he : 0 < arch q
  · have hu := (abs_le.mp hb).2
    have hh : |arch (q*x⁻¹)| ≤ arch x := by
      rw [arch_mul,arch_inv,abs_le]
      constructor <;> linarith
    have hm := (modulus d).mul_mem hq ((modulus d).inv_mem hx.1)
    have ht := (le_abs_self (arch x)).trans_lt hx.2
    refine ⟨q*x⁻¹,hm,(abs_le.mp hh).1,?_,?_⟩
    · rw [arch_mul,arch_inv]; linarith
    rw [h.add _ ⟨hq,hb.trans_lt ht⟩ _ (cell_inv hx) ⟨hm,hh.trans_lt ht⟩,h.inv hx,hz,
      neg_zero,add_zero]
  exact ⟨q,hq,(abs_le.mp hb).1,le_of_not_gt he,rfl⟩

theorem BoundedLog.walk (h : BoundedLog d δ g)
    (hx : x ∈ cell d δ) (hx' : 0 < arch x) (hz : g x = 0)
    (hy : y ∈ cell d (arch x)) (hy' : 0 ≤ arch y) (n : ℕ) :
    ∃ q ∈ modulus d, |arch q| ≤ arch x ∧ g q = (n:ℂ) * g y := by
  induction n with
  | zero => exact ⟨1,(modulus d).one_mem,by simpa using hx'.le,by simp [h.one]⟩
  | succ n ih =>
    obtain ⟨q,hq,hb,hg⟩ := ih
    obtain ⟨r,hr,h₁,h₂,he⟩ := h.step hx hx' hz hq hb
    have ht := (le_abs_self (arch x)).trans_lt hx.2
    have hm := (modulus d).mul_mem hr hy.1
    have hs : |arch (r*y)| ≤ arch x := by
      rw [arch_mul,abs_le]
      have := (abs_lt.mp hy.2).2
      constructor <;> linarith
    have hr' : r ∈ cell d δ := ⟨hr,lt_of_le_of_lt (abs_le.mpr ⟨h₁,h₂.trans hx'.le⟩) ht⟩
    refine ⟨_,hm,hs,?_⟩
    rw [h.add _ hr' _ ⟨hy.1,hy.2.trans ht⟩ ⟨hm,hs.trans_lt ht⟩,he,hg,Nat.cast_succ,add_mul,one_mul]

theorem BoundedLog.zero_of_nonneg (h : BoundedLog d δ g)
    (hx : x ∈ cell d δ) (hx' : 0 < arch x) (hz : g x = 0)
    (hy : y ∈ cell d (arch x)) (hy' : 0 ≤ arch y) : g y = 0 := by
  by_contra hn
  have hn' := norm_pos_iff.mpr hn
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨n,hn''⟩ := exists_nat_gt (C / ‖g y‖)
  obtain ⟨q,hq,hb,hg⟩ := h.walk hx hx' hz hy hy' n
  have he := hC q ⟨hq,hb.trans_lt ((le_abs_self (arch x)).trans_lt hx.2)⟩
  rw [hg,norm_mul,Complex.norm_natCast] at he
  exact ((div_lt_iff₀ hn').mp hn'').not_ge he

theorem BoundedLog.zero (h : BoundedLog d δ g)
    (hx : x ∈ cell d δ) (hx' : 0 < arch x) (hz : g x = 0)
    (hy : y ∈ cell d (arch x)) : g y = 0 := by
  by_cases he : 0 ≤ arch y
  · exact h.zero_of_nonneg hx hx' hz hy he
  have hh := h.zero_of_nonneg hx hx' hz (cell_inv hy) (by rw [arch_inv]; linarith)
  rwa [h.inv ⟨hy.1,hy.2.trans ((le_abs_self _).trans_lt hx.2)⟩,neg_eq_zero] at hh

end Pythagorean.Local

