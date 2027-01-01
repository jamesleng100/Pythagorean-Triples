import Pythagorean.PrimeWaveApprox
import Pythagorean.ProfileTest

/-!
# A dichotomy for local averages

At an active prime the sum of the two norms is small. This cost is
paid once even if there are many active primes.
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Gaussian Pythagorean.Cube Residues Sieve Concentration Finset Profiles
open scoped Classical

variable {M H p : ℕ} [NeZero M] {L : Eight → Lattice} {ε : ℝ}
    {G : Type} [CommGroup G]

def Tight (L : Eight → Lattice) (w : Eight → ZMod M → ℂ) (ε : ℝ) :=
  ‖cmean (weightAt L w)‖ + ‖∏ i, cmean (w i)‖ ≤ ε

def Alternative (L : Eight → Lattice) (W : ZMod M → G) (ψ : Eight → G →* Circle)
    (ε δ : ℝ) :=
  Tight L (fun i => scalar W (ψ i)) ε ∨ ‖defect L (fun i => scalar W (ψ i))‖ ≤ δ

theorem primary_bound [NeZero (p^H)] (hL : Separate L) (hp : p.Prime)
    (hl : cap L < p) (hh : 0 < H)
    {W : ZMod (p^H) → G} {ψ : Eight → G →* Circle}
    (h : ∀ i x, ¬p ∣ x.val → ψ i (W x) = 1) :
    ‖defect L (fun i => scalar W (ψ i))‖ ≤ loss p := by
  have hm : Independent L (fun x => bundle ψ (W x)) (loss p) :=
    prime_discrepancy hL hp hl hh (fun x hx => funext fun i => h i x hx)
  exact hm coordinate

theorem small_cases (hs : Structure) (hL : Separate L) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ p > Y, ∀ [Fact p.Prime] (H : ℕ) [NeZero (p^H)], 0 < H →
      ∀ {G : Type} [CommGroup G] (W : ZMod (p^H) → G) (ψ : Eight → G →* Circle) (ξ : Eight → (ZMod p)ˣ →* Circle),
        (∀ i, AgreesOnUnits (scalar W (ψ i)) (ξ i)) →
        Alternative L W ψ ε (loss p) := by
  obtain ⟨Y,hY⟩ := plane_bound hs hL (half_pos he)
  obtain ⟨A,hA⟩ := exists_nat_gt (((Fintype.card Eight:ℝ)+1)*2/(ε/2))
  refine ⟨max (max Y A) (cap L),?_⟩
  intro p hp inst H hz hh G hG W ψ ξ hx
  obtain ⟨hp₀,hp₁⟩ := max_lt_iff.mp hp
  obtain ⟨hp₂,hp₃⟩ := max_lt_iff.mp hp₀
  have hpr : p.Prime := Fact.out
  by_cases ht : ∀ i, ξ i = 1
  · right
    refine primary_bound hL hpr hp₁ hh ?_
    intro i x ha
    have hn := hx i x ha
    have hc := (hpr.coprime_iff_not_dvd.mpr ha).symm
    rw [ht i,← ZMod.coe_unitOfCoprime x.val hc,lift_apply,MonoidHom.one_apply] at hn
    exact Subtype.ext hn
  obtain ⟨i,hi⟩ := not_forall.mp ht
  left
  have hu := joint_difference hL hp₁ hh (fun j => norm_scalar W (ψ j)) ξ hx
  have hv := hY p hp₂ _ (fun j => lift_bound (ξ j)) i (ξ i) hi rfl
  have hm := mean_difference (dvd_pow_self p hh.ne') (norm_scalar W (ψ i)) (hx i) hi
  have ht' : ‖∏ j, cmean (scalar W (ψ j))‖ ≤ 2/(p:ℝ) := by
    rw [← mul_prod_erase _ _ (mem_univ i),norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (prod_unit _ (fun j => mean_bound (norm_scalar W (ψ j))))).trans hm
  refine (add_le_add ((norm_le_norm_sub_add _ _).trans (add_le_add hu hv)) ht').trans ?_
  have hb : ((Fintype.card Eight:ℝ)+1)*2/(p:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hpr.pos),mul_comm (ε/2)]
    exact (div_le_iff₀ (half_pos he)).mp (hA.le.trans (Nat.cast_le.mpr hp₃.le))
  rw [add_mul,add_div,one_mul,mul_div_assoc] at hb
  linarith only [hb]

end Pythagorean.PrimeWave

