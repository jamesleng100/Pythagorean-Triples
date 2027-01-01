import Pythagorean.FHCanonical

/-!
# Monotonicity of the canonical parameters and multipliers in (3.5), (3.6), (3.11)
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

theorem length_mul_small {M : ℕ} [Fact M.Prime] (k : ℕ) (a : ZMod M)
    (h : 2*(k*Fejer.length a) ≤ M) :
    Fejer.length ((k:ZMod M)*a) = k * Fejer.length a := by
  have step (b : ZMod M) (hb : 2*(k*b.val) ≤ M) :
      Fejer.length ((k:ZMod M)*b) = k*b.val := by
    have hp := (Fact.out : M.Prime).pos
    have he : ((k:ZMod M)*b).val = k*b.val := by
      rw [← ZMod.val_natCast_of_lt (by omega : k*b.val < M),Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [← he]
    by_cases hz : (k:ZMod M)*b = 0
    · simp [Fejer.length,hz]
    have : NeZero ((k:ZMod M)*b) := ⟨hz⟩
    rw [Fejer.length,ZMod.val_neg_of_ne_zero,min_eq_left (by omega)]
  rcases min_choice a.val (-a).val with h₁|h₂
  · change Fejer.length a = a.val at h₁
    rw [h₁] at h ⊢
    exact step a h
  change Fejer.length a = (-a).val at h₂
  rw [h₂] at h ⊢
  rw [← Fejer.length_neg,← mul_neg]
  exact step _ h

namespace Cycles

variable (C : Cycles) {θ η : ℝ} (ht : 0 < θ) (he : 0 < η) (hl : η ≤ θ)
include hl

theorem divides : (C.index ht).factorial ∣ (C.index he).factorial := by
  apply Nat.factorial_dvd_factorial
  apply C.index_min ht (b := C.radius he)
  filter_upwards [C.radius_spec he] with N h
  exact fun f hf a ha => h f hf a ((pow_le_pow_left₀ he.le hl 2).trans ha)

theorem scale_radius {k : ℕ} (hk : (C.index he).factorial = (C.index ht).factorial*k) :
    C.radius ht * k ≤ C.radius he := by
  have hr : 0 < k := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at hk
    exact (Nat.factorial_pos _).ne' hk
  apply (Nat.le_div_iff_mul_le hr).mp
  apply C.radius_min ht
  filter_upwards [C.radius_spec ht,C.radius_spec he,
    eventually_ge_atTop (2*(k*C.radius ht))] with N h₁ h₂ hN
  intro f hf a ha
  have hb := h₁ f hf a ha
  have hc := h₂ f hf a ((pow_le_pow_left₀ he.le hl 2).trans ha)
  have hs := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hb)).trans (hN.trans (C.le N))
  rw [hk,Nat.cast_mul,mul_comm (((C.index ht).factorial):ZMod (C.M N)),mul_assoc,
    length_mul_small _ _ hs] at hc
  rw [Nat.le_div_iff_mul_le hr,mul_comm]
  exact hc

theorem refines : (C.canonical ht).Refines (C.canonical he) := by
  have hd := C.divides ht he hl
  refine ⟨hd,?_⟩
  obtain ⟨k,hk⟩ := hd
  have hr := C.scale_radius ht he hl hk
  unfold canonical
  apply Nat.succ_le_succ
  apply Nat.ceil_mono
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have ha : C.radius ht * (C.index he).factorial ≤ C.radius he * (C.index ht).factorial := by
    rw [hk,mul_comm (C.index ht).factorial k,← mul_assoc]
    exact Nat.mul_le_mul_right _ hr
  exact_mod_cast ha

theorem tuned_refines :
    ((C.canonical ht).enlarge ht).Refines ((C.canonical he).enlarge he) := by
  have h := C.refines ht he hl
  exact ⟨h.1,Nat.mul_le_mul h.2 (Nat.ceil_mono
    (one_div_le_one_div_of_le (pow_pos he 4) (pow_le_pow_left₀ he.le hl 4)))⟩

theorem multiplier_mono {M : ℕ} [Fact M.Prime] (a : ZMod M) :
    ((C.canonical ht).enlarge ht).gain a ≤ ((C.canonical he).enlarge he).gain a :=
  (C.tuned_refines ht he hl).monotone a

end Cycles

end Pythagorean.Cube.FH
