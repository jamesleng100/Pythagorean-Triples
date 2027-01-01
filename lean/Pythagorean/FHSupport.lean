import Pythagorean.FHMonotone

/-!
# The exact size of the Fourier support of the prescribed kernels
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {M : ℕ} [Fact M.Prime]

open scoped Classical

def spectrum (u : ZMod M → ℂ) := univ.filter (fun a => Fejer.fourier u a ≠ 0)

namespace Plan

variable {P : Plan}

theorem spectrum_mem (hm : P.Fits M) (a : ZMod M) :
    a ∈ spectrum (P.K M) ↔ Fejer.length ((P.Q:ZMod M)*a) < P.W := by
  simp only [spectrum,mem_filter,mem_univ,true_and]
  refine ⟨Fejer.support (P.nz hm) hm _,fun h => ?_⟩
  rw [K,Fejer.multiplier (P.nz hm) hm]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt h).ne')
    (Nat.cast_ne_zero.mpr P.pos.ne')

theorem band_index (hm : P.Fits M) (x : ZMod M) :
    Fejer.length x < P.W ↔ (x + (↑(P.W-1:ℕ):ZMod M)).val < 2*P.W-1 := by
  let c := P.W - 1
  have hp := P.pos
  have hM : 2*P.W ≤ M := hm
  change _ ↔ (x+(c:ZMod M)).val < _
  constructor
  · intro h
    rcases min_lt_iff.mp h with h|h
    · have he : x+(c:ZMod M) = ↑(x.val+c:ℕ) := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
      have hl : x.val+c < 2*P.W-1 := by unfold c; omega
      rw [he,ZMod.val_natCast_of_lt (by omega : x.val+c < M)]
      exact hl
    have hc : (-x).val ≤ c := by unfold c; omega
    have he : x+(c:ZMod M) = ↑(c-(-x).val:ℕ) := by
      rw [Nat.cast_sub hc,ZMod.natCast_zmod_val,sub_neg_eq_add,add_comm]
    rw [he,ZMod.val_natCast_of_lt (by unfold c; omega : c-(-x).val < M)]
    unfold c
    omega
  intro h
  let k := (x+(c:ZMod M)).val
  have hk : k < 2*P.W-1 := h
  have he : (k:ZMod M) = x + (c:ZMod M) := ZMod.natCast_zmod_val _
  rw [Fejer.length,min_lt_iff]
  rcases le_total c k with hl|hl
  · left
    have ht : (↑(k-c:ℕ):ZMod M) = x := by rw [Nat.cast_sub hl,he,add_sub_cancel_right]
    have hu : k-c < P.W := by unfold c at hl ⊢; omega
    rw [← ht,ZMod.val_natCast_of_lt (by omega : k-c < M)]
    exact hu
  right
  have ht : (↑(c-k:ℕ):ZMod M) = -x := by rw [Nat.cast_sub hl,he]; abel
  have hu : c-k < P.W := by unfold c; omega
  rw [← ht,ZMod.val_natCast_of_lt (by omega : c-k < M)]
  exact hu

theorem spectrum_card (hm : P.Fits M) : (spectrum (P.K M)).card = 2*P.W-1 := by
  let e := fun a : ZMod M => ((P.Q:ZMod M)*a + (↑(P.W-1:ℕ):ZMod M)).val
  have he (a) : a ∈ spectrum (P.K M) ↔ e a ∈ range (2*P.W-1) := by
    rw [spectrum_mem hm,band_index hm,mem_range]
  have hi : Function.Injective e := by
    intro a b h
    unfold e at h
    exact mul_left_cancel₀ (P.nz hm) (add_right_cancel (ZMod.val_injective M h))
  have ha : (spectrum (P.K M)).image e = range (2*P.W-1) := by
    ext k
    rw [mem_image]
    constructor
    · rintro ⟨a,hh,rfl⟩
      exact (he _).mp hh
    intro hk
    have hl := mem_range.mp hk
    have hu : 2*P.W ≤ M := hm
    let a := ((k:ZMod M) - ↑(P.W-1:ℕ))/(P.Q:ZMod M)
    have hx : e a = k := by
      unfold e a
      rw [mul_div_cancel₀ _ (P.nz hm),sub_add_cancel,ZMod.val_natCast_of_lt (by omega : k < M)]
    exact ⟨a,(he _).mpr (hx.symm ▸ hk),hx⟩
  rw [← card_image_of_injective _ hi,ha,card_range]

theorem smooth_spectrum (hm : P.Fits M) {N : ℕ} (hn : N ≤ M) (f : ℕ → ℂ) :
    (spectrum (smooth N (P.K M) f)).card ≤ 2*P.W-1 := by
  rw [← spectrum_card hm,← conv_cut hn]
  refine card_le_card fun a ha => ?_
  simp only [spectrum,mem_filter,mem_univ,true_and,conv_fourier] at ha ⊢
  exact left_ne_zero_of_mul ha

end Plan

end Pythagorean.Cube.FH
