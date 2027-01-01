import Pythagorean.CubeGrid

/-!
# The first grid mask is a difference of two comparable cutoffs in one residue
-/

noncomputable section

namespace Pythagorean.Joint

open Gaussian Cube
open scoped Classical

def lo (g : Grid) (N : ℕ) := g.Q * ((g.A+1)*(Gaussian.side g N+1)) + 1
def hi (g : Grid) (N : ℕ) := lo g N + g.Q * (Gaussian.side g N+1)

variable (g : Grid) {N : ℕ}

theorem edges (hN : g.size ≤ N) :
    lo g N ≤ hi g N ∧ hi g N ≤ N ∧ N+1 ≤ 2*g.size*lo g N := by
  let m := Gaussian.side g N + 1
  have hm : 0 < m := Nat.succ_pos _
  have he : hi g N + m = sizeAt g (Gaussian.side g N) + 1 := by
    unfold hi lo sizeAt Grid.size m
    ring
  have hu := size_side g hN
  have hs : 1 ≤ N/g.size := (Nat.le_div_iff_mul_le (by unfold Grid.size; positivity)).mpr
    (by simpa using hN)
  have h₁ : N+1 ≤ (m+1)*g.size := by
    have h : m = N/g.size := Nat.sub_add_cancel hs
    rw [h]
    exact (Nat.div_lt_iff_lt_mul (by unfold Grid.size; positivity)).mp (Nat.lt_succ_self _)
  have h₂ : m ≤ lo g N :=
    (le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos g.A))
      (Nat.le_mul_of_pos_left _ g.pos)).trans (Nat.le_succ _)
  exact ⟨Nat.le_add_right _ _,by omega,h₁.trans ((Nat.mul_le_mul_right g.size
    (show m+1 ≤ 2*lo g N by omega)).trans_eq (by ring))⟩

theorem coordinate (N : ℕ) (s : ℤ) :
    gridTest g N false s ↔ (lo g N:ℤ) < s ∧ s ≤ hi g N ∧ (s : ZMod g.Q) = 1 := by
  let n := Gaussian.side g N
  have hp : (0:ℤ) < g.Q := by exact_mod_cast g.pos
  have he (x : Grid.Square n) :
      (location (g.shape x)).1 = (lo g N:ℤ) + g.Q * ((x.1.val:ℤ)+1) := by
    change (g.m x:ℤ) = _
    unfold Grid.m lo
    dsimp only [n]
    push_cast
    ring
  have hlo : ((lo g N:ℤ) : ZMod g.Q) = 1 := by simp [lo]
  have hhi : (hi g N:ℤ) = (lo g N:ℤ) + g.Q * ((n:ℤ)+1) := by simp [hi,n]
  constructor
  · rintro ⟨x,hx⟩
    change (location (g.shape x)).1 = s at hx
    rw [← hx,he,hhi]
    refine ⟨lt_add_of_pos_right _ (by positivity),add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt x.1.isLt) hp.le),?_⟩
    rw [Int.cast_add,Int.cast_mul,hlo,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]
  rintro ⟨h₁,h₂,h₃⟩
  rw [hhi] at h₂
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hlo.trans h₃.symm)
  obtain ⟨y,hy⟩ := hh
  have hy' : 0 < y := pos_of_mul_pos_right (hy ▸ sub_pos.mpr h₁) hp.le
  have hu : y ≤ (n:ℤ)+1 := le_of_mul_le_mul_left (by linarith only [hy,h₂]) hp
  let x : Grid.Square n := (⟨(y-1).toNat,by omega⟩,0)
  refine ⟨x,?_⟩
  change (location (g.shape x)).1 = s
  rw [he,show (x.1.val:ℤ)+1 = y by change ((y-1).toNat:ℤ)+1 = _; omega]
  linarith

theorem mask_clip (χ : D →* Circle) (hN : g.size ≤ N) (s : ℤ) :
    clip (2*N) χ s * mask g N false s =
      if (s:ZMod g.Q) = 1 then clip (hi g N) χ s - clip (lo g N) χ s else 0 := by
  obtain ⟨h₁,h₂,_⟩ := edges g hN
  simp only [mask,coordinate,clip,Nat.cast_mul,Nat.cast_ofNat]
  by_cases hr : (s:ZMod g.Q) = 1
  · simp only [hr,and_true,if_true]
    split_ifs <;> first | ring1 | exfalso; omega
  simp [hr]

end Pythagorean.Joint

