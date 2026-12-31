import Pythagorean.LowBlock
import Pythagorean.LocalCharacter
import Pythagorean.BoxWeights

/-!
# Uniform local control of the second ratio on the support of the weights
-/

noncomputable section

namespace Pythagorean

open Spectrum

theorem Grid.separation (g : Grid) {M : ℕ} (h : M * (g.B+2) ≤ g.A+1)
    {N : ℕ} (x : Grid.Square N) :
    M * (g.shape x).n ≤ (g.shape x).m := by
  have hn : g.n x ≤ g.Q * ((g.B+2)*(N+1)) := by
    have hh : g.B*(N+1)+x.2.val+1+1 ≤ (g.B+2)*(N+1) := by
      rw [Nat.add_mul]
      omega
    have hb := Nat.mul_le_mul_left g.Q hh
    rw [Nat.mul_add g.Q _ 1,Nat.mul_one] at hb
    have hs := g.small
    unfold Grid.n
    omega
  have hm : g.Q * ((g.A+1)*(N+1)) ≤ g.m x := by
    unfold Grid.m
    exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_succ _)
  apply le_trans (Nat.mul_le_mul_left _ hn)
  rw [mul_left_comm M g.Q,← mul_assoc M]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans hm

theorem Param.second_window (p : Param) {d e : ℕ}
    (hm : p.m ≡ 1 [MOD d]) (hn : p.n ≡ 0 [MOD d]) (he : (e+1) * p.n ≤ p.m) :
    Window d e p.second p.third := by
  have hn₂ : p.n^2 ≡ 0 [MOD d] := by simpa using hn.pow 2
  have hm₂ : p.m^2 ≡ 1 [MOD d] := by simpa using hm.pow 2
  have heq : p.second + p.n^2 = p.m^2 := Nat.sub_add_cancel p.sq_lt.le
  have hx : p.second ≡ 1 [MOD d] := by
    have ht := (Nat.ModEq.refl p.second).add hn₂.symm
    rw [Nat.add_zero,heq] at ht
    exact ht.trans hm₂
  have hy : p.third ≡ 1 [MOD d] := by simpa [Param.third] using hm₂.add hn₂
  have hc : p.third.Coprime d := by rw [Nat.coprime_iff_gcd_eq_one,hy.gcd_eq,Nat.gcd_one_left]
  refine ⟨p.second_pos,p.third_pos,hc,hx.trans hy.symm,?_,?_⟩
  · apply Nat.mul_le_mul (Nat.le_succ _)
    unfold Param.third
    omega
  · have hh : (2*e+1)*p.n^2 ≤ p.m^2 := by
      have hh := Nat.pow_le_pow_left he 2
      rw [mul_pow] at hh
      exact (Nat.mul_le_mul_right _ (show 2*e+1 ≤ (e+1)^2 by nlinarith)).trans hh
    unfold Param.third
    nlinarith [congrArg (fun n => e*n) heq]

namespace Sieve

theorem shapes_local {l r d e : ℕ} (hd : 0 < d) (hr : d ≤ r) (hl : e ≤ l)
    (k y n : ℕ) (p : Param) (hp : p ∈ (weights (l,r,k,y,n)).shapes) :
    Window d e p.second p.third := by
  classical
  obtain ⟨⟨⟨j,z⟩,x⟩,_,rfl⟩ := Finset.mem_image.mp hp
  let s := levels r k y
  let g := s.grid z (offset l j) (l+1) (ordered l j)
  have hR : d ≤ s.R := hr.trans (Nat.le_add_right _ _)
  obtain ⟨hm,hn⟩ := s.fixed_residues hd hR z (ordered l j) x
  have hh : (e+1) * (g.B+2) ≤ g.A+1 := by
    change (e+1)*(l+1+2) ≤ offset l j+1
    refine (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl)).trans ?_
    nlinarith [far l j,show 0 ≤ l^3 from Nat.zero_le _]
  exact (g.shape x).second_window hm hn (g.separation hh x)

end Sieve

end Pythagorean
