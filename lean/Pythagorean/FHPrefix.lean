import Pythagorean.CubeStructure

/-!
# The one-based convention for a prefix of the cycle, including its last residue
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

/-- Multiplicativity is tested on coprime positive arguments only.
No convention on the value at zero enters the estimate. -/
structure Multiplicative (f : ℕ → ℂ) : Prop where
  disk : ∀ n, 0 < n → ‖f n‖ ≤ 1
  mul : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m * f n

theorem phase (χ : D →* Circle) : Multiplicative (phaseAt χ) where
  disk n _ := (Circle.norm_coe _).le
  mul m n hm hn _ := by simp only [phaseAt,posNat_mul hm hn,map_mul,Circle.coe_mul]

variable {N M : ℕ} [NeZero M]

def place (x : ZMod M) := (x-1).val + 1

theorem place_mem (x : ZMod M) : place x ∈ Icc 1 M := by
  rw [place,mem_Icc]
  exact ⟨Nat.succ_pos _,ZMod.val_lt _⟩

theorem cast_place (x : ZMod M) : (place x : ZMod M) = x := by
  rw [place,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,sub_add_cancel]

omit [NeZero M] in
theorem place_cast {n : ℕ} (hn : n ∈ Icc 1 M) : place (n : ZMod M) = n := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  rw [place,← Nat.cast_one (R := ZMod M),← Nat.cast_sub ha,ZMod.val_natCast_of_lt
    (by omega : n-1 < M),Nat.sub_add_cancel ha]

theorem sum_place {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    ∑ x : ZMod M, f (place x) = ∑ n ∈ Icc 1 M, f n := by
  refine sum_bij (fun x _ => place x) (fun x _ => place_mem x) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ he
    rw [← cast_place x,← cast_place y,he]
  exact fun n hn => ⟨_,mem_univ (n:ZMod M),place_cast hn⟩

def cut (N M : ℕ) [NeZero M] (f : ℕ → ℂ) (x : ZMod M) :=
  if place x ≤ N then f (place x) else 0

theorem cut_sum (hN : N ≤ M) (f : ℕ → ℂ) (g : ZMod M → ℂ) :
    cmean (cut N M f * g) =
      (∑ n ∈ Icc 1 N, f n * g n)/(M:ℂ) := by
  let h (n : ℕ) := if n ≤ N then f n * g n else 0
  have he : (cut N M f * g) = fun x => h (place x) := by
    funext x
    simp only [Pi.mul_apply,cut,h,cast_place,ite_mul,zero_mul]
  have hs : (Icc 1 M).filter (· ≤ N) = Icc 1 N := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [he,cmean,ZMod.card,sum_place]
  unfold h
  rw [← sum_filter,hs]

theorem cut_eq (hN : N < M) (χ : D →* Circle) : cut N M (phaseAt χ) = pad N M χ := by
  funext x
  have he := cast_place x
  by_cases h : place x < M
  · have ht : x.val = place x := by
      simpa only [ZMod.val_natCast_of_lt h] using (congrArg ZMod.val he).symm
    simp only [cut,pad,ht,mem_Icc,(mem_Icc.mp (place_mem x)).1,true_and]
  have hh : place x = M := le_antisymm (mem_Icc.mp (place_mem x)).2 (not_lt.mp h)
  rw [hh,ZMod.natCast_self] at he
  simp [cut,pad,hh,hN.not_ge,show x.val = 0 by rw [← he,ZMod.val_zero]]

theorem cut_bound {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (x : ZMod M) :
    ‖cut N M f x‖ ≤ 1 := by
  unfold cut
  split
  · exact hf _ (mem_Icc.mp (place_mem x)).1
  simp

end Pythagorean.Cube.FH
