import Pythagorean.SplitPrimes

/-!
# Integer dilations with prime norm
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration

abbrev Lattice := ℤ × ℤ

def normSq (z : Lattice) := z.1^2 + z.2^2

structure Turn (p : ℕ) where
  a : ℕ
  b : ℕ
  prime : p.Prime
  large : 2 < p
  norm : a^2 + b^2 = p
  pos : 0 < a

namespace Turn

variable {p : ℕ}

theorem create (hp : p.Prime) (hs : p ∈ splitPrimes) : Nonempty (Turn p) := by
  obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs.2
  by_cases hx : x = 0
  · have hy : 0 < y := Nat.pos_of_ne_zero fun h => hp.ne_zero (by simp [he,hx,h])
    exact ⟨⟨y,x,hp,hs.1,(add_comm _ _).trans he.symm,hy⟩⟩
  exact ⟨⟨x,y,hp,hs.1,he.symm,Nat.pos_of_ne_zero hx⟩⟩

variable (t : Turn p)

def apply (z : Lattice) : Lattice :=
  (t.a*z.1 - t.b*z.2,t.b*z.1 + t.a*z.2)

def adj (z : Lattice) : Lattice :=
  (t.a*z.1 + t.b*z.2,t.a*z.2 - t.b*z.1)

theorem norm_int : (t.a:ℤ)^2 + (t.b:ℤ)^2 = p := by exact_mod_cast t.norm

theorem norm_apply (z : Lattice) : normSq (t.apply z) = p * normSq z := by
  rw [← t.norm_int]
  unfold normSq apply
  dsimp only
  ring

theorem left (z : Lattice) : t.adj (t.apply z) = (p*z.1,p*z.2) := by
  rw [← t.norm_int]
  ext <;> simp only [adj,apply] <;> ring

theorem right (z : Lattice) : t.apply (t.adj z) = (p*z.1,p*z.2) := by
  rw [← t.norm_int]
  ext <;> simp only [adj,apply] <;> ring

theorem injective : Function.Injective t.apply := by
  intro x y he
  have hh := congrArg t.adj he
  rw [t.left,t.left] at hh
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast t.prime.ne_zero
  exact Prod.ext (mul_left_cancel₀ hp (Prod.mk.inj hh).1)
    (mul_left_cancel₀ hp (Prod.mk.inj hh).2)

def onLine (w : Pair p) := (t.a : ZMod p) * w.2 = t.b * w.1

theorem nonzero : (t.a : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  have h := t.norm
  have ha : t.a < p := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    nlinarith [t.large]
  exact Nat.not_dvd_of_pos_of_lt t.pos ha

def red (p : ℕ) (z : Lattice) : Pair p := (z.1,z.2)

theorem divides (z : Lattice) :
    t.onLine (red p z) ↔ ∃ w, t.apply w = z := by
  have : Fact p.Prime := ⟨t.prime⟩
  constructor
  · intro h
    change (t.a:ZMod p) * (z.2:ZMod p) = (t.b:ZMod p) * (z.1:ZMod p) at h
    have hn : (t.a:ZMod p)^2 + (t.b:ZMod p)^2 = 0 := by
      have h' := congrArg (fun y : ℕ => (y:ZMod p)) t.norm
      simpa only [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self] using h'
    have hx : (p:ℤ) ∣ (t.adj z).1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [adj,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      apply mul_left_cancel₀ t.nonzero
      linear_combination (z.1:ZMod p) * hn + (t.b:ZMod p) * h
    have hy : (p:ℤ) ∣ (t.adj z).2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [adj,Int.cast_sub,Int.cast_mul,Int.cast_natCast,h,sub_self]
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    have ht := t.right z
    have hd : t.adj z = (p*i,p*j) := Prod.ext hi hj
    rw [hd] at ht
    have hp : (p:ℤ) ≠ 0 := by exact_mod_cast t.prime.ne_zero
    refine ⟨(i,j),Prod.ext (mul_left_cancel₀ hp ?_) (mul_left_cancel₀ hp ?_)⟩
    · exact (by simp only [apply]; ring :
        (p:ℤ) * (t.apply (i,j)).1 = (t.apply (p*i,p*j)).1).trans (Prod.mk.inj ht).1
    · exact (by simp only [apply]; ring :
        (p:ℤ) * (t.apply (i,j)).2 = (t.apply (p*i,p*j)).2).trans (Prod.mk.inj ht).2
  · rintro ⟨w,rfl⟩
    have hy : (p:ℤ) ∣ (t.adj (t.apply w)).2 := by rw [t.left]; exact dvd_mul_right _ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
    simpa only [adj,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero,onLine,red] using hy

end Turn

end Pythagorean.Gaussian

