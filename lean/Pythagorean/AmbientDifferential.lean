import Pythagorean.PowerDelay

/-!
# Derivations with values in the ambient field

Keeping one codomain permits the comparison of derivations on several
subfields at once. Values of the function off the specified field play
no role.
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {A B : Subfield E} {d e : E → E} {x y : E}

structure DifferentialOn (A : Subfield E) (d : E → E) : Prop where
  add : ∀ {x y}, x ∈ A → y ∈ A → d (x+y) = d x + d y
  mul : ∀ {x y}, x ∈ A → y ∈ A → d (x*y) = d x * y + x * d y

def Kills (A : Subfield E) (d : E → E) := ∀ x ∈ A, d x = 0

theorem Kills.mono (h : Kills A d) (hb : B ≤ A) : Kills B d := fun _ hx => h _ (hb hx)

namespace DifferentialOn

theorem mono (h : DifferentialOn A d) (hb : B ≤ A) : DifferentialOn B d :=
  ⟨fun hx hy => h.add (hb hx) (hb hy),fun hx hy => h.mul (hb hx) (hb hy)⟩

theorem zero (A : Subfield E) : DifferentialOn A 0 := by constructor <;> intros <;> simp

theorem sub (h : DifferentialOn A d) (h' : DifferentialOn A e) : DifferentialOn A (d-e) := by
  constructor
  · intro x y hx hy
    simp only [Pi.sub_apply,h.add hx hy,h'.add hx hy]
    ring
  intro x y hx hy
  simp only [Pi.sub_apply,h.mul hx hy,h'.mul hx hy]
  ring

theorem sum (h : DifferentialOn A d) (h' : DifferentialOn A e) : DifferentialOn A (d+e) := by
  constructor
  · intro x y hx hy
    simp only [Pi.add_apply,h.add hx hy,h'.add hx hy]
    ring
  intro x y hx hy
  simp only [Pi.add_apply,h.mul hx hy,h'.mul hx hy]
  ring

theorem scale (h : DifferentialOn A d) (c : E) : DifferentialOn A (fun x => c*d x) := by
  constructor
  · intro x y hx hy
    rw [h.add hx hy,mul_add]
  intro x y hx hy
  rw [h.mul hx hy]
  ring

theorem map_zero (h : DifferentialOn A d) : d 0 = 0 := by
  simpa using h.mul A.zero_mem A.zero_mem

theorem map_one (h : DifferentialOn A d) : d 1 = 0 := by
  have ht := h.mul A.one_mem A.one_mem
  rw [one_mul,mul_one,one_mul] at ht
  exact (add_eq_left.mp ht.symm)

theorem neg (h : DifferentialOn A d) (hx : x ∈ A) : d (-x) = -d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add (A.neg_mem hx) hx,neg_add_cancel,h.map_zero]

theorem pow (h : DifferentialOn A d) (hx : x ∈ A) (n : ℕ) :
    d (x^n) = n * x^(n-1) * d x := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ,h.mul (_root_.pow_mem hx n) hx,ih,Nat.cast_succ,Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel,pow_succ]
      ring

theorem kills_powered {p : ℕ} [Fact p.Prime] [CharP E p] (h : DifferentialOn A d) :
    Kills (powered p 1 A) d := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Subfield.mem_map.mp hy
  change d (t^(p^1)) = 0
  rw [pow_one,h.pow ht,CharP.cast_eq_zero E p,zero_mul,zero_mul]

end DifferentialOn

end Pythagorean.Faces

