import Pythagorean.AmbientDifferential
import Pythagorean.SeparableJoin
import Pythagorean.FinitePowers

/-!
# A derivation vanishing on a field vanishes on its separable closure

The kernel is a subfield containing all p-th powers. This reduces the
claim to the intersection of a separable and a purely inseparable extension.
-/

noncomputable section

namespace Pythagorean.Faces.DifferentialOn

variable {E : Type} [Field E] {A B S : Subfield E} {d e : E → E}

def kerField (h : DifferentialOn S d) : Subfield E where
  carrier := {x | x ∈ S ∧ d x = 0}
  zero_mem' := ⟨S.zero_mem,h.map_zero⟩
  one_mem' := ⟨S.one_mem,h.map_one⟩
  neg_mem' := by
    rintro x ⟨hx,hd⟩
    exact ⟨S.neg_mem hx,by rw [h.neg hx,hd,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,hd⟩ ⟨hy,he⟩
    exact ⟨S.add_mem hx hy,by rw [h.add hx hy,hd,he,add_zero]⟩
  mul_mem' := by
    rintro x y ⟨hx,hd⟩ ⟨hy,he⟩
    exact ⟨S.mul_mem hx hy,by rw [h.mul hx hy,hd,he,zero_mul,mul_zero,add_zero]⟩
  inv_mem' := by
    rintro x ⟨hx,hd⟩
    refine ⟨S.inv_mem hx,?_⟩
    by_cases hn : x = 0
    · rw [hn,inv_zero,h.map_zero]
    have ht := h.mul hx (S.inv_mem hx)
    rw [mul_inv_cancel₀ hn,h.map_one,hd,zero_mul,zero_add] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left hn

theorem le_ker (h : DifferentialOn S d) (ha : A ≤ S) (hd : Kills A d) : A ≤ h.kerField :=
  fun _ hx => ⟨ha hx,hd _ hx⟩

variable (p : ℕ) [Fact p.Prime] [CharP E p]
include p

theorem sep_kill (h : DifferentialOn S d) (ha : A ≤ h.kerField) {x : E}
    (hx : x ∈ S) (hs : x ∈ sep A) : d x = 0 := by
  have hh : ∃ n : ℕ, x^(p^n) ∈ h.kerField :=
    ⟨1,_root_.pow_mem hx _,h.kills_powered (p := p) _ (Subfield.mem_map.mpr ⟨x,hx,rfl⟩)⟩
  exact (show x ∈ S ∧ d x = 0 from pure_and_separable hh (sep_mono ha hs)).2

theorem kill_sc (h : DifferentialOn S d) (hs : sc A B ≤ S)
    (ha : Kills A d) (hb : Kills B d) : Kills (sc A B) d := by
  intro x hx
  have ht : hull A (B : Set E) ≤ h.kerField := hull_le (h.le_ker (sc_left.trans hs) ha)
    (fun _ hy => h.le_ker (sc_right.trans hs) hb hy)
  exact h.sep_kill p ht (hs hx) hx

theorem agree_sc (h : DifferentialOn S d) (h' : DifferentialOn S e) (hs : sc A B ≤ S)
    (ha : ∀ x ∈ A, d x = e x) (hb : ∀ x ∈ B, d x = e x) :
    ∀ x ∈ sc A B, d x = e x := by
  intro x hx
  exact sub_eq_zero.mp ((h.sub h').kill_sc p hs (fun _ hy => sub_eq_zero.mpr (ha _ hy))
    (fun _ hy => sub_eq_zero.mpr (hb _ hy)) _ hx)

end Pythagorean.Faces.DifferentialOn

