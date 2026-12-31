import Pythagorean.Packed

/-!
# Two lines cover the roots modulo one prime
-/

noncomputable section

namespace Pythagorean.Concentration.Form

open Finset
open scoped Classical

variable {p N r : ℕ} [Fact p.Prime]

theorem root_lines (f : Form) :
    ∃ b : Pair p → Bool, ∀ x y, f.zero x → f.zero y → b x = b y → f.zero (x-y) := by
  by_cases hc : ∃ c : ZMod p, c^2 = f.sign
  · obtain ⟨c,hc⟩ := hc
    let b := fun x : Pair p => decide (x.1 = c*x.2)
    have h (x : Pair p) (hx : f.zero x) :
        x.1 = (if b x then c else -c)*x.2 := by
      have hh : x.1^2 = (c*x.2)^2 := by rw [mul_pow,hc]; exact hx
      by_cases he : x.1 = c*x.2
      · simp [b,he]
      · simpa [b,he] using (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left he
    refine ⟨b,fun x y hx hy he => ?_⟩
    have hh : (if b y then c else -c)^2 = f.sign := by split <;> simp [hc]
    unfold zero
    rw [Prod.fst_sub,Prod.snd_sub,h x hx,h y hy,he,← mul_sub,mul_pow,hh]
  · have h (x : Pair p) (hx : f.zero x) : x = 0 := by
      by_cases he : x.2 = 0
      · have h₁ : x.1^2 = 0 := by simpa [he,zero] using hx
        exact Prod.ext (eq_zero_of_pow_eq_zero h₁) he
      · exact (hc ⟨x.1/x.2,by rw [div_pow,show x.1^2 = f.sign * x.2^2 from hx,
          mul_div_cancel_right₀ _ (pow_ne_zero _ he)]⟩).elim
    exact ⟨fun _ => false,fun x y hx hy _ => by simp [h x hx,h y hy,zero]⟩

theorem norm_packed (g : Grid) (hu : p.Coprime g.Q)
    (hr : 0 < r) (hs : 2*(r-1)^2 < p) :
    avg (fun x : Grid.Square N => Form.norm.indicator g p x) ≤
      2 * ((↑(N/r) : ℝ)+1)^2 / ((N:ℝ)+1)^2 := by
  obtain ⟨b,hb⟩ := Form.norm.root_lines (p := p)
  let code := fun x : Grid.Square N => (b (reduction g p x),chunk r x.1,chunk r x.2)
  have hi (x y : Grid.Square N) (hx : p ∣ Form.norm.value (g.shape x))
      (hy : p ∣ Form.norm.value (g.shape y)) (he : code x = code y) : x = y := by
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
    exact grid_packing g hu hr hs (Prod.mk.inj h₁).1 (Prod.mk.inj h₁).2
      (hb _ _ ((Form.norm.zero_iff g p x).mpr hx) ((Form.norm.zero_iff g p y).mpr hy) h₀)
  refine (packed _ code hi).trans_eq ?_
  simp [Grid.Square,sq]

theorem split_packed (g : Grid) (hu : p.Coprime g.Q) :
    avg (fun x : Grid.Square N => Form.split.indicator g p x) ≤
      2 * ((↑(N/p) : ℝ)+1) * ((N:ℝ)+1) / ((N:ℝ)+1)^2 := by
  obtain ⟨b,hb⟩ := Form.split.root_lines (p := p)
  let code := fun x : Grid.Square N => (b (reduction g p x),chunk p x.1,x.2)
  have hi (x y : Grid.Square N) (hx : p ∣ Form.split.value (g.shape x))
      (hy : p ∣ Form.split.value (g.shape y)) (he : code x = code y) : x = y := by
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₁
    have hz := hb _ _ ((Form.split.zero_iff g p x).mpr hx) ((Form.split.zero_iff g p y).mpr hy) h₀
    have hn : g.n x = g.n y := by rw [Grid.n,Grid.n,h₃]
    change ((g.m x:ZMod p) - (g.m y:ZMod p))^2 =
      (1:ZMod p) * ((g.n x:ZMod p) - (g.n y:ZMod p))^2 at hz
    rw [hn,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hz
    have hm := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    exact Prod.ext (chunk_eq h₂ (linear_eq hu ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm))) h₃
  refine (packed _ code hi).trans_eq ?_
  simp [Grid.Square,sq,mul_assoc]

end Pythagorean.Concentration.Form
