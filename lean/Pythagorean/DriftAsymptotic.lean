import Pythagorean.DriftApprox

/-!
# One-sided estimates up to a vanishing error at the area scale
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Filter Finset
open scoped Topology Classical

variable {ι I J : Type} {P : Ultrafilter ι} {N : ι → ℕ}
  {f g f' g' : ι → ℝ} {L : Eight → Lattice}

def Below (P : Ultrafilter ι) (N : ι → ℕ) (f g : ι → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (P : Filter ι), f k ≤ g k + ε * scale (N k)

namespace Below

theorem mono (h : Below P N f g) (hl : ∀ᶠ k in (P : Filter ι), f' k ≤ f k)
    (hr : ∀ᶠ k in (P : Filter ι), g k ≤ g' k) : Below P N f' g' := by
  intro ε he
  filter_upwards [h ε he,hl,hr] with k hk h₁ h₂
  exact h₁.trans (hk.trans (add_le_add h₂ le_rfl))

theorem add (h : Below P N f g) (h' : Below P N f' g') :
    Below P N (fun k => f k + f' k) (fun k => g k + g' k) := by
  intro ε he
  filter_upwards [h _ (half_pos he),h' _ (half_pos he)] with k hk h₁
  linarith only [hk,h₁]

theorem sum {a b : J → ι → ℝ} (s : Finset J) (h : ∀ j ∈ s, Below P N (a j) (b j)) :
    Below P N (fun k => ∑ j ∈ s, a j k) (fun k => ∑ j ∈ s, b j k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    filter_upwards with k
    simp only [sum_empty,zero_add]
    exact (mul_pos he (scale_pos _)).le
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def average (s : Finset Lattice) (v : Lattice → ℝ) := (∑ x ∈ s, v x) / s.card

theorem average_nonneg (s : Finset Lattice) {v : Lattice → ℝ} (h : ∀ x, 0 ≤ v x) :
    0 ≤ average s v := div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

variable [Fintype I] {V : ι → Lattice → UnitAddTorus I}

theorem rectangles (R : ι → Rect) (F : C(UnitAddTorus I,ℝ))
    (h : ∀ f, Tests P N L R V f) :
    Below P N (fun k => ∑ z ∈ (R k).cut L (N k), F (V k z))
      (fun k => ((R k).cut L (N k)).card * average (sample L (N k)) (fun z => F (V k z))) := by
  let f : C(UnitAddTorus I,ℂ) := ⟨fun x => F x,Complex.continuous_ofReal.comp F.continuous⟩
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (h f) ε he] with k hk
  let s := sample L (N k)
  let t := (R k).cut L (N k)
  let g := fun z => F (V k z)
  have heq : imbalance L (N k) (R k) (fun z => f (V k z)) =
      (((∑ z ∈ t, g z) - t.card * average s g:ℝ):ℂ) / (scale (N k):ℂ) := by
    simp only [imbalance,f,ContinuousMap.coe_mk,Rect.share,s,t,g,average]
    push_cast
    ring
  rw [dist_zero_right,heq,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (scale_pos _),div_lt_iff₀ (scale_pos _)] at hk
  exact (sub_le_iff_le_add'.mp (abs_lt.mp hk).2.le)

end Below

end Pythagorean.Drift

