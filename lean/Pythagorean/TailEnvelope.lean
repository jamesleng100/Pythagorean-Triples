import Pythagorean.Successive

/-!
# Measurable tail suprema of a uniformly bounded sequence
-/

noncomputable section

namespace Pythagorean.Successive

open Filter Set
open scoped Topology

variable {X : Type} {f : ℕ → X → ℝ} {B : ℝ}

def tail (f : ℕ → X → ℝ) (n : ℕ) (x : X) := ⨆ j : {k // n ≤ k}, f j x
def envelope (f : ℕ → X → ℝ) (x : X) := ⨅ n, tail f n x

theorem tail_measurable [MeasurableSpace X] (hm : ∀ n, Measurable (f n)) (n : ℕ) :
    Measurable (tail f n) :=
  Measurable.iSup (f := fun j : {k // n ≤ k} => f j) fun _ => hm _

theorem tail_ge (hb : ∀ n x, |f n x| ≤ B) (x : X) {n j : ℕ} (hj : n ≤ j) :
    f j x ≤ tail f n x := by
  unfold tail
  refine le_ciSup (f := fun k : {k // n ≤ k} => f k x) ?_ ⟨j,hj⟩
  exact ⟨B,by rintro _ ⟨k,rfl⟩; exact (abs_le.mp (hb _ _)).2⟩

theorem tail_le (x : X) {n : ℕ} {a : ℝ} (h : ∀ j ≥ n, f j x ≤ a) :
    tail f n x ≤ a := by
  have : Nonempty {k // n ≤ k} := ⟨⟨n,le_rfl⟩⟩
  exact ciSup_le fun j => h _ j.property

theorem tail_bound (hb : ∀ n x, |f n x| ≤ B) (n : ℕ) (x : X) :
    |tail f n x| ≤ B :=
  abs_le.mpr ⟨(abs_le.mp (hb n x)).1.trans (tail_ge hb x le_rfl),
    tail_le x fun j _ => (abs_le.mp (hb j x)).2⟩

theorem tail_bddBelow (hb : ∀ n x, |f n x| ≤ B) (x : X) :
    BddBelow (range fun n => tail f n x) :=
  ⟨-B,by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (tail_bound hb n x)).1⟩

theorem tail_limit (hb : ∀ n x, |f n x| ≤ B) (x : X) :
    Tendsto (fun n => tail f n x) atTop (𝓝 (envelope f x)) := by
  apply tendsto_atTop_ciInf _ (tail_bddBelow hb x)
  intro n j hn
  exact tail_le x fun k hk => tail_ge hb x (hn.trans hk)

theorem tail_below (hb : ∀ n x, |f n x| ≤ B) (x : X) (a : ℝ)
    (h : ∀ᶠ n in atTop, f n x ≤ a) : envelope f x ≤ a := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  exact (ciInf_le (tail_bddBelow hb x) n).trans (tail_le x hn)

theorem tail_above (hb : ∀ n x, |f n x| ≤ B) (x : X) (a : ℝ)
    (h : ∀ᶠ n in atTop, a ≤ f n x) : a ≤ envelope f x := by
  apply le_ciInf
  intro n
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop n).and h).exists
  exact hj'.trans (tail_ge hb x hj)

end Pythagorean.Successive
