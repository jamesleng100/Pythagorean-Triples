import Pythagorean.CubePivot

/-!
# Successive phase replacements without a limit assumption on the cell sizes
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset Gaussian
open scoped Topology Classical

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {Q : ℕ} {L : Eight → Lattice}

def restrictPhases (χ : ι → Eight → D →* Circle) (s : Finset Eight) (k : ι)
    (j : Eight) : D →* Circle := if j ∈ s then χ k j else 1

theorem Structure.telescope (h : Structure) (hL : Separate L) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → D →* Circle) (c : Eight → ℂ)
    (hu : ∀ i, Signal.Flat (planeData P N hn ht (fun k => χ k i)) (c i))
    (s : Finset Eight) :
    Tendsto (fun k => total L r (N k) (restrictPhases χ s k) -
      (∏ j ∈ s, c j) * total L r (N k) 1) P (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty =>
    have he (k : ι) : restrictPhases χ ∅ k = 1 := by funext j; simp [restrictPhases]
    simp [he]
  | @insert i s hi ih =>
    let X := restrictPhases χ (insert i s)
    let Y := restrictPhases χ s
    have he (k : ι) (j : Eight) (hj : j ≠ i) : X k j = Y k j := by
      simp [X,Y,restrictPhases,hj]
    have ho (k : ι) : Y k i = 1 := by simp [Y,restrictPhases,hi]
    have hx : (fun k => X k i) = fun k => χ k i := by funext k; simp [X,restrictPhases]
    have hd : Signal.Flat (planeData P N hn ht (fun k => X k i)) (c i) := hx.symm ▸ hu i
    have hs := (h.pivot hL r hn ht i X Y he ho hd).add (ih.const_mul (c i))
    rw [mul_zero,add_zero] at hs
    refine hs.congr' (Eventually.of_forall fun k => ?_)
    rw [prod_insert hi]
    dsimp only [X,Y]
    ring

theorem Structure.product_limit (h : Structure) (hL : Separate L) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → D →* Circle) (c : Eight → ℂ)
    (hu : ∀ i, Signal.Flat (planeData P N hn ht (fun k => χ k i)) (c i)) :
    Tendsto (fun k => total L r (N k) (χ k) -
      (∏ j, c j) * total L r (N k) 1) P (𝓝 0) := by
  have he (k : ι) : restrictPhases χ univ k = χ k := by
    funext j
    simp [restrictPhases]
  simpa only [he] using h.telescope hL r hn ht χ c hu univ

end Pythagorean.Cube

