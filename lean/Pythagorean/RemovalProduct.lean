import Pythagorean.RemovalScore
import Pythagorean.RemovalExchange

/-!
# The freezing estimate for the limit of finite product laws
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory Filter Concentration
open scoped Classical

variable {B J Z : Type} {X Y : ℕ → Type} {S : Finset J}
    {U : Set (Raw B J Z)} {A : ℝ → Set (Raw B J Z)}

def productPoint (b : ∀ n, X n → B) (z : ∀ n, Y n → Z)
    (n : ℕ) (p : X n × (J → Y n)) : Raw B J Z :=
  (n,b n p.1,z n ∘ p.2)

variable [Fintype J] [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {b : ∀ n, X n → B} {z : ∀ n, Y n → Z}

theorem product_freeze (b : ∀ n, X n → B) (z : ∀ n, Y n → Z)
    (hu : Uses S U) (t : Finset ℝ) (ha : ∀ r, Uses S (A r)) (V : Set (Raw B J Z)) (n : ℕ) :
    ∃ c : J → Z, |avg (fun p => residual U t A (productPoint b z n p) *
        flag (productPoint b z n p ∈ V))| ≤
      |avg (fun p => residual U t A (productPoint b z n p) *
        flag ((n,b n p.1,mix S (z n ∘ p.2) c) ∈ V))| := by
  let f := fun p => residual U t A (productPoint (J := J) b z n p)
  let g := fun p => flag (productPoint b z n p ∈ V)
  have hf (x : X n) (a c : J → Y n) : f (x,mix S a c) = f (x,a) := by
    have he (W : Set (Raw B J Z)) (hw : Uses S W) :
        flag (productPoint b z n (x,mix S a c) ∈ W) = flag (productPoint b z n (x,a) ∈ W) := by
      refine congrArg flag (propext (hw n (b n x) _ _ ?_))
      intro j hj
      simp [mix,hj]
    unfold f residual
    rw [he U hu]
    congr 1
    exact Finset.sum_congr rfl fun r _ => congrArg (r * ·) (he _ (ha r))
  obtain ⟨c,hc⟩ := freeze_average S f g hf
  refine ⟨z n ∘ c,le_of_le_of_eq hc (congrArg abs (avg_congr ?_))⟩
  rintro ⟨x,a⟩
  have he : z n ∘ mix S a c = mix S (z n ∘ a) (z n ∘ c) := by
    ext j
    by_cases hj : j ∈ S <;> simp [mix,hj]
  simp only [f,g,productPoint,he]

theorem product_score {P : Ultrafilter ℕ} {μ : Measure (Ultrafilter (Raw B J Z))}
    (h : Law P (productPoint b z) μ) (hu : Uses S U) (t : Finset ℝ)
    (ha : ∀ r, Uses S (A r)) (V : Set (Raw B J Z)) :
    ∃ c : ℕ → J → Z,
      |score μ (stone U) t (fun r => stone (A r)) (stone V)| ≤
      |score μ (stone U) t (fun r => stone (A r)) (stone (slice S c V))| := by
  choose c hc using product_freeze b z hu t ha V
  exact ⟨c,le_of_tendsto_of_tendsto' (h.score_limit U t A V).abs
    (h.score_limit U t A (slice S c V)).abs hc⟩

end Pythagorean.Removal

