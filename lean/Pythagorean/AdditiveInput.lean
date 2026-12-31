import Pythagorean.PerturbedTests
import Pythagorean.SquareWeight

/-!
# The uniform additive estimate needed to lift square relations

The two variables are the ratios to the hypotenuse. The tolerance is
1/(N+1) and the defect cardinality bound is independent of N.
-/

noncomputable section

namespace Pythagorean.Infinitesimal

open Set Filter Labels Commuting
open scoped Topology Classical

def bounded (U : D → ℝ) (l : ℕ) :=
  ∃ B : Finset ℝ, B.card ≤ l ∧ ∀ q r, U (q*r) - U q - U r ∈ B

def approx (U : D → ℝ) (a b ε : ℝ) : Set Param :=
  {p | fit ε ((lhs square p : ℚ) : ℝ) ((rhs square p : ℚ) : ℝ) (a + U (legOne p)) (b + U (legTwo p))}

def tolerance (N : ℕ) : ℝ := 1 / (N+1:ℝ)

def AdditiveEstimate : Prop :=
  ∀ (l : ℕ) (U : ℕ → D → ℝ) (a b : ℕ → ℝ), (∀ n, bounded (U n) l) →
    Tendsto (fun n => area ((approx (U n) (a n) (b n) (tolerance n)).indicator
      fun _ => (1:ℝ)) n) atTop (𝓝 0)

variable {R : Type} [CommRing R] {f : D → Rˣ}

theorem test_mul (L : Log R) (a b : Rˣ) : test L (a*b) = test L a + test L b :=
  map_add L (Additive.ofMul a) (Additive.ofMul b)

theorem test_bound (hd : FiniteDefect f) :
    ∃ l, ∀ L : Log R, bounded (fun q => test L (f q)) l := by
  obtain ⟨B,hB⟩ := hd
  refine ⟨B.card,fun L => ⟨B.image (test L),Finset.card_image_le,fun q r => ?_⟩⟩
  obtain ⟨b,hb,he⟩ := hB q r
  refine Finset.mem_image.mpr ⟨b,hb,?_⟩
  dsimp only
  rw [he,test_mul,test_mul]
  ring

variable [Algebra ℚ R]

def unaligned (f : D → Rˣ) (a b : Rˣ) : Set Param :=
  {p | let x := a * f (legOne p)
       let y := b * f (legTwo p)
       ((x:R)-1 ∈ Ideal.jacobson (⊥ : Ideal R) ∧ (y:R)-1 ∈ Ideal.jacobson (⊥ : Ideal R)) ∧
       lhs square p • ((x:R)-1) + rhs square p • ((y:R)-1) = 0 ∧ (x ≠ 1 ∨ y ≠ 1)}

theorem lift_area (h : AdditiveEstimate) (hd : FiniteDefect f) (a b : Rˣ) :
    Tendsto (area ((unaligned f a b).indicator fun _ => (1:ℝ))) atTop (𝓝 0) := by
  let x := fun p => a * f (legOne p)
  let y := fun p => b * f (legTwo p)
  let E := unaligned f a b
  have hh (n : ℕ) : ∃ L : Log R, ∀ p ∈ triangle n, p ∈ E →
      p ∈ approx (fun q => test L (f q)) (test L a) (test L b) (tolerance n) := by
    let s := (triangle n).filter (· ∈ E)
    obtain ⟨L,hL⟩ := finite_tests (a := lhs square) (b := rhs square) (x := x) (y := y)
      (show 0 < tolerance n by unfold tolerance; positivity) s
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
      (fun _ hp => (Finset.mem_filter.mp hp).2.2.1)
      (fun _ hp => (Finset.mem_filter.mp hp).2.2.2)
    refine ⟨L,fun p hp hE => ?_⟩
    simpa only [x,y,test_mul,approx,Set.mem_ofPred_eq] using hL p (Finset.mem_filter.mpr ⟨hp,hE⟩)
  choose L hL using hh
  obtain ⟨l,hl⟩ := test_bound hd
  have ht := h l (fun n q => test (L n) (f q)) (fun n => test (L n) a)
    (fun n => test (L n) b) (fun _ => hl _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      (sq_nonneg _)
  · intro n
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) (sq_nonneg _)
    by_cases he : p ∈ unaligned f a b
    · rw [indicator_of_mem he,indicator_of_mem (hL n p hp he)]
    · rw [indicator_of_notMem he]
      exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem lifting {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
    (ht : RespectsTriangles u P) (h : AdditiveEstimate)
    (hd : FiniteDefect f) (a b : Rˣ) : Rare u P (unaligned f a b) :=
  ht _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) (lift_area h hd a b)

end Pythagorean.Infinitesimal

