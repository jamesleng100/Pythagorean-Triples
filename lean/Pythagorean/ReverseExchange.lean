import Pythagorean.ReverseList

/-!
# The weighted bound after exchanging the complementary inputs
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Concentration

variable {G : Type} [CommGroup G] {f : D → G} {J : Type} [Fintype J] [Nonempty J]
  {B C : Set G} [Fintype B] [Fintype C] {s : Scales} {E : Set Param}

theorem reverse_exchange (η : D →* G) (H : Subgroup G) [Fintype H] (F : G → G)
    (hf : ∀ p ∈ E, f (legTwo p) = F (f (legOne p)))
    (A : J → ℕ) (b : ℕ) (ho : ∀ j, b ≤ A j) (N : ℕ)
    (hb : ∀ p ∈ (s.law A b ho N).shapes, f (legTwo p) / η (legTwo p) ∈ B)
    (hc : ∀ x y : s.Sample J N, (f (legOne (s.point A b ho (s.swapHigh x y))) /
      η (legOne (s.point A b ho (s.swapHigh x y)))) /
      (f (legOne (s.point A b ho x)) / η (legOne (s.point A b ho x))) ∈ C)
    {ε : ℝ} (ha : ∀ v, (s.law A b ho N).mean (fun p => flag (f (legTwo p) = v)) ≤ ε) :
    (s.law A b ho N).mean (E.indicator fun _ => (1:ℝ)) ≤
      2 * (s.law A b ho N).mean (fun p => flag (exceptional (outside η H) s.Y p)) +
        Fintype.card (Choices B C H) * ε := by
  classical
  let point := @Scales.point s J N A b ho
  have ht (x : s.Sample J N) : f (legTwo (point x)) / η (legTwo (point x)) ∈ B :=
    hb _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hm (u : Param → ℝ) : (s.law A b ho N).mean u = avg (fun x => u (point x)) :=
    Weights.sample_mean _ _
  simp only [hm] at ha ⊢
  have he (p : Param) : E.indicator (fun _ => (1:ℝ)) p = flag (p ∈ E) := by
    by_cases hp : p ∈ E <;> simp [flag,hp]
  simp only [he]
  let I := s.Sample J N
  exact sample_bound ((Equiv.prodComm I I).trans s.exchange) (fun x => point x ∈ E)
    (fun x => exceptional (outside η H) s.Y (point x)) (fun x => f (legTwo (point x)))
    (fun y (j : Choices B C H) => prediction F (f (legOne (point y)) / η (legOne (point y)))
      (s.lowProduct y.1.2 η) j)
    (fun x y => reverse_list η H F hf A b ho x y ht (hc y x)) ha

end Pythagorean.Local

