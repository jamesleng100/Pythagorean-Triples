import Pythagorean.FirstOrder

/-!
# One first-order test and its small perturbations
-/

noncomputable section

namespace Pythagorean.Infinitesimal

open Filter Set
open scoped Topology

variable {R I : Type} [CommRing R] [Algebra ℚ R]
  {x y : I → Rˣ} {a b : I → ℚ} {s : Finset I}

def test (L : Log R) (u : Rˣ) := L (Additive.ofMul u)

def fit (ε a b x y : ℝ) : Prop :=
  |a*x + b*y| < ε * (|x| + |y|)

theorem linear_test (hs : s.Nonempty)
    (hu : ∀ i ∈ s, (x i:R) - 1 ∈ Ideal.jacobson (⊥ : Ideal R) ∧
      (y i:R) - 1 ∈ Ideal.jacobson (⊥ : Ideal R))
    (he : ∀ i ∈ s, a i • ((x i:R)-1) + b i • ((y i:R)-1) = 0)
    (hn : ∀ i ∈ s, x i ≠ 1 ∨ y i ≠ 1) :
    ∃ L : Log R, (∀ i ∈ s, (a i:ℝ) * test L (x i) + (b i:ℝ) * test L (y i) = 0) ∧
      ∃ i ∈ s, test L (x i) ≠ 0 ∨ test L (y i) ≠ 0 := by
  let X (i) := (x i:R) - 1
  let Y (i) := (y i:R) - 1
  let S := X '' (s : Set I) ∪ Y '' (s : Set I)
  have hS : S.Finite := (s.finite_toSet.image X).union (s.finite_toSet.image Y)
  have hm : S ⊆ Ideal.jacobson (⊥ : Ideal R) := by
    rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact (hu i hi).1
    · exact (hu i hi).2
  have hn' : ∃ z ∈ S, z ≠ 0 := by
    obtain ⟨i,hi⟩ := hs
    rcases hn i hi with h|h
    · exact ⟨_,.inl ⟨i,hi,rfl⟩,fun he => h (Units.ext (sub_eq_zero.mp he))⟩
    · exact ⟨_,.inr ⟨i,hi,rfl⟩,fun he => h (Units.ext (sub_eq_zero.mp he))⟩
  obtain ⟨z,hz,hz'⟩ := nontrivial_square S hS hn' hm
  obtain ⟨ℓ,hℓ,hl⟩ := separating hz'
  obtain ⟨L,hL⟩ := global_log (J := Ideal.span S) ℓ hℓ
  have hx (i) (hi : i ∈ s) : test L (x i) = (ℓ (X i) : ℝ) :=
    hL _ (Ideal.subset_span (.inl ⟨i,hi,rfl⟩))
  have hy (i) (hi : i ∈ s) : test L (y i) = (ℓ (Y i) : ℝ) :=
    hL _ (Ideal.subset_span (.inr ⟨i,hi,rfl⟩))
  refine ⟨L,?_,?_⟩
  · intro i hi
    have hh := congrArg ℓ (he i hi)
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at hh
    rw [hx i hi,hy i hi]
    unfold X Y
    exact_mod_cast hh
  · rcases hz with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨i,hi,.inl (by rw [hx i hi,hl,Rat.cast_one]; exact one_ne_zero)⟩
    · exact ⟨i,hi,.inr (by rw [hy i hi,hl,Rat.cast_one]; exact one_ne_zero)⟩

theorem perturb {ε : ℝ} (hε : 0 < ε) (a b x y r s : ℝ)
    (he : a*x + b*y = 0) (hh : x = 0 → y = 0 → fit ε a b r s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), fit ε a b (x+t*r) (y+t*s) := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [zero_add,zero_add,fit,show a*(t*r)+b*(t*s) = t*(a*r+b*s) by ring,
      abs_mul,abs_mul,abs_mul,abs_of_pos ht',← mul_add,mul_left_comm ε]
    exact mul_lt_mul_of_pos_left (hh rfl rfl) ht'
  have hp : 0 < |x| + |y| := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h ⟨hx,hy⟩
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hy)
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hx) (abs_nonneg _)
  let f := fun t : ℝ => |a*(x+t*r)+b*(y+t*s)|
  let g := fun t : ℝ => ε*(|x+t*r|+|y+t*s|)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h₀ : f 0 < g 0 := by simpa [f,g,he] using mul_pos hε hp
  exact ((hf.tendsto 0).eventually_lt (hg.tendsto 0) h₀).filter_mono nhdsWithin_le_nhds

end Pythagorean.Infinitesimal

