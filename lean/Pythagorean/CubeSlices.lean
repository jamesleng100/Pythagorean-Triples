import Pythagorean.CubeSmooth

/-!
# Pulling back the kernel test by a map on a finite set

The map can have arbitrary fibres. A large correlation with a smooth
factor forces a large sum on one member of a fixed finite partition.
-/

noncomputable section

namespace Pythagorean.Cube

open Finset
open scoped Classical

variable {X : Type} {M Q N b D₀ : ℕ} {R α : ℝ} {K : ZMod M → ℂ}
    {s : Finset X} {v : X → ℕ} {g : X → ℂ}

def slice (s : Finset X) (v : X → ℕ) (D₀ : ℕ) (r : Cells Q b) :=
  s.filter fun z => v z ∈ chunk D₀ Q b r

theorem slices_cover (hQ : 0 < Q) (b : ℕ) (hv : ∀ z ∈ s, v z ∈ Icc 1 D₀) :
    (univ.biUnion (slice (Q := Q) (b := b) s v D₀)) = s := by
  ext z
  simp only [mem_biUnion,slice,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨r,h,_⟩
    exact h
  intro hz
  have hh := hv z hz
  rw [← chunks_cover hQ D₀ b] at hh
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hh
  exact ⟨r,hz,hr⟩

theorem slices_disjoint (s : Finset X) (v : X → ℕ) (D₀ Q b : ℕ) :
    (↑(univ : Finset (Cells Q b)) : Set (Cells Q b)).PairwiseDisjoint (slice (Q := Q) (b := b) s v D₀) := by
  intro i hi j hj hne
  exact disjoint_left.mpr fun _ h h' => disjoint_left.mp
    (chunks_disjoint D₀ Q b hi hj hne) (mem_filter.mp h).2 (mem_filter.mp h').2

namespace Kernel

theorem slice_bound (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hD : D₀ < M) (hv : ∀ z ∈ s, v z ∈ Icc 1 D₀)
    (hg : ∀ z ∈ s, ‖g z‖ ≤ 1)
    (hs : ∀ r : Cells Q b, ‖∑ z ∈ slice s v D₀ r, g z‖ ≤ α) (x : ZMod M) :
    ‖∑ z ∈ s, K (x-v z) * g z‖ ≤
      Fintype.card (Cells Q b) * (R*α) + s.card * (R/b) := by
  let t := slice (Q := Q) (b := b) s v D₀
  have ht (r : Cells Q b) :
      ‖∑ z ∈ t r, K (x-v z) * g z‖ ≤ R*α + (t r).card * (R/b) := by
    obtain ⟨c,hc,he⟩ := h.representative hQ hr hb hD x r
    have heq : (∑ z ∈ t r, K (x-v z) * g z) =
        c * (∑ z ∈ t r, g z) + ∑ z ∈ t r, (K (x-v z)-c) * g z := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hc (hs r) (norm_nonneg _) hr
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => R/b) ?_).trans_eq
      (by rw [sum_const,nsmul_eq_mul]))
    intro z hz
    obtain ⟨hz',hz''⟩ := mem_filter.mp hz
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg z hz')).trans (he _ hz'')
  have he (φ : X → ℂ) : (∑ z ∈ s, φ z) = ∑ r, ∑ z ∈ t r, φ z := by
    rw [← sum_biUnion (slices_disjoint _ _ _ _ _),slices_cover hQ b hv]
  have hc : ∑ r, (t r).card = s.card := by
    rw [← card_biUnion (slices_disjoint _ _ _ _ _),slices_cover hQ b hv]
  rw [he (fun z => K (x-v z) * g z)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun r _ => ht r)).trans_eq ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,hc]

theorem smooth_slice (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hD : D₀ < M) (hv : ∀ z ∈ s, v z ∈ Icc 1 D₀)
    (hg : ∀ z ∈ s, ‖g z‖ ≤ 1)
    (hs : ∀ r : Cells Q b, ‖∑ z ∈ slice s v D₀ r, g z‖ ≤ α) (x : ZMod M)
    (hn : N < M) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ z ∈ s, smooth N K f (x-v z) * g z‖ ≤
      Fintype.card (Cells Q b) * (R*α) + s.card * (R/b) := by
  let C := (Fintype.card (Cells Q b):ℝ) * (R*α) + s.card * (R/b)
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.slice_bound hQ hr hb hD hv hg hs x)
  have hp : 0 < M := Nat.zero_lt_of_lt hn
  simp only [smooth,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < M)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => C) ?_).trans ?_)
  · intro n _
    simp only [mul_assoc,← mul_sum,sub_right_comm x _ (n:ZMod M),norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans
      (h.slice_bound hQ hr hb hD hv hg hs (x-n))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) hC

end Kernel

end Pythagorean.Cube

