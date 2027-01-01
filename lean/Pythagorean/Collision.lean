import Pythagorean.Escape
import Pythagorean.Gram

/-!
# Weighted label collisions control the escape hypothesis

If some exact lift sends x to z, every actual transport sends x into
a fixed finite set formed from the kernel orbit of z and the error list.
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter
open scoped Topology

variable {A H Λ Y ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {r : Param → D}
  [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {h : D → Y → H}

def Sparse (μ : Measure Y) (R : H →* AddAut A) (h : D → Y → H) (r : Param → D) : Prop :=
  ∀ x : A, x ≠ 0 → ∀ z : A,
    Tendsto (area fun p => μ.real {y | R (h (r p) y) x = z}) atTop (𝓝 0)

def SparseAlong (μ : Measure Y) (R : H →* AddAut A) (h : D → Y → H) (u : ι → Weights) (P : Ultrafilter ι)
    (r : Param → D) : Prop :=
  ∀ x : A, x ≠ 0 → ∀ z : A,
    Tendsto (fun i => (u i).mean fun p => μ.real {y | R (h (r p) y) x = z}) (P : Filter ι) (𝓝 0)

theorem Sparse.along (hs : Sparse μ R h r) (hu : RespectsTriangles u P) :
    SparseAlong μ R h u P r :=
  fun x hx z => hu _ (fun _ => measureReal_nonneg) (hs x hx z)

theorem SmallKernel.images (hk : SmallKernel σ R) (z : A) (L : Finset H) :
    ∃ B : Finset A, ∀ q g x k, σ g = γ q → R g x = z → Near σ γ L q k → R k x ∈ B := by
  classical
  obtain ⟨K,hK⟩ := hk z
  refine ⟨(L ×ˢ K).image (fun t => R t.1 t.2),?_⟩
  rintro q g x k hg hx ⟨e,he,he'⟩
  let d := e⁻¹*k*g⁻¹
  have hd : σ d = 1 := by
    unfold d
    rw [map_mul,map_mul,map_inv,map_inv,he',hg,inv_mul_cancel_left,mul_inv_cancel]
  refine Finset.mem_image.mpr ⟨(e,R d z),Finset.mem_product.mpr ⟨he,hK d hd⟩,?_⟩
  change R e (R d z) = _
  rw [← hx]
  change (R e * R d * R g) x = _
  rw [← map_mul, ← map_mul]
  simp [d,mul_assoc]

theorem SparseAlong.escapes (hs : SparseAlong μ R h u P r)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y)) (hk : SmallKernel σ R) :
    escapes σ γ R u P r := by
  intro x hx z
  obtain ⟨B,hB⟩ := hk.images (γ := γ) z L
  let E := {p | ∃ g, σ g = γ (r p) ∧ R g x = z}
  let D := fun p a => {y | R (h (r p) y) x = a}
  have hle (p) : E.indicator (fun _ => (1:ℝ)) p ≤ ∑ a ∈ B, μ.real (D p a) := by
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]
      obtain ⟨g,hg,he⟩ := hp
      have hall : (⋃ a ∈ B, D p a) =ᵐ[μ] univ := by
        filter_upwards [ht (r p)] with y hy
        exact propext ⟨fun _ => trivial,fun _ =>
          mem_iUnion₂.mpr ⟨_,hB _ _ _ _ hg he hy,rfl⟩⟩
      have hreal := congrArg ENNReal.toReal (measure_congr hall)
      have heq : μ.real (⋃ a ∈ B, D p a) = 1 := hreal.trans probReal_univ
      exact heq.symm.le.trans (measureReal_biUnion_finset_le B (D p))
    · rw [indicator_of_notMem hp]
      exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hsum : Tendsto (fun i => ∑ a ∈ B, (u i).mean (fun p => μ.real (D p a))) (P : Filter ι)
      (𝓝 (∑ _a ∈ B, (0:ℝ))) :=
    tendsto_finsetSum _ fun a _ => hs x hx a
  rw [Finset.sum_const_zero] at hsum
  refine squeeze_zero_norm (fun i => ?_) hsum
  have hn (p) : 0 ≤ E.indicator (fun _ => (1:ℝ)) p := by
    by_cases he : p ∈ E <;> simp [he]
  rw [Real.norm_eq_abs,abs_of_nonneg ((u i).mean_nonneg hn)]
  exact ((u i).mean_mono hle).trans_eq ((u i).mean_sum B (fun a p => μ.real (D p a)))

theorem Sparse.escapes (hs : Sparse μ R h r) (hu : RespectsTriangles u P)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y)) (hk : SmallKernel σ R) :
    escapes σ γ R u P r := (hs.along hu).escapes ht hk

end Pythagorean.Labels
