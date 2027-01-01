import Pythagorean.DriftMode
import Pythagorean.TorusShift

/-!
# From characters to continuous tests on the torus
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Cube Filter Finset UnitAddTorus
open scoped Topology Classical

variable {ι I : Type} [Fintype I] {P : Ultrafilter ι} {N : ι → ℕ} {L : Eight → Lattice}
    {A : Projection} {X : ι → Lattice → UnitAddTorus I}

theorem monomial
    (h : ∀ j, Mode P A L (fun k z => AddCircle.toCircle (X k z j))) (n : I → ℤ) :
    ∃ f, Mode P A L f ∧ ∀ k z, mFourier n (X k z) = (f k z:ℂ) := by
  let F := fun j k z => AddCircle.toCircle (X k z j) ^ n j
  refine ⟨_,Mode.prod univ F (fun j _ => (h j).zpow (n j)),fun k z => ?_⟩
  simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,AddCircle.toCircle_zsmul]
  exact (map_prod Circle.coeHom (fun i => F i k z) univ).symm

theorem imbalance_bound (L : Eight → Lattice) (N : ℕ) (R : Rect)
    (X : Lattice → UnitAddTorus I) (f : C(UnitAddTorus I,ℂ)) :
    ‖imbalance L N R (fun z => f (X z))‖ ≤ 8 * ‖f‖ := by
  have hh (E : Finset Lattice) (he : E ⊆ sample L N) :
      ‖∑ z ∈ E, f (X z)‖ ≤ 4*scale N * ‖f‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun z _ => f.norm_coe_le_norm (X z))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card he)).trans (region_card _ _)) (norm_nonneg _)
  rw [imbalance,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _),
    div_le_iff₀ (scale_pos _)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (R.share_bound L N).1]
  exact (add_le_add (hh _ (filter_subset _ _))
    ((mul_le_of_le_one_left (norm_nonneg _) (R.share_bound L N).2).trans
      (hh _ (Subset.refl _)))).trans_eq (by ring)

def Tests (P : Ultrafilter ι) (N : ι → ℕ) (L : Eight → Lattice) (R : ι → Rect)
    (X : ι → Lattice → UnitAddTorus I) (f : C(UnitAddTorus I,ℂ)) :=
  Tendsto (fun k => imbalance L (N k) (R k) (fun z => f (X k z))) P (𝓝 0)

theorem polynomial_rectangle (h : ∀ j, Mode P A L (fun k z => AddCircle.toCircle (X k z j)))
    (hs : Structure) (hL : Separate L) (ho : Oblique L)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop) (R : ι → Rect)
    {f : C(UnitAddTorus I,ℂ)} (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    Tests P N L R X f := by
  induction hf using Submodule.span_induction with
  | mem f hh =>
    obtain ⟨n,rfl⟩ := hh
    obtain ⟨g,hg,he⟩ := monomial h n
    simpa only [Tests,he] using hg.rectangle hs hL ho hn ht R
  | zero => simp [Tests,imbalance]
  | add f g _ _ h₁ h₂ =>
    unfold Tests at *
    have he := h₁.add h₂
    rw [add_zero] at he
    refine he.congr' (Eventually.of_forall fun k => ?_)
    simp only [imbalance,ContinuousMap.add_apply,sum_add_distrib]
    ring
  | smul z f _ hh =>
    unfold Tests at *
    have he := hh.const_mul z
    rw [mul_zero] at he
    refine he.congr' (Eventually.of_forall fun k => ?_)
    simp only [imbalance,ContinuousMap.smul_apply,smul_eq_mul,← mul_sum]
    ring

theorem test_rectangle (h : ∀ j, Mode P A L (fun k z => AddCircle.toCircle (X k z j)))
    (hs : Structure) (hL : Separate L) (ho : Oblique L)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop) (R : ι → Rect)
    (f : C(UnitAddTorus I,ℂ)) : Tests P N L R X f := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let S : Submodule ℂ C(UnitAddTorus I,ℂ) := Submodule.span ℂ (Set.range mFourier)
  have hh : f ∈ closure (S : Set C(UnitAddTorus I,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hh (ε/16) (by positivity)
  rw [dist_eq_norm] at hd
  have hx := polynomial_rectangle h hs hL ho hn ht R (f := g) hg
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos he)] with k hk
  have hu := imbalance_bound L (N k) (R k) (X k) (f-g)
  let T := fun F : C(UnitAddTorus I,ℂ) => imbalance L (N k) (R k) (fun z => F (X k z))
  have heq : T (f-g) = T f - T g := by
    simp only [T,imbalance,ContinuousMap.sub_apply,sum_sub_distrib]
    ring
  rw [dist_zero_right] at hk ⊢
  change ‖T (f-g)‖ ≤ _ at hu
  rw [heq] at hu
  exact (norm_le_norm_sub_add (T f) (T g)).trans_lt (by linarith only [hu,hk,hd])

end Pythagorean.Drift

