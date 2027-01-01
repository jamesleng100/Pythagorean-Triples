import Pythagorean.DriftFactor

/-!
# Phase products whose limiting characters have zero drift

The leading constant may depend arbitrarily on the scale. The class
is closed under products and integer powers.
-/

noncomputable section

namespace Pythagorean.Drift

open Filter Gaussian Principal Cube Finset
open scoped Topology Classical

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {L : Eight → Lattice}
    {A : Projection} {f g : ι → Lattice → Circle}

def Mode (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice) (f : ι → Lattice → Circle) :=
  ∃ (b : ι → Circle) (χ : ι → Eight → Phase) (ξ : Eight → Phase),
    (∀ i q, Tendsto (fun k => χ k i q) P (𝓝 (ξ i q))) ∧ (∀ i, A.get (ξ i) = 0) ∧
    ∀ k z, f k z = b k * ∏ i, χ k i (inputs L z i)

theorem Projection.get_zpow (A : Projection) (χ : Phase) (n : ℤ) :
    A.get (χ^n) = n * A.get χ := by
  let g : Additive Phase →+ ℝ :=
    { toFun := fun x => A.get x.toMul
      map_zero' := A.one
      map_add' := fun x y => A.mul _ _ }
  have hh := map_zsmul g n (Additive.ofMul χ)
  rw [zsmul_eq_mul] at hh
  exact hh

theorem Mode.const (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice) (b : ι → Circle) :
    Mode P A L (fun k _ => b k) := by
  refine ⟨b,fun _ _ => 1,fun _ => 1,fun _ _ => tendsto_const_nhds,fun _ => A.one,?_⟩
  simp

theorem Mode.mul (hf : Mode P A L f) (hg : Mode P A L g) :
    Mode P A L (fun k z => f k z * g k z) := by
  obtain ⟨b,χ,ξ,hχ,hξ,he⟩ := hf
  obtain ⟨c,ψ,ζ,hψ,hζ,hd⟩ := hg
  refine ⟨fun k => b k*c k,fun k i => χ k i * ψ k i,fun i => ξ i * ζ i,
    fun i q => (hχ i q).mul (hψ i q),fun i => by rw [A.mul,hξ,hζ,zero_add],?_⟩
  intro k z
  simp only [he,hd,MonoidHom.mul_apply,prod_mul_distrib]
  ac_rfl

theorem Mode.zpow (hf : Mode P A L f) (n : ℤ) :
    Mode P A L (fun k z => (f k z)^n) := by
  obtain ⟨b,χ,ξ,hχ,hξ,he⟩ := hf
  refine ⟨fun k => b k^n,fun k i => χ k i^n,fun i => ξ i^n,
    fun i q => ?_,fun i => by rw [A.get_zpow,hξ,mul_zero],?_⟩
  · simp only [MonoidHom.zpow_apply]
    exact (hχ i q).zpow n
  intro k z
  simp only [he,mul_zpow,MonoidHom.zpow_apply,prod_zpow]

theorem Mode.prod {J : Type} (s : Finset J) (v : J → ι → Lattice → Circle)
    (h : ∀ j ∈ s, Mode P A L (v j)) :
    Mode P A L (fun k z => ∏ j ∈ s, v j k z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Mode.const P A L (fun _ => 1)
  | @insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

def imbalance (L : Eight → Lattice) (N : ℕ) (R : Rect) (G : Lattice → ℂ) :=
  ((∑ z ∈ R.cut L N, G z) - R.share L N * (∑ z ∈ sample L N, G z)) / (scale N:ℂ)

theorem Mode.rectangle (h : Mode P A L f) (hs : Structure) (hL : Separate L) (ho : Oblique L)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop) (R : ι → Rect) :
    Tendsto (fun k => imbalance L (N k) (R k) (fun z => (f k z:ℂ))) P (𝓝 0) := by
  obtain ⟨b,χ,ξ,hχ,hξ,he⟩ := h
  have hr (i : Eight) : Regular (planeData P N hn ht (fun k => χ k i)) := by
    refine A.regular (χ := ξ i) ⟨∅,Signal.sparse_empty,?_⟩ (hξ i)
    exact fun p _ _ => (continuous_subtype_val.tendsto _).comp (hχ i (posNat p))
  have hh := factorize hs hL ho hn ht χ hr R
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with k hk
  have he' (z) : (f k z:ℂ) = (b k:ℂ) * phaseProduct L (χ k) z := by
    rw [he,Circle.coe_mul]
    exact congrArg ((b k:ℂ) * ·) (map_prod Circle.coeHom (fun i => χ k i (inputs L z i)) univ)
  have hv : imbalance L (N k) (R k) (fun z => (f k z:ℂ)) =
      (b k:ℂ) * imbalance L (N k) (R k) (phaseProduct L (χ k)) := by
    simp only [imbalance,he',← mul_sum]
    ring
  rw [dist_zero_right,hv,norm_mul,Circle.norm_coe,one_mul]
  rw [dist_zero_right] at hk
  exact hk

end Pythagorean.Drift

