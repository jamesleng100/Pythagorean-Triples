import Pythagorean.FrameSite
import Pythagorean.FrameQuotient
import Pythagorean.ArithRelation

/-!
# A finite error set uniform in the time and the base point
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


theorem Close.mem {p : Pins b} (hg : p.Close g s α) (ha : α ≤ 6*p.ε) : g ∈ p.L :=
  Subgroup.subset_closure (show g ∈ p.good from ⟨s,fun c => (hg c).trans_le ha⟩)

structure Approximation where
  g : D → p.L
  e : D → D
  finite : (range e).Finite
  near : ∀ q, p.Close (g q).val (q⁻¹ * e q) (2*p.ε)

variable {p}

namespace Approximation

variable (a : p.Approximation)

def γ (q : D) : p.Q := p.proj (a.g q)

theorem errors : ∃ F : Set D, F.Finite ∧
    ∀ q u v, u ∈ range a.e → v ∈ range a.e → v * u⁻¹ * (a.e q)⁻¹ ∈ F := by
  refine ⟨_,((a.finite.prod a.finite).prod a.finite).image
    (fun z => z.1.2 * z.1.1⁻¹ * z.2⁻¹),?_⟩
  intro q u v hu hv
  exact ⟨((u,v),a.e q),⟨⟨hu,hv⟩,mem_range_self q⟩,rfl⟩

theorem bound : ∃ L : Finset p.L, ∀ (q u v : D), u ∈ range a.e → v ∈ range a.e →
    ∀ h : p.L, p.Close h.val (q⁻¹ * v * u⁻¹) (6*p.ε) → Labels.Near p.proj a.γ L q h := by
  classical
  obtain ⟨F,hF,hmem⟩ := a.errors
  have hrep (w : D) : ∃ k : p.L, ∀ j : p.L, p.Close j.val w (8*p.ε) → p.proj j = p.proj k := by
    by_cases hs : ∃ k : p.L, p.Close k.val w (8*p.ε)
    · obtain ⟨k,hk⟩ := hs
      exact ⟨k,fun j hj => p.class_eq.mpr (hj.agree hk (by linarith [p.pos]))⟩
    exact ⟨1,fun j hj => (hs ⟨j,hj⟩).elim⟩
  choose r hr using hrep
  refine ⟨(hF.image r).toFinset,fun q u v hu hv h hh => ?_⟩
  let w := v * u⁻¹ * (a.e q)⁻¹
  have he := hh.mul (a.near q).inv
  rw [show q⁻¹ * v * u⁻¹ * (q⁻¹ * a.e q)⁻¹ = w by
      rw [mul_inv_rev,inv_inv]
      calc
        _ = (q⁻¹ * q) * w := by unfold w; ac_rfl
        _ = w := by rw [inv_mul_cancel,one_mul],
    show 6*p.ε + 2*p.ε = 8*p.ε by ring] at he
  refine ⟨r w,(hF.image r).mem_toFinset.mpr ⟨w,hmem q u v hu hv,rfl⟩,?_⟩
  rw [← hr w (h * (a.g q)⁻¹) he,map_mul,map_inv,γ,inv_mul_cancel_right]

end Approximation

end Pins
end Pattern
end Pythagorean.Frames

