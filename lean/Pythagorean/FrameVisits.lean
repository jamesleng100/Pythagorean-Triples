import Pythagorean.FrameApprox
import Pythagorean.FrameBase

/-!
# Two returns to the reference vectors give a uniform finite set of time corrections
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Relations Frames

variable {I : Type} (ψ : Space A → k.V)



variable {k ψ} {b : Pattern I k.V}

namespace Book

variable (d : k.Book ψ b)

open Pattern Set

variable (p : Pins b)

def visit : Set A.X := {x | p.AtTime (d.v x) 1 p.ε}

theorem dist_meas (i : I) (v : k.V) (r : ℝ) :
    MeasurableSet[A.U] {x | dist (d.v x i) v < r} := by
  letI : MeasurableSpace A.X := A.U
  exact ((d.meas_vector i).dist stronglyMeasurable_const).measurableSet_lt stronglyMeasurable_const

theorem visit_eq : d.visit p = {x | dist (d.v x (p.key false)) (b.v (p.key false)) < p.ε ∧
    dist (d.v x (p.key true)) (b.v (p.key true)) < p.ε} := by
  ext x
  simp [visit,p.at_one,Bool.forall_bool]

theorem visit_meas : MeasurableSet[A.U] (d.visit p) := by
  rw [d.visit_eq p]
  exact (d.dist_meas _ _ _).inter (d.dist_meas _ _ _)

theorem visit_pos (h : d.Based) : A.μ (d.visit p) ≠ 0 := by
  rw [d.visit_eq p]
  exact h.near _ _ _ p.pos

theorem bounded (h : d.Based) : Nonempty p.Approximation := by
  obtain ⟨F,hF⟩ := more_than_half (A := A) (A.closed.1 _ (d.visit_meas p)) (d.visit_pos p h)
  have hm : MeasurableSet (⋃ q ∈ F, A.T.T q ⁻¹' d.visit p) :=
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      (A.T.preserves q).measurable (A.closed.1 _ (d.visit_meas p))
  let E := (fun z : D × D => z.1 * z.2⁻¹) '' ((F : Set D) ×ˢ (F : Set D))
  have ht (s : D) : ∃ (g : p.L) (e : D), e ∈ E ∧ p.Close g.val (s⁻¹*e) (2*p.ε) := by
    obtain ⟨x,hx,hu,hv⟩ := two_visits hm hF s d.good_times
    obtain ⟨r,hr,hy⟩ := mem_iUnion₂.mp hu
    obtain ⟨t,ht,hz⟩ := mem_iUnion₂.mp hv
    let q := t*s*r⁻¹
    have he : A.T.T q (A.T.T r x) = A.T.T t (A.T.T s x) := by
      rw [← A.T.mul,show q*r = t*s by exact inv_mul_cancel_right _ _,A.T.mul]
    have ha : d.Good (A.T.T q (A.T.T r x)) := by rw [← A.T.mul]; exact hx _
    obtain ⟨g,_,hg⟩ := d.edge (hx r) ha
    have hs : p.AtTime (d.v (A.T.T r x)) 1 p.ε := hy
    have hw : p.AtTime (d.v (A.T.T q (A.T.T r x))) 1 p.ε := by rw [he]; exact hz
    have hc := hs.edge hw (hx r).1.distances hg
    rw [inv_one,mul_one,mul_one,show q⁻¹ = s⁻¹*(r*t⁻¹) by
      unfold q
      rw [mul_inv_rev,mul_inv_rev,inv_inv]
      ac_rfl,← two_mul] at hc
    exact ⟨⟨g,hc.mem (by linarith [p.pos])⟩,r*t⁻¹,⟨(r,t),⟨hr,ht⟩,rfl⟩,hc⟩
  choose g e he hc using ht
  have hf : E.Finite := (F.finite_toSet.prod F.finite_toSet).image _
  exact ⟨g,e,hf.subset (range_subset_iff.mpr he),hc⟩

end Book

end Kind
end Pythagorean.Codes

