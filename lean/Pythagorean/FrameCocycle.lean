import Pythagorean.FrameChoice
import Pythagorean.FrameAdjust

/-!
# The measurable pullback cocycle and its bounded deviation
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

open Pattern

variable (p : Pins b)

structure Lift where
  h : D → A.X → p.L
  meas : ∀ q i j, MeasurableSet[A.U] {x | (h q x).val.val i = j}
  moves : ∀ q, ∀ᵐ x ∂A.μ, ∀ i, k.advance q x (d.f x ((h q x).val.val i)) = d.f (A.T.T q x) i

def moved (q : D) (x : A.X) (i : I) := k.advance q x (d.f x i)

theorem moved_injective (q : D) : ∀ᵐ x ∂A.μ, Function.Injective (d.moved q x) := by
  filter_upwards [d.good,d.good_times] with x hx ht
  exact (hx.1.advance (hx.2.2 q) ((ht q).2.2 _) hx.2.1).inj

variable {d p} {a : p.Approximation}

theorem lift [Countable I] (ha : d.Adjusted p a) : Nonempty (d.Lift p) := by
  have he (q : D) : ∃ g : A.X → p.L, (∀ i j, MeasurableSet[A.U] {x | (g x).val.val i = j}) ∧
      ∀ᵐ x ∂A.μ, ∀ i, d.moved q x ((g x).val.val i) = d.f (A.T.T q x) i := by
    refine choose_permutations (μ := A.μ) (f := d.moved q) (z := d.f ∘ A.T.T q)
      A.closed.1 (fun u : p.L => ⇑u.val.val) ?_ ?_ ?_
    · intro i
      letI : MeasurableSpace A.X := A.U
      exact k.advance_meas q measurable_id (d.meas i)
    · intro i
      exact (d.meas i).comp (show Measurable[A.U,A.U] (A.T.T q) from A.closed.2.1 q)
    filter_upwards [d.moved_injective q,adjusted_edge ha q] with x hx hu
    obtain ⟨g,hg,_⟩ := hu
    exact ⟨hx,g,hg⟩
  choose g hg hm using he
  exact ⟨g,hg,hm⟩

namespace Lift

variable (l : d.Lift p)

theorem mul (q r : D) :
    ∀ᵐ x ∂A.μ, l.h (q*r) x = l.h r x * l.h q (A.T.T r x) := by
  filter_upwards [d.good,d.good_times,d.moved_injective (q*r),l.moves (q*r),l.moves r,
    (A.T.preserves r).quasiMeasurePreserving.ae (l.moves q)] with x hx ht hi hq hr hs
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  let j := (l.h q (A.T.T r x)).val.val i
  apply hi
  change k.advance (q*r) x (d.f x ((l.h (q*r) x).val.val i)) =
    k.advance (q*r) x (d.f x ((l.h r x).val.val j))
  rw [hq,← (hx.2.2 r).comp ((ht r).2.2 q) (hx.2.2 _) (hx.1.into _),hr,A.T.mul]
  exact (hs i).symm

theorem one : ∀ᵐ x ∂A.μ, l.h 1 x = 1 := by
  filter_upwards [l.mul 1 1] with x hx
  rw [one_mul,A.T.one] at hx
  exact mul_left_cancel (a := l.h 1 x) (hx.symm.trans (mul_one _).symm)

theorem near (ha : d.Adjusted p a) :
    ∃ F : Finset p.L, ∀ q, ∀ᵐ x ∂A.μ, Labels.Near p.proj a.γ F q (l.h q x) := by
  obtain ⟨F,hF⟩ := a.bound
  refine ⟨F,fun q => ?_⟩
  filter_upwards [d.moved_injective q,l.moves q,adjusted_edge ha q] with x hi hx he
  obtain ⟨g,hg,u,hu,v,hv,hc⟩ := he
  have hh : l.h q x = g :=
    Subtype.ext (Subtype.ext (Equiv.ext fun i => hi ((hx i).trans (hg i).symm)))
  rw [hh]
  exact hF q u v hu hv g hc

end Lift

end Book

end Kind
end Pythagorean.Codes

