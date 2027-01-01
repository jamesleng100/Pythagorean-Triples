import Pythagorean.FrameWords
import Pythagorean.FrameCocycle
import Pythagorean.FrameOrbit

/-!
# The time law on every word up to a constant on the fibre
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

open Lines Pattern

variable {d} {p : b.Pins}

namespace Lift

variable (l : d.Lift p)

theorem carries (q : D) : ∀ᵐ x ∂A.μ,
    Carries (state A x) (A.T.T q) (linesOf A (d.f x) ∘ (l.h q x).val.val)
      (linesOf A (d.f (A.T.T q x))) := by
  filter_upwards [d.charts,d.advances q,l.moves q] with x hx ht hm i
  have h := (ht.moves _ (hx.into ((l.h q x).val.val i))).2
  rw [hm] at h
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.mono fun y hy => div_eq_iff_eq_mul.mp hy⟩

variable [Countable I]

theorem word_pull (q : D) : ∀ᵐ x ∂A.μ, ∀ w : p.W, ∃ c : Circle, ∀ᵐ y ∂state A x,
    d.read (p.embed w) (A.T.T q y) = c * d.read (p.embed (p.reindex (l.h q x) w)) y := by
  filter_upwards [l.carries q,d.advances q,d.read_state,
    (A.T.preserves q).quasiMeasurePreserving.ae d.read_state] with x hx ht hv hu w
  obtain ⟨c,hc⟩ := hx.word_move (p.embed w)
  refine ⟨c,?_⟩
  filter_upwards [hc,hv,ht.state_map.quasiMeasurePreserving.ae hu] with y hy ha hb
  rw [read,hb,read,ha]
  have he : p.embed (p.reindex (l.h q x) w) =
      FreeAbelianGroup.map (l.h q x).val.val (p.embed w) := by
    unfold Pins.embed Pins.reindex
    rw [← AddMonoidHom.comp_apply,← FreeAbelianGroup.map_comp,← AddMonoidHom.comp_apply,
      ← FreeAbelianGroup.map_comp]
    rfl
  rw [he,word_map _ (l.h q x).val.val (p.embed w)]
  exact hy

theorem phase_pull (q : D) : ∀ᵐ x ∂A.μ, ∀ z : p.Z, ∃ c : Circle, ∀ᵐ y ∂state A x,
    d.phase p z (A.T.T q y) = c * d.phase p (p.R (l.h q x) z) y := by
  filter_upwards [l.word_pull q,d.flat_on] with x hx ht z
  let g := l.h q x
  let w := p.reindex g (p.rep z)
  have he : p.factor w = p.factor (p.rep (p.R g z)) := by
    unfold w
    rw [p.rep_eq,← p.R_apply,p.rep_eq]
  have hr := (p.factor_iff _ _).mp he
  obtain ⟨c,hc⟩ := hx (p.rep z)
  obtain ⟨a,ha⟩ := (ht _).mpr hr
  refine ⟨c*a,?_⟩
  filter_upwards [hc,ha] with y hy hv
  unfold read at hv
  rw [map_sub,word_sub,Pi.div_apply] at hv
  have hh : d.read (p.embed w) y = a * d.phase p (p.R g z) y := div_eq_iff_eq_mul.mp hv
  change d.read (p.embed (p.rep z)) (A.T.T q y) = c*a*d.phase p (p.R g z) y
  rw [hy,mul_assoc]
  exact congrArg (c * ·) hh

end Lift

end Book

end Kind
end Pythagorean.Codes

