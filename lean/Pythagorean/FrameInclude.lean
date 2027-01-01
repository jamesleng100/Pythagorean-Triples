import Pythagorean.FrameSelected
import Pythagorean.FrameSite

/-!
# Small neighborhoods of both chosen labels are retained after the change of frames
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


theorem included_at {f : I → V} {i : I} {δ : ℝ}
    (hf : b.Fits f) (hi : b.Gap i δ) (hδ : 100*p.ε ≤ δ)
    (ha : p.AtTime f t (3*p.ε)) (c : Bool)
    (hn : dist (f i) (b.U s (b.v (p.key c))) < δ/8) :
    i ∈ p.selected := by
  apply p.included (s := s*t⁻¹) (α := δ/8+3*p.ε) hi (by linarith [p.pos]) c
  rw [← hf.dist_time]
  refine (dist_triangle _ (b.U s (b.v (p.key c))) _).trans_lt (add_lt_add hn ?_)
  rw [b.mul_time,(b.U s).dist_eq,← b.shift_distance,dist_comm]
  exact ha c

end Pins
end Pattern
end Pythagorean.Frames

