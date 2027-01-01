import Pythagorean.FramePins

/-!
# Converting two visits into an approximate time translation
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


def AtTime (f : I → V) (t : D) (α : ℝ) :=
  ∀ c, dist (f (p.key c)) (b.U t (b.v (p.key c))) < α

theorem at_one (f : I → V) :
    p.AtTime f 1 α ↔ ∀ c, dist (f (p.key c)) (b.v (p.key c)) < α := by
  simp [AtTime]

variable {p} {f z : I → V}

theorem AtTime.edge (hf : p.AtTime f s α) (hz : p.AtTime z t β)
    (hd : b.Fits f) {q : D} (he : ∀ i, b.U q (f (g.val i)) = z i) :
    p.Close g (q⁻¹ * t * s⁻¹) (β + α) := by
  intro c
  let i := p.key c
  rw [← hd.dist_time,← (b.U q).dist_eq,he,← b.mul_time,
    ← mul_assoc,mul_inv_cancel_left]
  refine (dist_triangle _ (b.U t (b.v i)) _).trans_lt (add_lt_add (hz c) ?_)
  rw [b.mul_time,(b.U t).dist_eq,← b.shift_distance,dist_comm]
  exact hf c

theorem AtTime.adjust (hf : p.AtTime f 1 p.ε) (hd : b.Fits f)
    (hg : p.Close g (s⁻¹ * t) (2*p.ε)) :
    p.AtTime (fun i => b.U s (f (g.val i))) t (3*p.ε) := by
  intro c
  rw [b.shift_distance,← b.mul_time,show 3*p.ε = 2*p.ε + p.ε by ring]
  refine (dist_triangle _ (b.U (s⁻¹*t) (f (p.key c))) _).trans_lt (add_lt_add ?_ ?_)
  · rw [hd.dist_time]
    exact hg c
  rw [IsometryEquiv.dist_eq]
  exact (p.at_one _).mp hf c

end Pins
end Pattern
end Pythagorean.Frames

