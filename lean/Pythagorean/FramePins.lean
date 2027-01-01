import Pythagorean.FrameGaps

/-!
# Two test labels and permutations approximating a common time
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}


structure Pins (b : Pattern I V) where
  key : Bool → I
  ε : ℝ
  pos : 0 < ε
  gap : ∀ c, b.Gap (key c) (100 * ε)

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}

def Close (g : b.symmetries) (t : D) (α : ℝ) : Prop :=
  ∀ c, dist (b.v (g.val (p.key c))) (b.U t (b.v (p.key c))) < α

def good : Set b.symmetries := {g | ∃ t, p.Close g t (6 * p.ε)}

def agree (g h : b.symmetries) : Prop := ∀ c, b.v (g.val (p.key c)) = b.v (h.val (p.key c))

variable {p}

theorem Close.mul (hg : p.Close g s α) (hh : p.Close h t β) :
    p.Close (g*h) (s*t) (α+β) := by
  intro c
  let i := p.key c
  change dist (b.v (g.val (h.val i))) (b.U (s*t) (b.v i)) < _
  rw [mul_comm s t,b.mul_time]
  refine lt_of_le_of_lt (dist_triangle _ (b.U t (b.v (g.val i))) _) ?_
  rw [(b.U t).dist_eq,add_comm]
  exact add_lt_add (hg c) (((g.property.1.dist_time (h.val i) i t)).trans_lt (hh c))

theorem Close.inv (hg : p.Close g s α) : p.Close g⁻¹ s⁻¹ α := by
  intro c
  have he := g.property.1.dist_time (g.val⁻¹ (p.key c)) (p.key c) s⁻¹
  have hg' : g.val (g.val⁻¹ (p.key c)) = p.key c := g.val.apply_symm_apply _
  simp only [Function.comp_apply,hg'] at he
  change dist (b.v (g.val⁻¹ (p.key c))) (b.U s⁻¹ (b.v (p.key c))) < _
  rw [← he,← b.shift_distance,dist_comm]
  exact hg c

theorem Close.agree (hg : p.Close g s α) (hh : p.Close h s β) (hε : α + β ≤ 100 * p.ε) :
    p.agree g h := by
  intro c
  apply (p.gap c).move g
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (hg c) (hh c)).trans_le hε)

theorem commute (hg : g ∈ p.good) (hh : h ∈ p.good) : p.agree (g*h) (h*g) := by
  obtain ⟨s,hs⟩ := hg
  obtain ⟨t,ht⟩ := hh
  have hv := ht.mul hs
  rw [mul_comm t s] at hv
  exact (hs.mul ht).agree hv (by linarith [p.pos])

theorem good_inv (hg : g ∈ p.good) : g⁻¹ ∈ p.good := by
  obtain ⟨s,hs⟩ := hg
  exact ⟨_,hs.inv⟩

end Pins
end Pattern
end Pythagorean.Frames

