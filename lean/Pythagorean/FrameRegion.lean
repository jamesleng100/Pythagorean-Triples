import Pythagorean.FrameInclude
import Pythagorean.FrameAdjust

/-!
# A countable cover with simultaneous retention of any two members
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

variable {d}

namespace Based

variable (h : d.Based)

def δ (i : I) := (gaps h.sparse i).choose

theorem pos (i : I) : 0 < h.δ i := (gaps h.sparse i).choose_spec.1

theorem gap (i : I) : b.Gap i (h.δ i) := (gaps h.sparse i).choose_spec.2

def key (j : I × D) := (h.move j.2).val j.1

def region (j : I × D) :=
  {x | dist (d.v x j.1) (b.U j.2 (b.v (h.key j))) < h.δ j.1/8}

theorem region_meas (j : I × D) : MeasurableSet[A.U] (h.region j) :=
  d.dist_meas _ _ _

theorem cover_all : ∀ᵐ x ∂A.μ, ∀ i, ∃ q, x ∈ h.region (i,q) := by
  filter_upwards [h.cover] with x hx i
  exact hx i (h.δ i/8) (div_pos (h.pos i) (by norm_num))

variable (j : Bool → I × D)

def radius := min (h.δ (j false).1) (h.δ (j true).1) / 100

theorem radius_pos : 0 < h.radius j :=
  div_pos (lt_min (h.pos _) (h.pos _)) (by norm_num)

theorem radius_le (c : Bool) : 100 * h.radius j ≤ h.δ (j c).1 := by
  unfold radius
  rw [mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0)]
  cases c
  · exact min_le_left _ _
  exact min_le_right _ _

def pins : Pins b where
  key := fun c => h.key (j c)
  ε := h.radius j
  pos := h.radius_pos j
  gap := fun c l hl => (h.gap (j c).1).move (h.move (j c).2) l (hl.trans_le (h.radius_le j c))

theorem retained {e : k.Book ψ b} {a : (h.pins j).Approximation} (ha : e.Adjusted (h.pins j) a) :
    ∀ᵐ x ∂A.μ, ∀ c, x ∈ h.region (j c) →
       ∃ i : (h.pins j).selected, e.f x i.val = d.f x (j c).1 := by
  filter_upwards [ha,d.charts,e.charts] with x hx hd he c hc
  obtain ⟨u,_,hu⟩ := hx
  obtain ⟨g,hg⟩ := he.permute hd
  let i := g.val (j c).1
  have hv : e.v x i = d.v x (j c).1 := congrArg (fun t => ψ (⟨x⟩,t)) (hg (j c).1)
  have hi : i ∈ (h.pins j).selected := by
    refine (h.pins j).included_at (f := e.v x) (s := (j c).2) he.distances
      ((h.gap _).move g) (h.radius_le j c) hu c ?_
    rw [hv]
    exact hc
  exact ⟨⟨i,hi⟩,hg _⟩

end Based

end Book

end Kind
end Pythagorean.Codes

