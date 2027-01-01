import Pythagorean.SatingBase

/-!
# An upper bound for every extension tower

Close the initial join of the bases only after passing to the
inverse limit. Preservation applies to each old coordinate separately.
-/

noncomputable section

namespace Pythagorean.Sating.Chain

open Filter MeasureTheory Set Joint Relative Successive

variable {c : Chain} {μ : Measure c.Path} [IsProbabilityMeasure μ]
  (h : c.Valid μ) (hs : Cube.Structure)

def Valid.limit : System where
  X := c.Path
  U := Family.above h.action secondFamily c.base
  μ := μ
  T := h.action
  closed := Family.over_closed c.base_le h.action secondFamily
  ergodic := h.ergodic hs

def Valid.projection (i : ℕ) : Factor (c.A i) (h.limit hs) where
  π := c.atStage i
  mp := h.mp i
  eqv _ _ := rfl
  base := (c.stage_base i).mono Family.le_over le_rfl
  law := (h.preserves i).enlarge (c.A i).closed (second_scalar hs.scalar_cancellation)
    (h.mp i) (fun _ => Eventually.of_forall fun _ => rfl) c.base_le h.base_invariant

theorem Valid.triple_link (P : Ultrafilter Five) (i : ℕ) :
    tripleMap (h.projection hs i).π =ᵐ[((h.limit hs).triple P).law]
      tripleMap (c.f i).π ∘ tripleMap (h.projection hs (i+1)).π := by
  let J := (h.limit hs).triple P
  have he : (h.projection hs i).π =ᵐ[(h.limit hs).μ]
      (c.f i).π ∘ (h.projection hs (i+1)).π := h.link i
  filter_upwards [J.fst.quasiMeasurePreserving.ae he,J.snd.quasiMeasurePreserving.ae he,
    J.thd.quasiMeasurePreserving.ae he] with t h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

end Pythagorean.Sating.Chain

