import Pythagorean.PhaseLaw
import Pythagorean.ArithRelation

/-!
# Multiplying three transported lines on the actual graphs
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {Y A H G : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup G] [b : MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} {T : Action μ} {R : H →* AddAut A} {h : D → Y → H}
  {F : A → Y → G}

def graphWord (T : Action μ) (F : A → Y → G) (x z t : A) (p : Param) (y : Y) : G :=
  F x (T.T (legOne p) y) * F z (T.T (legTwo p) y) * F t y

def graphLabel (R : H →* AddAut A) (h : D → Y → H) (x z t : A) (p : Param) (y : Y) : A :=
  R (h (legOne p) y) x + R (h (legTwo p) y) z + t

theorem LineLaw.graph (l : LineLaw T R h F U) (x z t : A) (p : Param) :
    Measurable[U,a] (graphLabel R h x z t p) ∧
    ∃ c : Y → G, Measurable[U,b] c ∧
      ∀ᵐ y ∂μ, graphWord T F x z t p y = c y * F (graphLabel R h x z t p y) y := by
  let j := fun y => R (h (legOne p) y) x
  let k := fun y => R (h (legTwo p) y) z
  let c := fun y => (l.twist (legOne p) x y * l.twist (legTwo p) z y) *
    ((l.prod (j y) (k y) y * l.prod (j y+k y) t y)⁻¹)
  have hj : Measurable[U,a] j := l.label_meas _ _
  have hk : Measurable[U,a] k := l.label_meas _ _
  have hsum : Measurable[U,a] (fun y => j y + k y) :=
    (measurable_of_countable (fun e : A × A => e.1 + e.2)).comp (hj.prodMk hk)
  refine ⟨(measurable_of_countable (fun e : A => e+t)).comp hsum,c,?_,?_⟩
  · have hp := l.prod_meas
    have ht := l.twist_meas
    let prod := l.prod
    let _ : MeasurableSpace Y := U
    have h₁ : Measurable (fun y => prod (j y) (k y) y) :=
      measurable_lookup (f := fun e : A × A => prod e.1 e.2)
        (hj.prodMk hk) (fun _ => hp _ _)
    have h₂ : Measurable (fun y => prod (j y+k y) t y) :=
      measurable_lookup (f := fun e => prod e t) hsum (fun _ => hp _ _)
    exact ((ht _ _).mul (ht _ _)).mul (h₁.mul h₂).inv
  · filter_upwards [l.pull (legOne p),l.pull (legTwo p),l.add] with y h₁ h₂ ha
    rw [graphWord,h₁,h₂]
    change (l.twist _ _ y * F (j y) y) * (l.twist _ _ y * F (k y) y) * F t y =
      c y * F (j y + k y + t) y
    rw [ha,ha]
    have aux (a b u v w r s : G) :
        (a*u)*(b*v)*w = (a*b)*(r*s)⁻¹ * (s * (r * (u*v) * w)) := by
      rw [show s * (r * (u*v) * w) = (r*s) * (u*v*w) by ac_rfl,
        mul_assoc (a*b),inv_mul_cancel_left]
      ac_rfl
    exact aux _ _ _ _ _ _ _

end Pythagorean.Labels
