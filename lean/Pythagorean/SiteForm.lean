import Pythagorean.FaceCoordinates
import Pythagorean.TotalVariable
import Pythagorean.GridShifts

/-!
# Integral linear shifts on the common preimage

For D = e*g the simultaneous shift of the sum variable is integral,
including the correction term for the extra shift of the last entry.
-/

noncomputable section

namespace Pythagorean.Faces.Site

open Finset Function Filter

variable {d s r : ℕ}

def moveBy (v : GridIndex d) (y : Tuple (ExtraVars d r)) (i : Fin d) :=
  ∑ k, v i k * y (.inr (i,k))

def motion (D g : ℤ) (v u : GridIndex d) (i : Fin d) (j : Fin r)
    (y : Tuple (ExtraVars d r)) : Tuple (Core d s)
  | .inl none => y (.inl j) + g * ((∑ k, moveBy v y k) + moveBy u y i)
  | .inl (some k) => D * moveBy v y k
  | .inr _ => 0

theorem moveBy_add (v : GridIndex d) (x y : Tuple (ExtraVars d r)) (i : Fin d) :
    moveBy v (x+y) i = moveBy v x i + moveBy v y i := by
  simp only [moveBy,Pi.add_apply,mul_add,sum_add_distrib]

theorem motion_add (D g : ℤ) (v u : GridIndex d) (i : Fin d) (j : Fin r)
    (x y : Tuple (ExtraVars d r)) :
    motion (s := s) D g v u i j (x+y) = motion D g v u i j x + motion D g v u i j y := by
  funext k
  rcases k with (_|k)|k <;>
    simp only [motion,Pi.add_apply,moveBy_add,sum_add_distrib,mul_add] <;> abel

def linearStep (s : ℕ) (D g : ℤ) (v u : GridIndex d) (i : Fin d) (j : Fin r) :
    Tuple (ExtraVars d r) →+ Tuple (Core d s) where
  toFun := motion D g v u i j
  map_zero' := by
    funext k
    rcases k with (_|k)|k <;> simp [motion,moveBy]
  map_add' := motion_add D g v u i j

variable (D e g : ℤ) (v u : GridIndex d) (i : Fin d) (j : Fin r) (x : Sample (Site d s r))

theorem project_step :
    column (shiftRow (linearStep s D g v u i j) x).2 = center x.2 + travel D v x.2 := rfl

theorem time_step :
    e * (shiftRow (linearStep s (e*g) g v u i j) x).2 (sumPlace d s) -
      (∑ k, (center x.2 + travel (e*g) v x.2) k) =
      last e x.2 j + travel (e*g) u x.2 i := by
  let y := x.2 ∘ Sum.inr
  change e * (time x.2 + (step x.2 j + g * ((∑ k, moveBy v y k) + moveBy u y i))) -
    (∑ k, (center x.2 + travel (e*g) v x.2) k) = _
  have hv (k) : travel (e*g) v x.2 k = (e*g) * moveBy v y k := rfl
  have hu : travel (e*g) u x.2 i = (e*g) * moveBy u y i := rfl
  simp only [Pi.add_apply,sum_add_distrib,last,hv,hu,← mul_sum]
  ring

theorem shift_identity (hD : D = e*g) :
    baseProbe e (shiftRow (linearStep s D g v u i j) x) =
    testPoint (fixed e) (shifts D v) (shifts D u) i j x := by
  subst D
  rw [baseProbe,project_step,time_step]
  have ha : (fun a b => (shiftRow (linearStep s (e*g) g v u i j) x).2 (.inr (a,b))) =
      (fun a b => x.2 (.inl (.inr (a,b)))) := by
    funext a b
    exact add_zero _
  rw [ha]
  rfl

end Pythagorean.Faces.Site

