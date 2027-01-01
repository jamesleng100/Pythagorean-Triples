import Pythagorean.PrimeWavePlane

/-!
# Pulling back a prime-field average to a prime power

The reduction homomorphism is onto. Its section as a map of sets is
enough for the averaging identity.
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Gaussian Pythagorean.Cube Residues Sieve Concentration Finset
open scoped Classical

variable {M p H : ℕ} [NeZero M] {a b : Lattice} {L : Eight → Lattice}

theorem cast_mean [NeZero p] (hd : p ∣ M) (f : ZMod p → ℂ) :
    cmean (fun x => f (ZMod.castHom hd (ZMod p) x)) = cmean f := by
  let r := ZMod.castHom hd (ZMod p)
  let w := fun t : ZMod p => (t.val : ZMod M)
  have hw (t : ZMod p) : r (w t) = t := by
    unfold w
    rw [map_natCast,ZMod.natCast_zmod_val]
  have he (x : ZMod M) : cmean (fun t => f (r (x+w t))) = cmean f := by
    simp only [map_add,hw]
    simpa only [add_comm (r x)] using translate f (r x)
  have ht (t : ZMod p) : cmean (fun x => f (r (x+w t))) = cmean (fun x => f (r x)) :=
    translate (fun x => f (r x)) (w t)
  have h := exchange (fun x t => f (r (x+w t)))
  simp only [he,ht,Sieve.mean_const] at h
  exact h.symm

theorem cast_joint [NeZero p] (hd : p ∣ M) (L : Eight → Lattice)
    (w : Eight → ZMod p → ℂ) :
    cmean (weightAt L (fun i x => w i (ZMod.castHom hd (ZMod p) x))) =
      cmean (weightAt L w) := by
  let r := ZMod.castHom hd (ZMod p)
  have he : weightAt L (fun i x => w i (r x)) =
      fun x : Plane M => weightAt L w (r x.1,r x.2) := by
    funext x
    refine prod_congr rfl fun i _ => congrArg (w i) ?_
    change r ((↑(L i).1:ZMod M)*x.1 + ↑(L i).2*x.2) =
      (↑(L i).1:ZMod p)*r x.1 + ↑(L i).2*r x.2
    rw [map_add,map_mul,map_mul,map_intCast,map_intCast]
  rw [he,mean_prod,mean_prod]
  have ht (x : ZMod M) :
      cmean (fun y : ZMod M => weightAt L w (r x,r y)) =
        cmean (fun y : ZMod p => weightAt L w (r x,y)) :=
    cast_mean hd (fun y => weightAt L w (r x,y))
  simp only [ht]
  exact cast_mean hd (fun x => cmean fun y => weightAt L w (x,y))

theorem single_real (h : IsUnit (det a b : ZMod M)) (f : ZMod M → ℝ) :
    avg (fun x => f (project M a x)) = avg f := by
  have he := congrArg Complex.re (single_mean h (fun x => (f x:ℂ)))
  simpa only [re_mean,Complex.ofReal_re] using he

theorem line_real [NeZero (p^H)] (hL : Separate L) (hp : p.Prime) (hl : cap L < p)
    (i : Eight) (f : ZMod (p^H) → ℝ) :
    avg (fun x => f (project (p^H) (L i) x)) = avg f := by
  have hi : i ≠ (i.1,!i.2) := by
    intro he
    have ha := congrArg Prod.snd he
    cases hi : i.2 <;> simp [hi] at ha
  exact single_real (unit_det hp (hL _ _ hi) ((det_cap L _ _).trans_lt hl) H) f

end Pythagorean.PrimeWave

