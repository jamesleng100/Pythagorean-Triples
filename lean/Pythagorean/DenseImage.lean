import Pythagorean.FreezeCube
import Pythagorean.FaceBounds

/-!
# Relabelling a dense set and discarding a bounded number of coordinates

It suffices to bound the extra information which recovers a point
from its image. The inverse need only have the required behavior
on the image of the original set.
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Function Set

variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    {C D L : ℕ} {A : Set (Sample I)} {B : Set (Sample J)}

def relabelSample (f : Tuple I → Tuple J) : Sample I → Sample J :=
  fun x => (x.1,f x.2)

theorem large_image (ha : ¬ Thin C A) (σ : Tuple I → Tuple J) (b : Tuple I → Tuple R)
    (hσ : ∀ N x, x ∈ cube I C N → σ x ∈ cube J L N)
    (hb : ∀ N x, x ∈ cube I C N → b x ∈ cube R D N)
    (hi : ∀ x y, b x = b y → σ x = σ y → x = y)
    (hd : Fintype.card I = Fintype.card R + Fintype.card J)
    (hm : MapsTo (relabelSample σ) A B) :
    ¬ Thin L B := by
  let f : Tuple I → Tuple R × Tuple J := fun x => (b x,σ x)
  have hf : Injective f := fun x y h => hi x y (congrArg Prod.fst h) (congrArg Prod.snd h)
  have he : ∀ N x, x ∈ cube I C N → (N,x) ∈ A →
      ∃ t ∈ cube R D N, ∃ y ∈ cube J L N, invFun f (t,y) = x ∧ (N,y) ∈ B :=
    fun n x hx he' => ⟨b x,hb n x hx,σ x,hσ n x hx,leftInverse_invFun hf x,hm he'⟩
  obtain ⟨_,h⟩ := freeze_to ha (fun _ => B) (fun t y => invFun f (t,y)) he hd
  exact h

theorem large_under (ha : ¬ Thin C A) (σ : Tuple I → Tuple J)
    (hσ : ∀ j, Grows (fun N x => x ∈ cube I C N) (fun x => σ x j))
    (hi : Injective σ) (hd : Fintype.card I = Fintype.card J)
    (hm : MapsTo (relabelSample σ) A B) :
    ∃ L, ¬ Thin L B := by
  obtain ⟨L,hL⟩ := Grows.cube_bound hσ
  refine ⟨L,large_image (D := 0) ha σ (fun _ => (0 : Tuple Empty)) hL
    (fun _ _ _ => mem_cube.mpr (fun i => i.elim)) (fun _ _ _ => @hi _ _) ?_ hm⟩
  simp [hd]

theorem large_lift (ha : ¬ Thin C A) (σ : Tuple I → Tuple J)
    (hσ : ∀ N x, x ∈ cube I C N → σ x ∈ cube J L N)
    (hi : Injective σ) (hd : Fintype.card I = Fintype.card J)
    (hm : MapsTo (relabelSample σ) A B) :
    ¬ Thin L B :=
  large_image (D := 0) ha σ (fun _ => (0 : Tuple Empty)) hσ
    (fun _ _ _ => mem_cube.mpr (fun i => i.elim)) (fun _ _ _ => @hi _ _) (by simp [hd]) hm

end Pythagorean.Faces

