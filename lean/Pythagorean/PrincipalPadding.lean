import Pythagorean.PrincipalProfile

/-!
# Repeating residue tests to obtain any larger list size
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian

variable {L : Eight → Lattice} {N k B C m : ℕ} {T : Scheme} {δ η κ : ℝ}

def Profile.reindex (P : Profile L N T k B C δ η κ) (f : Fin m → Fin C)
    (hf : Function.Surjective f) : Profile L N T k B m δ η κ where
  residual := P.residual
  shift r := P.shift (f r)
  joint r := P.joint (f r)
  few := P.few
  near r := P.near (f r)
  combine A u hu h := P.combine A u hu fun i => by
    obtain ⟨j,rfl⟩ := hf i
    exact h j

theorem Profile.pad (P : Profile L N T k B C δ η κ) (hp : 0 < C) (hm : C ≤ m) :
    Nonempty (Profile L N T k B m δ η κ) := by
  let f : Fin m → Fin C := fun i => ⟨min i.val (C-1),by omega⟩
  refine ⟨P.reindex f (fun j => ⟨⟨j.val,by omega⟩,?_⟩)⟩
  apply Fin.ext
  exact min_eq_left (by show j.val ≤ C-1; omega)

end Pythagorean.Principal

