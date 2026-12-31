import Pythagorean.CollisionLimit
import Pythagorean.PrimeDual

/-!
# A countable exceptional set suffices for diffuseness at the second ratio
-/

noncomputable section

namespace Pythagorean.Recovery

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

theorem RigidSecond.diffuse (h : RigidSecond u P) : SecondDiffuse u P := by
  intro G _ _ η hη hg a
  obtain ⟨p,hp,hu⟩ := hg.prime_dual
  have : Fact p.Prime := ⟨hp⟩
  apply collision_rare (H := Cyclic p)
  intro n
  obtain ⟨χ,hχ⟩ := choose_differences η hη hu (h p hp) n
  refine ⟨fun s i => χ i (η (legTwo s) / a),?_,?_⟩
  · intro s hs
    exact ⟨1,fun i => by dsimp only; rw [show η (legTwo s) = a from hs,div_self',map_one]⟩
  · intro i j he
    exact difference_test η a (χ i) (χ j) (Classical.byContradiction (hχ i j he))

end Pythagorean.Recovery
