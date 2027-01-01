import Pythagorean.FHStructure
import Pythagorean.FejerInput

/-!
# From the additive inverse hypothesis to Pythagorean partition regularity
-/

noncomputable section

namespace Pythagorean

open Filter Pythagorean.Cube

namespace Cube.FH

theorem fejer_of_inverse (hi : Scale.Inverse) : Fejer.Uniform := by
  intro B d hd ε he
  obtain ⟨P,_,hg⟩ := Plan.first.stronger hi d he
  refine ⟨P.Q,P.W,P.period,P.pos,?_⟩
  filter_upwards [eventually_ge_atTop (2*P.W)] with N hN M hM hnm _ χ
  have h := hg M (hN.trans hnm.le) N hnm.le _ (phase χ)
  rw [Small,cut_eq hnm] at h
  exact h

theorem structure_of_inverse (hi : Scale.Inverse) : Structure :=
  Fejer.structure_of_uniform (fejer_of_inverse hi)

end Cube.FH

theorem partitionRegular_of_inverse (hi : Cube.Scale.Inverse) : PartitionRegular :=
  partitionRegular_of_structure (Cube.FH.structure_of_inverse hi)

theorem positiveForm_of_inverse (hi : Cube.Scale.Inverse) : PositiveForm :=
  positiveForm_of_structure (Cube.FH.structure_of_inverse hi)

end Pythagorean
