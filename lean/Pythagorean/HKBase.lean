import Pythagorean.HKParseval
import Pythagorean.HKHierarchy

/-!
# Ordinary Fourier analysis supplies the first rank-one inverse theorem
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

open Fejer

def tone (a : S.Vec) : S.Ph := fun i t => ZMod.toCircle (a i * t)

theorem tone_char (a : S.Vec) : Character 0 (tone a) := by
  intro t
  have he : delta t (tone a) = fun i _ => ZMod.toCircle (a i * t i) := by
    funext i x
    rw [delta,tone,tone,mul_add,AddChar.map_add_eq_mul,mul_div_cancel_left]
  rw [he]
  exact Lower.constant _

theorem base_frequency {f : S.Arr} (hf : Disk f) (hn : ¬Null 1 f) :
    ∃ a : S.Vec, ¬ Silent (f * val (tone a)) := by
  choose a ha using fun i => large_frequency (hf i)
  refine ⟨a,fun h => hn ?_⟩
  have ht := null_iff.mpr h
  exact squeeze_zero (fun i => moment_nn _ _) ha ht

theorem base : Detect S 0 := by
  intro f hf hn
  obtain ⟨a,ha⟩ := base_frequency hf hn
  exact ⟨_,tone_char a,ha⟩

theorem Inverse.factors (hi : Inverse) (S : Scale) (n : ℕ) : Algebra S n ∧ Detect S n :=
  tower hi base n

end Pythagorean.Cube.Scale
