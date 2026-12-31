import Pythagorean.PrincipalBoxes

/-!
# Two controlled events at the first loss of a heavy prefix

For a single step fix the preceding prefixes and use affineness.
For a longer interval fix the final prefixes in the other slots
and use uniqueness of the omitted prefix.
-/

noncomputable section

namespace Pythagorean.Principal.Tree

open Set
open scoped Classical

variable {I G : Type} [CommGroup G] {μ : Mass (I → G)} {η : ℝ}
    (T : Tree I G) (i : I) (k : ℕ)

def other (j : I) := if j = i then (⊤ : Subgroup G) else T.prefixAt k j

theorem other_iff (x u : I → G) :
    boxAt (T.other i k) x u ↔ ∀ j, j ≠ i → Same (T.prefixAt k j) (x j) (u j) := by
  refine ⟨fun h j hj => by simpa [other,hj] using h j,fun h j => ?_⟩
  by_cases he : j = i
  · rw [other,if_pos he]
    exact same_top _ _
  rw [other,if_neg he]
  exact h j he

theorem heavy_except (hm : μ univ = 1) (he : η ≤ 1) (x : I → G) :
    allHeavy μ η (T.other i k) x ↔ ∀ j, j ≠ i → Heavy μ η j (T.prefixAt k j) x := by
  refine ⟨fun h j hj => by simpa [other,hj] using h j,fun h j => ?_⟩
  by_cases hh : j = i
  · rw [other,if_pos hh]
    exact heavy_top hm he j x
  rw [other,if_neg hh]
  exact h j hh

theorem fixed_coset (u : I → G) :
    Cosetal {x | x ∈ T.pass k ∧ boxAt (T.other i k) x u} := by
  rintro x ⟨hx,hu⟩ y ⟨hy,hv⟩ z ⟨hz,hw⟩
  have hxy : T.agrees k x y := by
    have ho (j) (hj : j ≠ i) := ((T.other_iff i k x u).mp hu j hj).trans
      ((T.other_iff i k y u).mp hv j hj).symm
    intro j
    by_cases h : j = i
    · subst j
      exact T.forced k x y hx hy i ho
    exact ho j h
  have hs (j : I) : Same (T.prefixAt k j) ((x / y * z) j) (z j) := by
    change x j / y j * z j / z j ∈ _
    rw [mul_div_cancel_right]
    exact hxy j
  refine ⟨T.stable _ z _ hz (fun j => (hs j).symm),(T.other_iff i k _ _).mpr ?_⟩
  exact fun j hj => (hs j).trans ((T.other_iff i k _ _).mp hw j hj)

def jumpAt (μ : Mass (I → G)) (η : ℝ) (x : I → G) :=
  (x ∈ T.pass (k+1) ∧ allHeavy μ η (T.prefixAt k) x) ∧ Light μ η i (T.prefixAt (k+1) i) x

def singleAt (μ : Mass (I → G)) (η : ℝ) (x : I → G) :=
  (x ∈ T.pass k ∧ allHeavy μ η (T.other i k) x) ∧ Light μ η i (T.prefixAt k i) x

variable [Fintype I]

def stageCost (I : Type) [Fintype I] (η : ℝ) := (heavyCost η + 1) * boxesCost I η

theorem jump_control (hm : μ univ = 1) (he : 0 < η) :
    Control (stageCost I η) {x | T.jumpAt i k μ η x} :=
  (control_on_boxes hm he (T.prefixAt k) (E := T.pass (k+1)) (T.affine_cell k)).inter
    (control_light hm he i _) (by unfold boxesCost; positivity)

theorem single_control (hm : μ univ = 1) (he : 0 < η) :
    Control (stageCost I η) {x | T.singleAt i k μ η x} :=
  (control_on_boxes hm he (T.other i k) (E := T.pass k) (T.fixed_coset i k)).inter
    (control_light hm he i _) (by unfold boxesCost; positivity)

end Pythagorean.Principal.Tree

