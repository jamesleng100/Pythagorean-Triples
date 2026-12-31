import Pythagorean.PrincipalPortion
import Pythagorean.PrincipalDescend
import Pythagorean.PrincipalProduct

/-!
# Recovering an atom after restoring the local multipliers
-/

noncomputable section

namespace Pythagorean.Principal

open Set Gaussian
open scoped Classical

variable {X G : Type} [Fintype X] [CommGroup G] {N B : ℕ} {η : ℝ}

/-- Outside a short exceptional set, the ratio lies in a bounded list. -/
def FewRatios (U R : X → G) (B : ℕ) (ε : ℝ) :=
  ∃ s : Finset G, s.card ≤ B ∧ empirical (@id X) {x | U x / R x ∉ s} ≤ ε

theorem interval_atom {U R : X → G} (h : FewRatios U R B (η/2)) (he : 0 < η)
    (H : Subgroup G) (b y : G) (hh : η ≤ empirical (fun n => b * R n) {z | Same H z y}) :
    ∃ q, (η/2)/(B+1) ≤ empirical U {z | Same H z q} := by
  obtain ⟨s,hs,hbad⟩ := h
  let A := {x | Same H (b * R x) y}
  let E := {x | U x / R x ∉ s}
  let C := fun a => {x | Same H (U x) (a*(y/b))}
  let μ := empirical (@id X)
  have ha : η ≤ μ A := hh
  have h₁ : μ (A ∩ E) ≤ η/2 := (μ.mono inter_subset_right).trans hbad
  have h₂ : η/2 ≤ μ (A \ E) := by linarith only [ha,h₁,μ.split A E]
  have hs' : A \ E ⊆ ⋃ a ∈ s, C a := by
    rintro x ⟨hx,hx'⟩
    refine mem_iUnion₂.mpr ⟨U x / R x,not_not.mp hx',?_⟩
    have hr : Same H (R x) (y/b) := by
      rw [← Same.translate H b,mul_comm b (y/b),div_mul_cancel]
      exact hx
    have hz := (Same.translate H (U x / R x) _ _).mpr hr
    rw [div_mul_cancel] at hz
    exact hz
  obtain ⟨a,_,ha'⟩ := μ.select (half_pos he) hs C (h₂.trans (μ.mono hs'))
  exact ⟨a*(y/b),ha'⟩

theorem transfer_atom {T : Scheme} {k : ℕ} {R : Interval N → T.LabelsAt k}
    (h : FewRatios (fun n => T.project k (posNat n.val)) R B (η/2)) (he : 0 < η)
    (i : Eight) (b y : T.LabelsAt k)
    (hh : η ≤ empirical (fun n => b * R n) {z | Same ((T.descend k).prefixAt k i) z y}) :
    ∃ q, (η/2)/(B+1) ≤ weight N (T.prefixAt k i) q := by
  obtain ⟨q,hq⟩ := interval_atom h he _ b y hh
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (T.joint k) q
  change T.project k u = q at hu
  refine ⟨u,?_⟩
  rw [← hu] at hq
  rw [← weight_interval]
  have hh' (a : D) : Same ((T.descend k).prefixAt k i) (T.project k a) (T.project k u) ↔
      Same (T.prefixAt k i) a u := by
    change Same (T.imagePrefix k k i) _ _ ↔ _
    rw [Tree.imagePrefix,min_self,same_map (T.joint_ker k i le_rfl)]
  simpa only [empirical,mem_ofPred_eq,hh'] using hq

end Pythagorean.Principal

