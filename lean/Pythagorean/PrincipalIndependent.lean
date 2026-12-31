import Pythagorean.PrincipalStages

/-!
# A light prefix costs at most its threshold under a product law

Fix every other slot. The first possible level of a successful light
prefix determines a single cell containing all the successful light
values, even if the later levels are arbitrarily numerous.
-/

noncomputable section

namespace Pythagorean.Principal

open Set Function
open scoped Classical

variable {I G : Type} {μ : Mass (I → G)}

def fibre (i : I) (E : Set (I → G)) (x : I → G) := {y : I → G | update x i (y i) ∈ E}

def Ignores (i : I) (E : Set (I → G)) := ∀ x : I → G, ∀ a, update x i a ∈ E ↔ x ∈ E

structure Independent (μ : Mass (I → G)) : Prop where
  total : μ univ = 1
  slice : ∀ (i : I) (E B : Set (I → G)) (r : ℝ), Ignores i B →
    (∀ x, μ (fibre i E x) ≤ r) → μ (E ∩ B) ≤ r * μ B

theorem Independent.section_bound (h : Independent μ) (i : I) (E : Set (I → G)) (r : ℝ)
    (he : ∀ x, μ (fibre i E x) ≤ r) : μ E ≤ r := by
  simpa only [inter_univ,h.total,mul_one] using h.slice i E univ r (fun _ _ => Iff.rfl) he

namespace Tree

variable [CommGroup G] (T : Tree I G) {η : ℝ} (i : I)

def loss (μ : Mass (I → G)) (η : ℝ) :=
  {x | ∃ k, x ∈ T.pass k ∧ Light μ η i (T.prefixAt k i) x}

theorem loss_fibre (he : 0 < η) (x : I → G) :
    μ (fibre i (T.loss i μ η) x) ≤ η := by
  let P := fun k => ∃ a : G, update x i a ∈ T.pass k ∧
    Light μ η i (T.prefixAt k i) (update x i a)
  by_cases hn : ∃ k, P k
  · let k := Nat.find hn
    obtain ⟨a,ha,hl⟩ := Nat.find_spec hn
    have hs : fibre i (T.loss i μ η) x ⊆ cell i (T.prefixAt k i) (update x i a i) := by
      rintro y ⟨l,hy,hy'⟩
      have hk : k ≤ l := Nat.find_min' hn (show P l from ⟨y i,hy,hy'⟩)
      have ht := T.forced k _ _ (T.down hk hy) ha i (fun j hj => by
        rw [update_of_ne hj,update_of_ne hj]
        exact Same.refl _ _)
      rw [update_self] at ht
      exact ht
    exact (μ.mono hs).trans (not_le.mp hl).le
  have hz : fibre i (T.loss i μ η) x = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨l,hy,hl⟩
    exact hn ⟨l,y i,hy,hl⟩
  rw [hz,μ.empty]
  exact he.le

theorem loss_bound (hm : Independent μ) (he : 0 < η) :
    μ (T.loss i μ η) ≤ η :=
  hm.section_bound i _ _ (T.loss_fibre i he)

end Tree

end Pythagorean.Principal

