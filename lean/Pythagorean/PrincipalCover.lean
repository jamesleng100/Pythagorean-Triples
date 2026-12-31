import Pythagorean.PrincipalRounds

/-!
# Endpoint tests covering every successful light label
-/

noncomputable section

namespace Pythagorean.Principal.Tree

open Set
open scoped Classical

variable {I G B : Type} [CommGroup G] (T : Tree I G) {μ : Mass (I → G)}
    {η : ℝ} {h : ℕ}

def endpoint (μ : Mass (I → G)) (η : ℝ) (a b : B → ℕ) (i : I) (x : I → G) :=
  ∃ r, T.jumpAt i (a r - 1) μ η x ∨ T.singleAt i (b r) μ η x

def twoCross (μ : Mass (I → G)) (η : ℝ) (a b : B → ℕ) (r : B) (i j : I) (x : I → G) :=
  i ≠ j ∧ x ∈ T.crossing μ η i (a r) (b r) ∩ T.crossing μ η j (a r) (b r)

def lightSuccess (μ : Mass (I → G)) (η : ℝ) (h : ℕ) :=
  {x | x ∈ T.pass h ∧ ¬ allHeavy μ η (T.prefixAt h) x}

theorem cover_light (hm : μ univ = 1) (he : η ≤ 1) {a b : B → ℕ}
    (ha : ∀ r, b r ≤ h) (hb : ∀ k ≤ h, ∃ r, a r ≤ k ∧ k ≤ b r) :
    T.lightSuccess μ η h ⊆ {x | ∃ i, T.endpoint μ η a b i x} ∪
      {x | ∃ r i j, T.twoCross μ η a b r i j x} := by
  rintro x ⟨hx,hn⟩
  let P := fun k => ¬ allHeavy μ η (T.prefixAt k) x
  have hp : ∃ k, P k := ⟨h,hn⟩
  let k := Nat.find hp
  have hk : k ≤ h := Nat.find_min' hp hn
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, Heavy μ η i (T.prefixAt k i) x from Nat.find_spec hp)
  have h₀ : k ≠ 0 := by
    intro h'
    rw [h',T.start] at hi
    exact hi (heavy_top hm he i x)
  have hprev (l : ℕ) (hl : l < k) : allHeavy μ η (T.prefixAt l) x :=
    not_not.mp (Nat.find_min hp hl)
  obtain ⟨r,hr,hr'⟩ := hb k hk
  by_cases heq : a r = k
  · left
    refine ⟨i,r,Or.inl ?_⟩
    unfold jumpAt
    rw [heq,Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact ⟨⟨T.down hk hx,hprev _ (by omega)⟩,hi⟩
  have hu := hprev (a r) (lt_of_le_of_ne hr heq)
  have he' : Light μ η i (T.prefixAt (b r) i) x := light_mono hi (T.smaller i hr')
  by_cases ho : allHeavy μ η (T.other i (b r)) x
  · exact Or.inl ⟨i,r,Or.inr ⟨⟨T.down (ha r) hx,ho⟩,he'⟩⟩
  rw [T.heavy_except i (b r) hm he x] at ho
  obtain ⟨j,hj⟩ := not_forall.mp ho
  have hj' := Classical.not_imp.mp hj
  exact Or.inr ⟨r,i,j,Ne.symm hj'.1,⟨he',fun h => h (hu i)⟩,hj'.2,fun h => h (hu j)⟩

end Pythagorean.Principal.Tree

