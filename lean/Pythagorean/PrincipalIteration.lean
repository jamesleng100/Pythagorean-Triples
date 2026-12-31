import Pythagorean.PrincipalInputs

/-!
# Iterating the uniform lower bound without bounding the number of levels

Fix the threshold once. The coset estimate gives a possibly smaller
bound at the next level. A second use of improvement restores the
original threshold. Both estimates are uniform in the depth.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Filter

theorem cell_forces (T : Scheme) (k : ℕ) (u : Eight → D) (i : Eight) :
    Determines {x | x ∈ T.pass (k+1) ∧ T.agrees k x u} i (T.prefixAt (k+1) i) := by
  rintro x ⟨hx,_⟩ y ⟨hy,_⟩ h
  exact T.forced _ x y hx hy i fun j hj => by rw [h j hj]; exact Same.refl _ _

theorem uniform_atoms {models : Set Scheme} (ha : CosetAtoms) (hb : Improvement models)
    (L : Eight → Lattice) (hl : Separate L) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ T ∈ models, ∀ k, δ ≤ portion L N (T.pass k) → atoms N T k c := by
  obtain ⟨c,hc,h₁,improve⟩ := hb L hl δ hd
  obtain ⟨τ,ht,hfix⟩ := improve c hc
  obtain ⟨α,hα,hcoset⟩ := ha L hl τ ht
  obtain ⟨_,_,hrestore⟩ := improve α hα
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,hfix,hcoset,hrestore] with N hn hf hs hr
  intro T hT k hk
  induction k with
  | zero => exact atoms_start T hn h₁
  | succ k ih =>
    have hsub := T.down (Nat.le_succ k)
    have hprev := ih (hk.trans (portion_mono L N hsub))
    obtain ⟨u,hu⟩ := (hf T hT k _ hsub hk hprev).2
    have hnext : atoms N T (k+1) α :=
      fun i => hs _ (T.affine_cell k u) hu i _ (cell_forces T k u i)
    exact (hr T hT (k+1) _ Set.Subset.rfl hk hnext).1

end Pythagorean.Principal

