import Pythagorean.SpreadFibres
import Pythagorean.ProfileBases

/-!
# Dispersion for the actual cell indexing in the experiment
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Profiles Finset Pythagorean.Cube Residues Concentration Equiv
open scoped Classical

variable {p Q M : ℕ} {L : Eight → Lattice} {δ : ℝ}

theorem index_mass [NeZero Q] (S : Set (Plane Q)) :
    empirical (@id (Fin (Residues.count Q))) (index Q ⁻¹' S) =
      empirical (@id (Plane Q)) S :=
  avg_equiv (index Q) (fun x => flag (x ∈ S))

theorem spread_clocks (hL : Separate L) (hp : p.Prime) (hd : 0 < δ) (M : ℕ) :
    ∃ b H₀ : ℕ, ∀ H ≥ H₀, ∀ Q : ℕ, ∀ [NeZero Q], p^H ∣ Q →
      Spread L (fun x : ZMod Q => clock p H x.val) p b M δ := by
  obtain ⟨J,hJ,hj⟩ := safe_cutoff hL hp hd
  let y := (δ/16)/((listBound M:ℝ)+1)
  have hy : 0 < y := by unfold y; positivity
  let k := (Fintype.card (Perm Four):ℝ)
  let ε := y/(k+1)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have he : 0 < ε := by unfold ε; positivity
  have hs : k * ε < y := by
    rw [show ε = y/(k+1) from rfl,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hy]
  obtain ⟨b,_,hb⟩ := disperse hL hp J he
  refine ⟨b,max J b,?_⟩
  intro H hh Q inst hQ
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  refine ⟨index Q ⁻¹' safe L p J Q,ε,?_,he.le,hs,?_⟩
  · exact (index_mass (safe L p J Q)ᶜ).trans_le (hj Q ((pow_dvd_pow p h₁).trans hQ))
  intro i j hij r
  exact (index_mass {x : Plane Q | x ∈ safe L p J Q ∧ diff L p H b i j x = r}).trans_le
    (hb H h₂ Q ((pow_dvd_pow p h₂).trans hQ) i j hij r)

end Pythagorean.Spacing

