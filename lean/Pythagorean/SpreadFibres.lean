import Pythagorean.SpreadVandermonde

/-!
# Uniform dispersion at every sufficiently deep unit level
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Profiles Finset Pythagorean.Cube
open scoped Classical

variable {p Q J H b M : ℕ} {L : Eight → Lattice} {ε : ℝ}

theorem cell_small (hL : Separate L) (hp : p.Prime) (J M : ℕ) (hm : 0 < M) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ H ≥ b, ∀ Q : ℕ, ∀ [NeZero Q], p^b ∣ Q →
      ∀ (c : Labels p J) (i j : Four), i ≠ j → ∀ r : ZMod (p^b),
        empirical (@id (Plane Q)) (cell L H c i j r Q) ≤ 2/(M:ℝ) := by
  letI : NeZero (p^2) := ⟨(pow_pos hp.pos _).ne'⟩
  letI : NeZero M := ⟨hm.ne'⟩
  let I := Labels p J × Four × Four × Fin M × Fin M × Fin M
  let d := fun y : I => obstruction L y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2
  obtain ⟨b,hb,hd⟩ := finite_precision hp d
  refine ⟨b,hb,?_⟩
  intro H hh Q inst hQ c i j hij r
  have ht : empirical (@id (Plane Q)) (cell L H c i j r Q) ≤ 2/(Fintype.card (Fin M):ℝ) := by
    apply count_two (cell L H c i j r Q) (slide Q (normal (L (i,false))))
    intro x a u v hau hav huv ha hu hv
    refine hd (c,i,j,a,u,v) (obstruction_ne hL hp c hij hau hav huv)
      (three_hits hp hb hh hQ x c i j r a u v ?_)
    rintro t (rfl|rfl|rfl)
    · exact ha
    · exact hu
    exact hv
  rwa [Fintype.card_fin] at ht

theorem disperse (hL : Separate L) (hp : p.Prime) (J : ℕ) (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ H ≥ b, ∀ Q : ℕ, ∀ [NeZero Q], p^b ∣ Q →
      Dispersed (empirical (@id (Plane Q))) (safe L p J Q)
        (fun x i => (pairedTime (times L p H x) i : ZMod (p^b))) ε := by
  letI : NeZero (p^2) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨M,hM,hm⟩ := small_ratio ((Fintype.card (Labels p J):ℝ)*2) he
  obtain ⟨b,hb,hd⟩ := cell_small hL hp J M hM
  refine ⟨b,hb,?_⟩
  intro H hh Q inst hQ i j hij r
  let E := {x : Plane Q | x ∈ safe L p J Q ∧ diff L p H b i j x = r}
  have hc (x : Plane Q) (hx : x ∈ E) : ∃ c : Labels p J, x ∈ cell L H c i j r Q := by
    obtain ⟨c,hu⟩ := has_label hp hx.1
    exact ⟨c,hx.1,hu,hx.2⟩
  refine (cover_bound _ E (fun c => cell L H c i j r Q) hc
    (fun c => hd H hh Q hQ c i j hij r)).trans ?_
  rw [← mul_div_assoc]
  exact hm.le

end Pythagorean.Spacing

