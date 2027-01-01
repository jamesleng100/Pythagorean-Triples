import Pythagorean.FHOrder
import Pythagorean.FHIncrement

/-!
# An energy-increment argument with bounds independent of the probability space
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

theorem Plan.fit_of {M B : ℕ} {P : Plan} (hp : P.R ≤ B) (hm : 2*B ≤ M) : P.Fits M :=
  (Nat.mul_le_mul_left 2 (P.size_le.trans hp)).trans hm

/-- Two plans witnessing the conclusion for the given family. Both complexities
are bounded by B. The second achieves the precision set by the first. -/
def Selected (d : ℕ) (ε : ℝ) (δ : ℕ → ℕ → ℝ) (B M N : ℕ) [Fact M.Prime]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ensemble Ω) : Prop :=
  ∃ P P' : Plan, P.R ≤ B ∧ P'.R ≤ B ∧ P.Refines P' ∧
    P'.Good d (δ P.Q P.R) ∧ F.error μ M N P P' ≤ ε

theorem Selected.mono {d B B' M N : ℕ} [Fact M.Prime] {ε : ℝ} {δ : ℕ → ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ensemble Ω}
    (h : Selected d ε δ B M N μ F) (hb : B ≤ B') : Selected d ε δ B' M N μ F := by
  obtain ⟨P,P',h₁,h₂,ht⟩ := h
  exact ⟨P,P',h₁.trans hb,h₂.trans hb,ht⟩

universe u

/-- After j refinements, either two plans work or the last one has
expected squared L² norm at least j ε². -/
theorem iterate {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    {δ : ℕ → ℕ → ℝ} (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R) (j : ℕ) :
    ∃ B : ℕ, ∃ P : Plan, P.R ≤ B ∧
    ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ M → N ≤ M →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ensemble Ω),
      Selected d ε δ B M N μ F ∨ j*ε^2 ≤ F.score μ M N P := by
  induction j with
  | zero =>
    refine ⟨Plan.first.R,Plan.first,le_rfl,?_⟩
    intro M N hM hm hn Ω m μ hμ F
    right
    rw [Nat.cast_zero,zero_mul]
    exact (F.score_bounds μ (Plan.fit_of (le_refl Plan.first.R) hm) hn).1
  | succ j ih =>
    obtain ⟨B,P,hb,hy⟩ := ih
    obtain ⟨P',hr,hg⟩ := P.ofAvailable (ho _ (hδ P.Q P.R P.period P.R_pos))
    refine ⟨max B P'.R,P',le_max_right _ _,?_⟩
    intro M N hM hm hn Ω m μ hμ F
    have hb' : B ≤ max B P'.R := le_max_left _ _
    have hm' : 2*B ≤ M := (Nat.mul_le_mul_left _ hb').trans hm
    rcases hy M N hm' hn μ F with h|h
    · exact Or.inl (h.mono hb')
    rcases le_or_gt (F.error μ M N P P') ε with hε|hε
    · exact Or.inl ⟨P,P',hb.trans hb',le_max_right _ _,hr,hg,hε⟩
    right
    have ht := F.increment μ hr (Plan.fit_of (le_max_right _ _) hm) hn he hε
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left h _).trans ht.le

theorem choose_plans {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    {δ : ℕ → ℕ → ℝ} (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R) :
    ∃ B : ℕ, 0 < B ∧ ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ M → N ≤ M →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ensemble Ω),
        Selected d ε δ B M N μ F := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε^2)
  rw [div_lt_iff₀ (by positivity : 0 < ε^2)] at hj
  obtain ⟨B,P,hb,ht⟩ := iterate.{u} ho he hδ j
  refine ⟨B,P.R_pos.trans_le hb,?_⟩
  intro M N hM hm hn Ω m μ hμ F
  exact (ht M N hm hn μ F).resolve_right fun h =>
    hj.not_ge (h.trans (F.score_bounds μ (Plan.fit_of hb hm) hn).2)

end Pythagorean.Cube.FH

