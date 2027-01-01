import Pythagorean.FHStage

/-!
# A finite family of increasingly uniform smoothings, chosen before the law
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

open Stage

def Follows (τ : ℝ) (s t : Stage) : Prop :=
  s.size < t.size ∧ s.T.Q ∣ t.T.Q ∧
  ∃ η : ℝ, 0 < η ∧ 2*(3*η)*(2*s.T.Q + s.size) ≤ τ ∧
    ∃ B : ℕ, s.size ≤ B ∧ t.CancelsUpTo B η

def Suitable (d : ℕ) (δ : ℕ → ℕ → ℝ) (s : Stage) :=
  s.T.Good d (δ s.P.Q s.P.R)

structure Chain (d : ℕ) (δ : ℕ → ℕ → ℝ) (τ : ℝ) (I : Finset Stage) : Prop where
  good : ∀ s ∈ I, Suitable d δ s
  ordered : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → Follows τ s t ∨ Follows τ t s

variable {d : ℕ} {δ : ℕ → ℕ → ℝ} {τ : ℝ}

theorem later (ho : AtOrder d) (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R)
    (ht : 0 < τ) (I : Finset Stage) :
    ∃ t : Stage, Suitable d δ t ∧ ∀ s ∈ I, Follows τ s t := by
  let B := I.sup Stage.size
  let η := τ/(18*((B:ℝ)+1))
  have he : 0 < η := by unfold η; positivity
  have hh : η * (18*((B:ℝ)+1)) = τ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨ε,hε,h⟩ := test_cancel B he
  let A : Plan := ⟨(B+1).factorial,1,Nat.factorial_pos _,one_pos⟩
  obtain ⟨P,hP,h₁⟩ := A.ofAvailable (threshold_two hε)
  obtain ⟨T,hT,h₂⟩ := P.ofAvailable (ho _ (hδ P.Q P.R P.period P.R_pos))
  let t : Stage := ⟨P,T,hT⟩
  have hd : (B+1).factorial ∣ t.T.Q := hP.1.trans hT.1
  have hl : B+1 ≤ t.T.Q :=
    Nat.le_of_dvd t.T.period ((Nat.dvd_factorial (Nat.succ_pos _) le_rfl).trans hd)
  refine ⟨t,h₂,?_⟩
  intro s hs
  have hs' : s.size ≤ B := le_sup (f := Stage.size) hs
  have hq := s.period_le.trans hs'
  refine ⟨lt_of_le_of_lt hs' (lt_of_lt_of_le hl t.period_le),
    (Nat.dvd_factorial s.T.period (hq.trans (Nat.le_succ _))).trans hd,η,he,?_,B,hs',h t h₁⟩
  have hu : 2*(3:ℝ)*(2*s.T.Q+s.size) ≤ 18*((B:ℝ)+1) := by
    linarith [(Nat.cast_le.mpr hq : (s.T.Q:ℝ) ≤ B),(Nat.cast_le.mpr hs' : (s.size:ℝ) ≤ B)]
  linarith only [hh,mul_le_mul_of_nonneg_left hu he.le]

theorem chain (ho : AtOrder d) (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R)
    (ht : 0 < τ) (j : ℕ) :
    ∃ I : Finset Stage, I.card = j ∧ Chain d δ τ I := by
  classical
  induction j with
  | zero => exact ⟨∅,rfl,by constructor <;> simp⟩
  | succ j ih =>
    obtain ⟨I,hI,h⟩ := ih
    obtain ⟨t,hg,hl⟩ := later ho hδ ht I
    have hn : t ∉ I := fun h' => (lt_irrefl _ (hl t h').1)
    refine ⟨insert t I,by rw [card_insert_of_notMem hn,hI],⟨?_,?_⟩⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl|h'
      · exact hg
      exact h.good _ h'
    intro s hs u hu hne
    rcases mem_insert.mp hs with rfl|hs'
    · exact Or.inr (hl _ (mem_of_mem_insert_of_ne hu hne.symm))
    rcases mem_insert.mp hu with rfl|hu'
    · exact Or.inl (hl _ hs')
    exact h.ordered _ hs' _ hu' hne

end Fixed

end Pythagorean.Cube.FH
