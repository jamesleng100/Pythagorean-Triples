import Pythagorean.FHListBound
import Pythagorean.FHLaw

/-!
# Choose a single pair of plans for all sufficiently long prefixes and cycles
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

open MeasureTheory
universe u

variable {I : Finset Stage} {B d : ℕ} {δ : ℕ → ℕ → ℝ} {ε : ℝ}

/-- If every stage had some bad length, choosing a witness for each would
contradict the integrated bound for that list of different lengths. -/
theorem Cheap.select (hc : Cheap I (2*B) ε) (hi : I.Nonempty)
    (hb : ∀ s ∈ I, s.size ≤ B) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ensemble Ω) :
    ∃ s ∈ I, ∀ Y : Prefix, 2*B ≤ Y.N → F.error μ Y.M Y.N s.P s.T ≤ ε := by
  classical
  by_contra! h
  have hw (s : Stage) : ∃ Y : Prefix,
      s ∈ I → 2*B ≤ Y.N ∧ ε < F.error μ Y.M Y.N s.P s.T := by
    by_cases hs : s ∈ I
    · obtain ⟨Y,hY⟩ := h s hs
      exact ⟨Y,fun _ => hY⟩
    exact ⟨⟨2,1,Nat.prime_two,by decide⟩,fun h => (hs h).elim⟩
  choose X hX using hw
  have hn (s) (hs : s ∈ I) := (hX s hs).1
  have hm (s) (hs : s ∈ I) : s.T.Fits (X s).M :=
    s.fits ((Nat.mul_le_mul_left 2 (hb s hs)).trans ((hn s hs).trans (X s).le))
  let W := fun s ω => charge s (X s) (F.value ω)
  have hw' (s) (hs : s ∈ I) : Integrable (W s) μ :=
    F.error_integrable μ (s.refines.fits (hm s hs)) (hm s hs) (X s).le
  have he (s) (hs : s ∈ I) : ε < ∫ ω, W s ω ∂μ := by
    apply lt_of_lt_of_eq (hX s hs).2
    exact (F.error_swap μ (s.refines.fits (hm s hs)) (hm s hs) (X s).le).symm
  have ha := integral_mono (integrable_finsetSum I hw') (integrable_const (I.card*ε))
    (fun ω => hc X hn (F.value ω) (F.law ω))
  rw [integral_finsetSum I hw',integral_const,probReal_univ,one_smul] at ha
  have ht := Finset.sum_lt_sum_of_nonempty hi he
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.not_ge ha

theorem fixed_choice (ho : AtOrder d) (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R)
    (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Ensemble Ω),
        ∃ s : Stage, s.size ≤ B ∧ Suitable d δ s ∧
          ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ N → N ≤ M →
            F.error μ M N s.P s.T ≤ ε := by
  obtain ⟨I,hI,hs,B,hb,hb',hc⟩ := test_list ho hδ he
  refine ⟨B,hb,?_⟩
  intro Ω _ μ _ F
  obtain ⟨s,hi,h⟩ := hc.select hI hb' μ F
  exact ⟨s,hb' _ hi,hs _ hi,fun M N hM hl hn => h ⟨M,N,hM.out,hn⟩ hl⟩

end Fixed

end Pythagorean.Cube.FH
