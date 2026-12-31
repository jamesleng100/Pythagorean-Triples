import Pythagorean.CloseTest
import Pythagorean.BohrReturn

/-!
# Simultaneous returns from a positive set

For arbitrarily many fixed translations one can choose a positive
fraction of them and actual solutions converging in every character
to the translated pair. No uncountable product measure is needed.
-/

noncomputable section

namespace Pythagorean.Bohr

open CompactCharacters Filter Set TopologicalSpace
open scoped Topology Classical

abbrev TestIndex := Finset (D →* Torus) × ℕ
def tests : Ultrafilter TestIndex := Ultrafilter.of (atTop : Filter TestIndex)

theorem tests_le : (tests : Filter TestIndex) ≤ atTop := Ultrafilter.of_le _

theorem index_grows : Tendsto (fun i : TestIndex => i.2) tests atTop := by
  refine tendsto_atTop.mpr fun n => tests_le ?_
  filter_upwards [eventually_ge_atTop ((∅,n) : TestIndex)] with i hi
  exact hi.2

theorem close_quotient {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] {x y : TestIndex → G}
    (h : ∀ᶠ i in (tests : Filter TestIndex), dist (x i) (y i) < 1 / (i.2+1:ℝ)) :
    Tendsto (fun i => y i / x i) tests (𝓝 1) := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.ultrafilter_le_nhds (tests.map x) (by simp)
  have hx : Tendsto x tests (𝓝 a) := ha
  have ht : Tendsto (fun i : TestIndex => 1/(i.2+1:ℝ)) tests (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp index_grows
  have hy : Tendsto y tests (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h,ht.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε)] with i hi hb hc
    refine (dist_triangle _ (x i) _).trans_lt ?_
    rw [dist_comm (y i)]
    exact (add_lt_add (hi.trans hb) hc).trans_eq (add_halves _)
  simpa only [div_self'] using hy.div' hx

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}
  {ε : ℝ} {n k : ℕ}

theorem many_returns (ht : RotationTest u P) (he : Rich u P E ε)
    (hn : (k:ℝ) < n * ε) (q : Fin n → D) :
    ∃ (j : Fin k ↪ Fin n) (p : TestIndex → Param) (a : TestIndex → Fin k → Param),
      ∀ l, (∀ i, a i l ∈ E) ∧
        AtOne tests (fun i => legOne (a i l) / (q (j l) * legOne (p i))) ∧
        AtOne tests (fun i => legTwo (a i l) / legTwo (p i)) := by
  classical
  let η (i : TestIndex) : D →* (↥i.1 → Torus) := MonoidHom.pi fun c => c.val
  have h (i : TestIndex) := near_shifts ht he hn q (η i) (by positivity : 0 < 1/(i.2+1:ℝ))
  choose j p a ha using h
  obtain ⟨σ,hσ⟩ := constant_eventually tests j (finite_univ.subset (subset_univ _))
  have hm (χ : D →* Torus) : ∀ᶠ i in (tests : Filter TestIndex), χ ∈ i.1 := by
    apply tests_le
    filter_upwards [eventually_ge_atTop (({χ},0) : TestIndex)] with i hi
    exact hi.1 (Finset.mem_singleton_self _)
  refine ⟨σ,p,a,fun l => ⟨fun i => (ha i l).1,fun χ => ?_,fun χ => ?_⟩⟩
  · simp only [map_div,map_mul]
    apply close_quotient
    filter_upwards [hm χ,hσ] with i hi hj
    rw [← hj]
    exact (dist_le_pi_dist _ _ (show ↥i.1 from ⟨χ,hi⟩)).trans_lt (ha i l).2.1
  · simp only [map_div]
    apply close_quotient
    filter_upwards [hm χ] with i hi
    exact (dist_le_pi_dist _ _ (show ↥i.1 from ⟨χ,hi⟩)).trans_lt (ha i l).2.2

end Pythagorean.Bohr

