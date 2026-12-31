import Pythagorean.SmallShifts
import Pythagorean.ManyReturns

/-!
# Realizing prescribed cluster points by simultaneous Bohr shifts
-/

noncomputable section

namespace Pythagorean.Local

open Set CompactCharacters Bohr Filter Successive Sieve
open scoped Topology

variable {P : Ultrafilter Five} {ε : ℝ} {k n : ℕ} {E : Set Param}


def Hits (P : Ultrafilter Five) (E : Set Param) (b : D → Circle) (a : Circle) :=
  ∀ δ : ℝ, 0 < δ → Rare weights P {p | p ∈ E ∧ δ ≤ dist (b (legTwo p)) a}

def tolerance (i : TestIndex) : ℝ := 1/(i.2+1:ℝ)

theorem tolerance_pos (i : TestIndex) : 0 < tolerance i := by unfold tolerance; positivity

theorem decay_test {X : Type} [MetricSpace X] {x : TestIndex → X} {a : X}
    (h : ∀ i, dist (x i) a < tolerance i) : Tendsto x tests (𝓝 a) := by
  have ht : Tendsto tolerance tests (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp index_grows
  exact Metric.tendsto_nhds.mpr fun _ hε =>
    (ht.eventually (gt_mem_nhds hε)).mono fun i hi => (h i).trans hi

variable {X : Type} [MetricSpace X] {a : X} {z : Fin n → X} {b : D → X}

def Approaches (P : Ultrafilter Five) (b : D → X) (a : X) (ε : ℝ) :=
  ∀ δ : ℝ, 0 < δ → Rich weights P {p | dist (b (legTwo p)) a < δ} ε

theorem sample_shifts (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (he : Approaches P b a ε) (hε : 0 < ε)
    (hn : (k:ℝ) < n * (ε/2))
    (hz : ∀ j, MapClusterPt (z j) near b) (i : TestIndex) :
    ∃ (q : Fin n → D) (j : Fin k ↪ Fin n) (p : Param) (y : Fin k → Param),
      (∀ m, dist (b (q m)) (z m) < tolerance i) ∧
      ∀ l, dist (b (legTwo (y l))) a < tolerance i ∧
        ∀ χ ∈ i.1, dist (χ (q (j l)*legTwo p)) (χ (legTwo (y l))) < tolerance i := by
  classical
  let η : D →* (↥i.1 → Torus) := MonoidHom.pi fun c => c.val
  have hd := tolerance_pos i
  obtain ⟨A,hA,hr⟩ := approximate_shifts hp ha (he _ hd) hε hn η hd
  have hq (j : Fin n) : ∃ q, dist (b q) (z j) < tolerance i ∧ q ∈ A :=
    (((hz j).frequently (Metric.ball_mem_nhds _ hd)).and_eventually hA).exists
  choose q hd' hq' using hq
  obtain ⟨j,p,y,hy⟩ := hr q hq'
  refine ⟨q,j,p,y,hd',fun l => ⟨?_,?_⟩⟩
  · exact (hy l).1
  intro χ hχ
  exact (dist_le_pi_dist (coords η (q (j l)*legTwo p)) (coords η (legTwo (y l)))
    (show ↥i.1 from ⟨χ,hχ⟩)).trans_lt (hy l).2

theorem return_shifts (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (he : Approaches P b a ε) (hε : 0 < ε)
    (hn : (k:ℝ) < n * (ε/2))
    (hz : ∀ j, MapClusterPt (z j) near b) :
    ∃ (σ : Fin k ↪ Fin n) (q : TestIndex → Fin k → D)
      (x : TestIndex → Fin k → D) (y : TestIndex → D),
      (∀ l, AtOne tests (fun i => x i l / (q i l * y i))) ∧
      (∀ l, Tendsto (fun i => b (x i l)) tests (𝓝 a)) ∧
      (∀ l, Tendsto (fun i => b (q i l)) tests (𝓝 (z (σ l)))) := by
  classical
  choose q j p y hq hy using sample_shifts hp ha he hε hn hz
  obtain ⟨σ,hσ⟩ := constant_eventually tests j (finite_univ.subset (subset_univ _))
  refine ⟨σ,fun i l => q i (σ l),fun i l => legTwo (y i l),fun i => legTwo (p i),?_,
    fun l => decay_test fun i => (hy i l).1,fun l => decay_test fun i => hq i (σ l)⟩
  intro l χ
  have hm : ∀ᶠ i in (tests : Filter TestIndex), χ ∈ i.1 := by
    apply tests_le
    filter_upwards [eventually_ge_atTop (({χ},0) : TestIndex)] with i hi
    exact hi.1 (Finset.mem_singleton_self _)
  simp only [map_div]
  apply close_quotient
  filter_upwards [hm,hσ] with i hi hj
  rw [← hj]
  exact (hy i l).2 χ hi

end Pythagorean.Local
