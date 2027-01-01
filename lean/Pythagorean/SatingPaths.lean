import Pythagorean.SatingObject

/-!
# Consistent finite paths

Only distributions of adjacent coordinates must be retained under
weak compactness. The bonding maps themselves need not be continuous.
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory Filter Set

structure Chain where
  A : ℕ → System
  f : ∀ n, Factor (A n) (A (n+1))

namespace Chain

variable (c : Chain)

abbrev Path := ∀ n, (c.A n).X

def init : c.Path := fun n => Classical.choose
  (show ∃ _ : (c.A n).X, True from
    (Eventually.of_forall (f := ae (c.A n).μ) (fun _ => trivial)).exists)

def segment : ∀ n, (c.A n).X → c.Path
  | 0,x => Function.update c.init 0 x
  | n+1,x => Function.update (segment n ((c.f n).π x)) (n+1) x

theorem end_segment (n : ℕ) (x : (c.A n).X) : c.segment n x n = x := by
  cases n <;> simp [segment]

theorem prefix_measurable (n : ℕ) : Measurable (c.segment n) := by
  induction n with
  | zero =>
    apply measurable_pi_lambda
    intro i
    by_cases hi : i = 0
    · subst i
      simpa only [end_segment] using (measurable_id (α := (c.A 0).X))
    simp only [segment,Function.update_of_ne hi]
    exact measurable_const
  | succ n ih =>
    apply measurable_pi_lambda
    intro i
    by_cases hi : i = n+1
    · subst i
      simpa only [end_segment] using (measurable_id (α := (c.A (n+1)).X))
    simp only [segment,Function.update_of_ne hi]
    exact ((measurable_pi_apply i).comp ih).comp (c.f n).mp.measurable

def edge (i : ℕ) (y : c.Path) := (y i,y (i+1))

def graph (i : ℕ) (x : (c.A (i+1)).X) := ((c.f i).π x,x)

theorem graph_measurable (i : ℕ) : Measurable (c.graph i) :=
  (c.f i).mp.measurable.prodMk measurable_id

theorem edge_continuous (i : ℕ) : Continuous (c.edge i) :=
  (continuous_apply _).prodMk (continuous_apply _)

theorem edges {i n : ℕ} (hi : i+1 ≤ n) :
    ((c.A n).μ.map (c.edge i ∘ c.segment n)) = (c.A (i+1)).μ.map (c.graph i) := by
  induction n,hi using Nat.le_induction with
  | base =>
    have he : c.edge i ∘ c.segment (i+1) = c.graph i := by
      funext x
      simp only [edge,Function.comp_apply,graph,segment,Function.update_self,
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i)),end_segment]
    rw [he]
  | succ n h ih =>
    have he : c.edge i ∘ c.segment (n+1) = (c.edge i ∘ c.segment n) ∘ (c.f n).π := by
      funext x
      simp only [edge,Function.comp_apply,segment,Function.update_of_ne (show i ≠ n+1 by omega),
        Function.update_of_ne (show i+1 ≠ n+1 by omega)]
    rw [he,← Measure.map_map ((c.edge_continuous i).measurable.comp (c.prefix_measurable n))
      (c.f n).mp.measurable,(c.f n).mp.map_eq,ih]

def approx (n : ℕ) : ProbabilityMeasure c.Path :=
  ⟨(c.A n).μ.map (c.segment n),Measure.isProbabilityMeasure_map (c.prefix_measurable n).aemeasurable⟩

def target (i : ℕ) : ProbabilityMeasure ((c.A i).X × (c.A (i+1)).X) :=
  ⟨(c.A (i+1)).μ.map (c.graph i),Measure.isProbabilityMeasure_map
    (c.graph_measurable i).aemeasurable⟩

theorem edge_law {i n : ℕ} (hi : i+1 ≤ n) :
    (c.approx n).map (c.edge_continuous i).measurable.aemeasurable = c.target i := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact (Measure.map_map (c.edge_continuous i).measurable (c.prefix_measurable n)).trans
    (c.edges hi)

end Chain
end Pythagorean.Sating

