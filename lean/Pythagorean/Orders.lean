import Pythagorean.HaarOrder

/-!
# A simultaneous ordering of countably many finite lists

Using all the lists avoids choices of finite truncations. Their orders
belong to a countable product of finite discrete groups.
-/

noncomputable section

namespace Pythagorean.Ordering

open MeasureTheory TopologicalSpace Set

scoped instance permTopology (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
scoped instance permDiscrete (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
scoped instance permMeasurable (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := borel _
scoped instance permBorel (n : ℕ) : BorelSpace (Equiv.Perm (Fin n)) := ⟨rfl⟩

abbrev Orders (s : ℕ → ℕ) := ∀ i, Equiv.Perm (Fin (s i))

variable {s : ℕ → ℕ} {Y : Type*} [MeasurableSpace Y]

theorem measurable_perm {n : ℕ} {f : Y → Equiv.Perm (Fin n)}
    (hf : Measurable (fun y j => f y j)) : Measurable f := by
  let g : Equiv.Perm (Fin n) → (Fin n → Fin n) := fun p j => p j
  have hi : Function.Injective g := by
    intro p q h
    exact Equiv.ext (congrFun h)
  have e : f = Function.invFun g ∘ (fun y j => f y j) := by
    funext y
    exact (Function.leftInverse_invFun hi (f y)).symm
  rw [e]
  exact (measurable_of_countable _).comp hf

theorem measurable_order (i : ℕ) :
    Measurable (fun h : Orders s => fun j => h i j) :=
  (measurable_of_countable (fun e : Equiv.Perm (Fin (s i)) => fun j => e j)).comp
    (measurable_pi_apply i)

theorem measurable_inverse (i : ℕ) :
    Measurable (fun h : Orders s => fun j => (h i).symm j) :=
  (measurable_of_countable (fun e : Equiv.Perm (Fin (s i)) => fun j => e.symm j)).comp
    (measurable_pi_apply i)

def ordersLaw (s : ℕ → ℕ) : Measure (Orders s) := uniform (Orders s)

instance (s : ℕ → ℕ) : IsProbabilityMeasure (ordersLaw s) := by
  unfold ordersLaw
  infer_instance

theorem orders_preserved (h : Orders s) :
    MeasurePreserving (fun g => h*g) (ordersLaw s) (ordersLaw s) :=
  left_preserves (Orders s) h

variable {μ : Measure Y} {T : Action μ} {b : D → Y → Orders s} [IsProbabilityMeasure μ]

def action (hb : Cocycle T b) : Action (μ.prod (ordersLaw s)) :=
  hb.action orders_preserved

theorem equivariant (hb : Cocycle T b) (q : D) :
    ∀ᵐ w ∂μ.prod (ordersLaw s), Prod.fst ((action hb).T q w) = T.T q w.1 :=
  Filter.Eventually.of_forall fun _ => rfl

theorem transported (hb : Cocycle T b) (q : D) (w : Y × Orders s) (i : ℕ) (j : Fin (s i)) :
    ((action hb).T q w).2 i j = b q w.1 i (w.2 i j) := rfl

end Pythagorean.Ordering
